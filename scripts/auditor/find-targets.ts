#!/usr/bin/env npx tsx
/**
 * Find proof gallery entries that need integrity auditing
 *
 * Reads all proof directories, joins with audit tracker,
 * checks Lean source files for integrity issues, and returns
 * priority-sorted list of proofs needing audit.
 *
 * Checks performed:
 * - True stubs: theorems proving `True` (`:= trivial`, `: True :=`)
 * - Sorry count: compare meta.json sorries vs actual Lean file
 * - Axiom count: compare meta.json axiomCount vs actual Lean file
 * - Status consistency: "verified" requires 0 sorries + 0 True stubs
 * - Badge consistency: Mathlib wrapper detection
 *
 * Priority: never-audited first, then oldest audit, then highest risk
 *
 * Usage:
 *   npx tsx scripts/auditor/find-targets.ts           # Show top 10 targets
 *   npx tsx scripts/auditor/find-targets.ts --all     # Show all targets
 *   npx tsx scripts/auditor/find-targets.ts --json    # Output as JSON
 *   npx tsx scripts/auditor/find-targets.ts --stats   # Show statistics only
 *   npx tsx scripts/auditor/find-targets.ts --next    # Show single highest-priority target
 *   npx tsx scripts/auditor/find-targets.ts --issues   # Show only proofs with detected issues
 *   npx tsx scripts/auditor/find-targets.ts --help    # Show usage
 */

import * as fs from 'fs'
import * as path from 'path'

const GALLERY_DIR = 'src/data/proofs'
const TRACKER_FILE = 'src/data/proofs/audit-tracker.json'

function printUsage() {
  console.log(`Usage: npx tsx scripts/auditor/find-targets.ts [options]

Find proof gallery entries that need integrity auditing.

Options:
  --all      Show all targets instead of the top 10
  --json     Output JSON
  --stats    Show statistics only
  --next     Show the single highest-priority target
  --issues   Show only proofs with detected issues
  --help     Show this help message
  -h         Show this help message`)
}

interface TrackerEntry {
  auditCount: number
  lastAudited: string | null
  result: 'clean' | 'issues-found' | 'issues-fixed' | null
  issues: string[]
}

interface Tracker {
  version: number
  entries: Record<string, TrackerEntry>
}

/** Loose shape of the `meta` block of a gallery meta.json (parsed JSON, unvalidated). */
interface RawProofMeta {
  proofRepoPath?: string
  leanFile?: unknown
  additionalFiles?: unknown[]
  status?: string
  badge?: string
  sorries?: number
  sorryCount?: number
  axiomCount?: number
}

/** Loose shape of a gallery meta.json file (parsed JSON, unvalidated). */
interface RawMetaFile {
  meta?: RawProofMeta
  leanFile?: { axiomCount?: number } | null
}

interface AuditTarget {
  id: string
  galleryPath: string
  leanPath: string | null
  auditCount: number
  lastAudited: string | null
  priority: number
  detectedIssues: string[]
  meta: {
    status: string
    badge: string
    claimedSorries: number
    claimedAxioms: number
  }
  actual: {
    sorryCount: number
    mainSorryCount: number
    axiomCount: number
    trueStubCount: number
    hasMajorMathlibDep: boolean
  }
}

function loadTracker(): Tracker {
  if (fs.existsSync(TRACKER_FILE)) {
    try {
      return JSON.parse(fs.readFileSync(TRACKER_FILE, 'utf-8'))
    } catch {
      // Corrupted file, start fresh
    }
  }
  return { version: 1, entries: {} }
}

/**
 * Strip Lean comments from source code.
 * Handles line comments (--) and nested block comments (/- ... -/).
 */
function stripLeanComments(content: string): string {
  let result = ''
  let i = 0
  let depth = 0

  while (i < content.length) {
    if (depth === 0) {
      if (content[i] === '-' && i + 1 < content.length && content[i + 1] === '-') {
        // Line comment: skip to end of line, preserve newline
        while (i < content.length && content[i] !== '\n') i++
        continue
      }
      if (content[i] === '/' && i + 1 < content.length && content[i + 1] === '-') {
        depth = 1
        i += 2
        continue
      }
      result += content[i]
    } else {
      if (content[i] === '/' && i + 1 < content.length && content[i + 1] === '-') {
        depth++
        i += 2
        continue
      }
      if (content[i] === '-' && i + 1 < content.length && content[i + 1] === '/') {
        depth--
        i += 2
        continue
      }
    }
    i++
  }

  return result
}

// NOTE: Automated Mathlib wrapper detection was removed because regex-based
// heuristics cannot reliably distinguish "using Mathlib lemmas as building blocks"
// (normal, expected in original proofs) from "directly wrapping a Mathlib theorem
// as the main result." The hasMajorMathlibDep field is retained in AuditTarget
// for manual auditor review but is always false for automated scanning.

/**
 * Resolve all Lean source files for a proof, including:
 * - The main proofRepoPath file
 * - Any files listed in meta.additionalFiles
 * - Any submodule imports (import Proofs.X.Y → proofs/Proofs/X/Y.lean)
 * - Aristotle companion files (import Proofs.XAristotle → proofs/Proofs/XAristotle.lean)
 *
 * Single-level sibling imports are only followed for *Aristotle.lean companion files.
 * Other sibling imports (independent gallery entries) are excluded to prevent
 * false-positive axiom/sorry counts. Use meta.additionalFiles for explicit dependencies.
 */
function resolveAllLeanFiles(mainLeanPath: string, proofMeta: RawProofMeta): string[] {
  const files: string[] = []
  if (mainLeanPath && fs.existsSync(mainLeanPath)) {
    files.push(mainLeanPath)
  }

  // Check additionalFiles from meta
  const additionalFiles: unknown[] = proofMeta.additionalFiles || []
  for (const af of additionalFiles) {
    if (typeof af !== 'string') continue
    const afPath = path.join('proofs', af.replace(/^proofs\//, ''))
    if (fs.existsSync(afPath) && !files.includes(afPath)) {
      files.push(afPath)
    }
  }

  // Detect submodule and sibling imports from main file
  // Follow imports into subdirectories that are either:
  //   1. A prefix of the main file name (e.g., "YangMills" prefix of "YangMillsProblem")
  //   2. The same directory as the main file (e.g., main at YangMills/Exploration.lean → follow Proofs.YangMills.*)
  // Also follow single-level imports (import Proofs.X) when X shares a name
  //   prefix of >= 4 chars with the main file (e.g., Erdos2Problem ↔ Erdos2OQ01).
  // This avoids counting sorries in unrelated shared libraries (e.g., GraphCore).
  if (mainLeanPath && fs.existsSync(mainLeanPath)) {
    const mainBaseName = path.basename(mainLeanPath, '.lean')
    const mainParentDir = path.basename(path.dirname(mainLeanPath))
    const content = fs.readFileSync(mainLeanPath, 'utf-8')
    const importRegex = /^import (Proofs\.\S+)/gm
    let match
    while ((match = importRegex.exec(content)) !== null) {
      const moduleParts = match[1].split('.')
      const subDirName = moduleParts[1]

      if (moduleParts.length === 2) {
        // Single-level import: import Proofs.X → proofs/Proofs/X.lean
        // Only follow companion files (ending with "Aristotle") to avoid
        // counting axioms/sorries from independent sibling gallery entries.
        // Explicit cross-file dependencies should be declared via meta.additionalFiles.
        if (!subDirName.endsWith('Aristotle')) continue
        const subPath = path.join('proofs', 'Proofs', subDirName + '.lean')
        if (fs.existsSync(subPath) && !files.includes(subPath)) {
          files.push(subPath)
        }
        continue
      }

      // Multi-level import: import Proofs.X.Y → proofs/Proofs/X/Y.lean
      if (moduleParts.length < 3) continue
      // Follow if X is a prefix of the main file name, OR if the main file lives in directory X
      if (!mainBaseName.startsWith(subDirName) && mainParentDir !== subDirName) continue

      const modulePath = moduleParts.join('/')
      const subPath = path.join('proofs', modulePath + '.lean')
      if (fs.existsSync(subPath) && !files.includes(subPath)) {
        files.push(subPath)
      }
    }
  }

  return files
}

function detectIssues(target: AuditTarget): string[] {
  const issues: string[] = []

  // True stub detection
  if (target.actual.trueStubCount > 0 && target.meta.status === 'verified') {
    issues.push(`CRITICAL: ${target.actual.trueStubCount} True stubs but status is "verified"`)
  }

  // Sorry count mismatch.
  // Multiple coexisting meta.sorries conventions for entries with companion/additional files:
  //   - chain-aggregate (PR #18120, axiom-symmetric): counts main + additionalFiles + companion
  //   - main-file-only (PR #18127): counts only the main proofRepoPath
  //   - distinct-gap (erdos-125): counts distinct unproved lemmas once, even when an
  //     Aristotle companion file physically duplicates the same `sorry` (e.g. `scale_step`
  //     appears in both PositiveLowerDensity.lean and its ...Aristotle.lean twin). The
  //     honest distinct-gap count then lies strictly between the main-file-only count
  //     and the chain-aggregate count, and is unreachable by either endpoint — so a
  //     meta.sorries that is accurate on distinct gaps re-flagged forever (PRs #35142,
  //     #35151, #35165 all edited meta and the flag recurred because no single meta value
  //     is both honest and endpoint-matching).
  // Accept any claim within the inclusive [main, chain] range to break the oscillation
  // (Issues #18137, erdos-125). The lower bound (mainSorryCount) still flags a claim that
  // underclaims the main proof file itself; the upper bound (chain) still flags genuine
  // overclaims. When no companion/additional files are followed both counts are equal, so
  // single-file entries collapse to an exact-match check and are unaffected.
  const claimed = target.meta.claimedSorries
  const loSorries = Math.min(target.actual.mainSorryCount, target.actual.sorryCount)
  const hiSorries = Math.max(target.actual.mainSorryCount, target.actual.sorryCount)
  if (claimed < loSorries || claimed > hiSorries) {
    issues.push(
      target.actual.mainSorryCount === target.actual.sorryCount
        ? `sorry mismatch: claims ${claimed}, actual ${target.actual.sorryCount}`
        : `sorry mismatch: claims ${claimed}, actual main ${target.actual.mainSorryCount} / chain ${target.actual.sorryCount}`
    )
  }

  // Axiom count mismatch -- only flag undercounts (meta claims fewer than detected).
  // Per Axiom Integrity Policy, meta.axiomCount must include ALL assumptions: direct
  // axiom declarations + structure-encoded assumptions + axioms inherited via imports.
  // The script only counts direct declarations, so meta.axiomCount may legitimately be
  // higher than detected (e.g., when axioms are inherited via import statements).
  // Flagging overcounts causes false positives and is not actionable. See Issue #9642.
  if (target.meta.claimedAxioms >= 0 && target.actual.axiomCount > target.meta.claimedAxioms) {
    issues.push(`axiom undercount: claims ${target.meta.claimedAxioms}, actual declarations ${target.actual.axiomCount}`)
  }

  // Verified with sorries.
  // "verified" status describes the gallery's main proof file. Aristotle-companion
  // and additionalFiles scaffolds legitimately contain `sorry` (open proof-search
  // targets) without negating a verified main proof, so flag on the main-file count
  // (or a self-contradictory nonzero meta.sorries claim) rather than the chain-aggregate
  // count. Using sorryCount here re-flagged verified+companion entries on every run,
  // an oscillation mirroring the mismatch-check fix in Issue #18137.
  const verifiedSorries = Math.max(target.actual.mainSorryCount, claimed)
  if (target.meta.status === 'verified' && verifiedSorries > 0) {
    issues.push(`status "verified" but has ${verifiedSorries} sorries`)
  }

  // Mathlib wrapper with "original" or "verified" badge
  if (target.actual.hasMajorMathlibDep &&
      (target.meta.badge === 'original' || target.meta.badge === 'verified')) {
    issues.push(`badge "${target.meta.badge}" but directly calls major Mathlib theorem`)
  }

  return issues
}

function analyzeProof(id: string, galleryPath: string, tracker: Tracker): AuditTarget | null {
  const metaPath = path.join(galleryPath, 'meta.json')
  if (!fs.existsSync(metaPath)) return null

  let meta: RawMetaFile
  try {
    meta = JSON.parse(fs.readFileSync(metaPath, 'utf-8'))
  } catch {
    return null
  }

  const proofMeta = meta.meta || {}
  // proofRepoPath is always a string path; leanFile may be an object (metadata)
  const leanFileRaw = proofMeta.proofRepoPath || (typeof proofMeta.leanFile === 'string' ? proofMeta.leanFile : '')
  const leanFile = typeof leanFileRaw === 'string' ? leanFileRaw : ''
  const leanPath = leanFile ? path.join('proofs', leanFile.replace(/^proofs\//, '')) : null

  // Actual counts from Lean file(s) — includes submodules and additionalFiles
  let sorryCount = 0
  let mainSorryCount = 0
  let axiomCount = 0
  let trueStubCount = 0
  const hasMajorMathlibDep = false

  const allLeanFiles = leanPath ? resolveAllLeanFiles(leanPath, proofMeta) : []
  for (let i = 0; i < allLeanFiles.length; i++) {
    const filePath = allLeanFiles[i]
    const rawContent = fs.readFileSync(filePath, 'utf-8')
    // Strip comments to avoid counting sorry/True in comments (Issue #6130)
    const content = stripLeanComments(rawContent)

    const fileSorryCount = (content.match(/\bsorry\b/g) || []).length
    sorryCount += fileSorryCount
    // resolveAllLeanFiles puts the main proofRepoPath first; track its sorries
    // separately so meta.sorries claims using the main-file-only convention
    // (PR #18127) can validate alongside chain-aggregate claims (PR #18120).
    if (i === 0) mainSorryCount = fileSorryCount
    axiomCount += (content.match(/^(?:(?:private|noncomputable)\s+)*axiom /gm) || []).length

    // True stubs: only count theorem/lemma declarations, not example (Issue #6130).
    // A genuine True stub proves `True` as its *entire* conclusion (`: True :=`,
    // `: True := by ...`, or bare `: True`). Do NOT flag declarations where `True`
    // is merely part of a larger proposition, e.g. the Aristotle answer idiom
    // `answer : True ↔ ∃ x, P x := by ...` (real content is the RHS existential) or
    // helper lemmas like `True ↔ True`. Requiring the type to terminate at `True`
    // (followed by `:=` or end-of-line) removes a recurring erdos-741 false positive.
    for (const line of content.split('\n')) {
      const trimmed = line.trim()
      if (/^(theorem|lemma)\b/.test(trimmed) && /(:=\s*trivial\b|:\s*True\s*(?::=|$))/.test(trimmed)) {
        trueStubCount++
      }
    }
  }

  const trackerEntry = tracker.entries[id]
  const auditCount = trackerEntry?.auditCount || 0
  const lastAudited = trackerEntry?.lastAudited || null

  const target: AuditTarget = {
    id,
    galleryPath,
    leanPath,
    auditCount,
    lastAudited,
    priority: 0,
    detectedIssues: [],
    meta: {
      status: proofMeta.status || 'unknown',
      badge: proofMeta.badge || 'unknown',
      claimedSorries: proofMeta.sorries ?? proofMeta.sorryCount ?? -1,
      // leanFile.axiomCount counts only the main file; meta.axiomCount counts the
      // full import chain. When we aggregate detection across additionalFiles or
      // followed imports, compare against meta.axiomCount to avoid false-positive
      // undercounts (single-file claim vs multi-file actual).
      claimedAxioms: (allLeanFiles.length > 1)
        ? (proofMeta.axiomCount ?? -1)
        : ((typeof meta.leanFile === 'object' && meta.leanFile !== null && meta.leanFile.axiomCount !== undefined)
            ? meta.leanFile.axiomCount
            : (proofMeta.axiomCount ?? -1)),
    },
    actual: {
      sorryCount,
      mainSorryCount,
      axiomCount,
      trueStubCount,
      hasMajorMathlibDep,
    },
  }

  target.detectedIssues = detectIssues(target)

  // Priority: issues first, then never-audited, then oldest audit
  const hasIssues = target.detectedIssues.length > 0
  const hasCritical = target.detectedIssues.some(i => i.startsWith('CRITICAL'))
  const daysSinceAudit = lastAudited
    ? (Date.now() - new Date(lastAudited).getTime()) / (1000 * 60 * 60 * 24)
    : 999

  if (hasCritical) target.priority = 10000
  else if (hasIssues) target.priority = 5000 + daysSinceAudit
  else if (auditCount === 0) target.priority = 1000 + daysSinceAudit
  else target.priority = daysSinceAudit

  return target
}

function main() {
  const args = process.argv.slice(2)
  if (args.includes('--help') || args.includes('-h')) {
    printUsage()
    return
  }

  const showAll = args.includes('--all')
  const showJson = args.includes('--json')
  const showStats = args.includes('--stats')
  const showNext = args.includes('--next')
  const showIssues = args.includes('--issues')

  const tracker = loadTracker()
  const targets: AuditTarget[] = []

  // Scan gallery
  if (!fs.existsSync(GALLERY_DIR)) {
    console.error(`Gallery directory not found: ${GALLERY_DIR}`)
    process.exit(1)
  }

  for (const entry of fs.readdirSync(GALLERY_DIR)) {
    const galleryPath = path.join(GALLERY_DIR, entry)
    if (!fs.statSync(galleryPath).isDirectory()) continue
    if (entry === 'node_modules') continue

    const target = analyzeProof(entry, galleryPath, tracker)
    if (target) targets.push(target)
  }

  // Sort by priority (highest first)
  targets.sort((a, b) => b.priority - a.priority)

  // Filter to issues only if requested
  const display = showIssues
    ? targets.filter(t => t.detectedIssues.length > 0)
    : targets

  if (showStats) {
    const total = targets.length
    const audited = targets.filter(t => t.auditCount > 0).length
    const withIssues = targets.filter(t => t.detectedIssues.length > 0).length
    const critical = targets.filter(t => t.detectedIssues.some(i => i.startsWith('CRITICAL'))).length

    if (showJson) {
      console.log(JSON.stringify({ total, audited, unaudited: total - audited, withIssues, critical }))
    } else {
      console.log(`Gallery Audit Status:`)
      console.log(`  Total proofs:     ${total}`)
      console.log(`  Audited:          ${audited}`)
      console.log(`  Unaudited:        ${total - audited}`)
      console.log(`  With issues:      ${withIssues}`)
      console.log(`  Critical issues:  ${critical}`)
    }
    return
  }

  if (showNext) {
    if (display.length === 0) {
      console.log('No targets need auditing.')
      return
    }
    const t = display[0]
    if (showJson) {
      console.log(JSON.stringify(t))
    } else {
      console.log(t.id)
    }
    return
  }

  const limit = showAll ? display.length : 10
  const shown = display.slice(0, limit)

  if (showJson) {
    console.log(JSON.stringify(shown, null, 2))
    return
  }

  console.log(`Top ${shown.length} audit targets (of ${display.length} total):\n`)
  for (const t of shown) {
    const issues = t.detectedIssues.length > 0
      ? ` ❌ ${t.detectedIssues.join('; ')}`
      : ' ✓'
    const audited = t.auditCount > 0
      ? `(${t.auditCount}x, last ${t.lastAudited?.slice(0, 10)})`
      : '(never audited)'
    console.log(`  ${t.id} ${audited} [${t.meta.status}/${t.meta.badge}]${issues}`)
  }
}

main()
