/**
 * Integration tooling for external Erdős problem repositories
 *
 * Syncs data from:
 * - teorth/erdosproblems: Authoritative metadata (status, tags, prize, OEIS)
 * - google-deepmind/formal-conjectures: Lean formalizations
 *
 * Outputs:
 * - Enriched problem data with cross-references
 * - Gallery candidates (proved + formalized)
 * - Research candidates (open + formalized = good proof targets)
 *
 * Upstream schema note (teorth/erdosproblems, split discussed in its issue #346):
 * each problem now carries `informal_status` (the mathematical status) and
 * `formal_status` (whether a *solution* is formalized: "unformalized" | "Lean").
 * The old `status.state` is derived from the two and may read e.g.
 * "disproved (Lean)" or "open (Lean)", so it must not be compared against the
 * plain state names. This script reads `informal_status` and falls back to
 * `status` with the suffix stripped.
 *
 * `--check-gallery` compares each gallery entry's `meta.erdosProblemStatus`
 * with upstream; it needs only problems.yaml (not formal-conjectures).
 * Point the script at any local clone with `--erdos-dir <path>` or the
 * ERDOS_PROBLEMS_DIR environment variable. Nothing here touches the network.
 */

import { readFileSync, writeFileSync, existsSync, readdirSync } from 'fs'
import { join, dirname, resolve } from 'path'
import { createRequire } from 'node:module'

const ROOT_DIR = join(dirname(import.meta.url.replace('file://', '')), '../..')
const DEFAULT_ERDOS_PROBLEMS_DIR = join(ROOT_DIR, 'external/erdosproblems')
let ERDOS_PROBLEMS_DIR = process.env.ERDOS_PROBLEMS_DIR
  ? resolve(process.env.ERDOS_PROBLEMS_DIR)
  : DEFAULT_ERDOS_PROBLEMS_DIR
const GALLERY_DIR = join(ROOT_DIR, 'src/data/proofs')
const FORMAL_CONJECTURES_DIR = join(ROOT_DIR, 'external/formal-conjectures')
const OUTPUT_DIR = join(ROOT_DIR, 'scripts/erdos/data')
const require = createRequire(import.meta.url)

type ParseYaml = (content: string) => unknown

let cachedParseYaml: ParseYaml | undefined

function getYamlParser(): ParseYaml {
  if (cachedParseYaml) {
    return cachedParseYaml
  }

  try {
    cachedParseYaml = (require('yaml') as { parse: ParseYaml }).parse
    return cachedParseYaml
  } catch (err) {
    const code = err && typeof err === 'object' && 'code' in err
      ? String((err as { code?: unknown }).code)
      : ''
    if (code === 'MODULE_NOT_FOUND' || code === 'ERR_MODULE_NOT_FOUND') {
      throw new Error('The yaml package is required for external sync. Run pnpm install, then retry.')
    }
    throw err
  }
}

/**
 * Problem metadata from teorth/erdosproblems
 */
export type InformalState =
  | 'open' | 'proved' | 'disproved' | 'solved' | 'falsifiable' | 'verifiable'
  | 'decidable' | 'not provable' | 'not disprovable' | 'independent'

const INFORMAL_STATES: readonly string[] = [
  'open', 'proved', 'disproved', 'solved', 'falsifiable', 'verifiable',
  'decidable', 'not provable', 'not disprovable', 'independent',
]

export interface ExternalProblemMeta {
  number: string
  prize?: string
  /** Mathematical status, ignoring formalization (current schema). */
  informal_status?: {
    state: InformalState
    last_update?: string
    note?: string
  }
  /** Whether a *solution* has been formalized in a proof assistant (current schema). */
  formal_status?: {
    state: string // 'unformalized' | 'Lean'
    last_update?: string
    url?: string
    note?: string
  }
  /**
   * Derived upstream from informal_status + formal_status, e.g. "proved (Lean)".
   * In the pre-split schema this held the plain informal state.
   */
  status?: {
    state: string
    last_update?: string
    note?: string
  }
  oeis?: string[]
  /** Whether the problem *statement* is formalized in formal-conjectures. */
  formalized?: {
    state: 'yes' | 'no'
    last_update?: string
  }
  tags?: string[]
  comments?: string
}

/**
 * The informal (mathematical) state of a problem under either schema:
 * `informal_status.state` when present, otherwise `status.state` with any
 * trailing " (<proof assistant>)" removed. Throws on a value this script does
 * not know, so that a further upstream schema change is noticed.
 */
export function getInformalState(prob: ExternalProblemMeta): InformalState {
  const raw = prob.informal_status?.state
    ?? (prob.status?.state ?? '').replace(/\s*\([^)]*\)\s*$/, '')
  if (!INFORMAL_STATES.includes(raw)) {
    throw new Error(`Problem ${prob.number}: unrecognized upstream status "${raw}"`)
  }
  return raw as InformalState
}

/**
 * The solution-formalization state under either schema: `formal_status.state`
 * when present, otherwise the parenthesized suffix of `status.state`,
 * otherwise "unformalized".
 */
export function getFormalState(prob: ExternalProblemMeta): string {
  if (prob.formal_status?.state) return prob.formal_status.state
  const m = (prob.status?.state ?? '').match(/\(([^)]*)\)\s*$/)
  return m ? m[1] : 'unformalized'
}

/**
 * Lean formalization info
 */
export interface LeanFormalization {
  problemNumber: number
  filePath: string
  hasProof: boolean // true if no `sorry` in file
  theorems: string[]
  categories: string[] // e.g., 'research open', 'research solved', 'undergraduate'
}

/**
 * Combined problem data from all sources
 */
export interface EnrichedProblem {
  number: number
  // From erdosproblems YAML
  /** Informal (mathematical) status; never carries a "(Lean)" suffix. */
  status: InformalState
  statusLastUpdate?: string
  /** Upstream formal_status: whether a solution is formalized ('unformalized' | 'Lean'). */
  solutionFormalStatus: string
  prize?: string
  tags: string[]
  oeis: string[]
  comments?: string
  // From formal-conjectures
  hasLeanFormalization: boolean
  leanFilePath?: string
  leanHasProof: boolean
  leanTheorems: string[]
  leanCategories: string[]
  // Computed
  isGalleryCandidate: boolean // proved/solved + formalized
  isResearchCandidate: boolean // open + formalized (good target)
  isProofTarget: boolean // formalized + no proof (has sorry)
}

/**
 * Parse the problems.yaml file from erdosproblems repo
 */
export function parseProblemsYaml(erdosDir: string = ERDOS_PROBLEMS_DIR): ExternalProblemMeta[] {
  const yamlPath = join(erdosDir, 'data/problems.yaml')
  if (!existsSync(yamlPath)) {
    throw new Error(`problems.yaml not found at ${yamlPath}. Run: git submodule update --init, or pass --erdos-dir <local clone of teorth/erdosproblems>`)
  }
  const content = readFileSync(yamlPath, 'utf-8')
  const parseYaml = getYamlParser()
  return parseYaml(content) as ExternalProblemMeta[]
}

/**
 * Scan formal-conjectures for Erdős problem Lean files
 */
export function scanLeanFormalizations(): Map<number, LeanFormalization> {
  const erdosDir = join(FORMAL_CONJECTURES_DIR, 'FormalConjectures/ErdosProblems')
  if (!existsSync(erdosDir)) {
    throw new Error(`ErdosProblems dir not found at ${erdosDir}. Run: git submodule update --init`)
  }

  const formalizations = new Map<number, LeanFormalization>()

  const files = readdirSync(erdosDir).filter(f => f.endsWith('.lean'))
  for (const file of files) {
    const match = file.match(/^(\d+)\.lean$/)
    if (!match) continue

    const problemNumber = parseInt(match[1])
    const filePath = join(erdosDir, file)
    const content = readFileSync(filePath, 'utf-8')

    // Check for sorry (indicates incomplete proof)
    const hasSorry = /\bsorry\b/.test(content)

    // Extract theorem names
    const theoremMatches = content.matchAll(/theorem\s+([\w.]+)/g)
    const theorems = Array.from(theoremMatches).map(m => m[1])

    // Extract categories from @[category ...] attributes
    const categoryMatches = content.matchAll(/@\[category\s+([^\]]+)\]/g)
    const categories = Array.from(categoryMatches).map(m => m[1].trim())

    formalizations.set(problemNumber, {
      problemNumber,
      filePath: filePath.replace(ROOT_DIR + '/', ''),
      hasProof: !hasSorry,
      theorems,
      categories,
    })
  }

  return formalizations
}

/**
 * Enrich problems by combining all data sources
 */
export function enrichProblems(): EnrichedProblem[] {
  console.log('Parsing problems.yaml...')
  const yamlProblems = parseProblemsYaml()
  console.log(`  Found ${yamlProblems.length} problems`)

  console.log('Scanning Lean formalizations...')
  const leanFormalizations = scanLeanFormalizations()
  console.log(`  Found ${leanFormalizations.size} Lean files`)

  const enriched: EnrichedProblem[] = []

  for (const prob of yamlProblems) {
    const num = parseInt(prob.number)
    const lean = leanFormalizations.get(num)

    const status = getInformalState(prob)
    const hasLean = prob.formalized?.state === 'yes'
    const isResolved = ['proved', 'disproved', 'solved'].includes(status)
    const isOpen = status === 'open'

    enriched.push({
      number: num,
      status,
      statusLastUpdate: prob.informal_status?.last_update ?? prob.status?.last_update,
      solutionFormalStatus: getFormalState(prob),
      prize: prob.prize !== 'no' ? prob.prize : undefined,
      tags: prob.tags || [],
      oeis: (prob.oeis || []).filter(o => o !== 'N/A' && !['possible', 'submitted', 'in progress'].includes(o)),
      comments: prob.comments,
      hasLeanFormalization: hasLean,
      leanFilePath: lean?.filePath,
      leanHasProof: lean?.hasProof ?? false,
      leanTheorems: lean?.theorems ?? [],
      leanCategories: lean?.categories ?? [],
      // Gallery candidates: resolved problems with Lean formalizations
      isGalleryCandidate: isResolved && hasLean,
      // Research candidates: open problems with Lean formalizations (good targets)
      isResearchCandidate: isOpen && hasLean,
      // Proof targets: has Lean file but proofs are incomplete (sorry)
      isProofTarget: hasLean && lean !== undefined && !lean.hasProof,
    })
  }

  return enriched
}

/**
 * Generate summary statistics
 */
export interface SyncStats {
  totalProblems: number
  proved: number
  disproved: number
  solved: number
  open: number
  other: number
  withPrize: number
  withLeanFormalization: number
  leanWithProof: number
  leanWithSorry: number
  galleryCandidates: number
  researchCandidates: number
  proofTargets: number
  tagDistribution: Record<string, number>
}

export function computeStats(problems: EnrichedProblem[]): SyncStats {
  const stats: SyncStats = {
    totalProblems: problems.length,
    proved: 0,
    disproved: 0,
    solved: 0,
    open: 0,
    other: 0,
    withPrize: 0,
    withLeanFormalization: 0,
    leanWithProof: 0,
    leanWithSorry: 0,
    galleryCandidates: 0,
    researchCandidates: 0,
    proofTargets: 0,
    tagDistribution: {},
  }

  for (const p of problems) {
    // Status counts
    switch (p.status) {
      case 'proved': stats.proved++; break
      case 'disproved': stats.disproved++; break
      case 'solved': stats.solved++; break
      case 'open': stats.open++; break
      default: stats.other++
    }

    if (p.prize) stats.withPrize++
    if (p.hasLeanFormalization) stats.withLeanFormalization++
    if (p.leanHasProof) stats.leanWithProof++
    if (p.hasLeanFormalization && !p.leanHasProof) stats.leanWithSorry++
    if (p.isGalleryCandidate) stats.galleryCandidates++
    if (p.isResearchCandidate) stats.researchCandidates++
    if (p.isProofTarget) stats.proofTargets++

    // Tag distribution
    for (const tag of p.tags) {
      stats.tagDistribution[tag] = (stats.tagDistribution[tag] || 0) + 1
    }
  }

  return stats
}

/**
 * Export gallery candidates for proof annotation
 */
export interface GalleryCandidate {
  number: number
  status: string
  prize?: string
  tags: string[]
  leanFile: string
  theorems: string[]
  oeis: string[]
  erdosUrl: string
}

export function getGalleryCandidates(problems: EnrichedProblem[]): GalleryCandidate[] {
  return problems
    .filter(p => p.isGalleryCandidate && p.leanFilePath)
    .map(p => ({
      number: p.number,
      status: p.status,
      prize: p.prize,
      tags: p.tags,
      leanFile: p.leanFilePath!,
      theorems: p.leanTheorems,
      oeis: p.oeis,
      erdosUrl: `https://www.erdosproblems.com/${p.number}`,
    }))
    .sort((a, b) => a.number - b.number)
}

/**
 * Export proof targets (formalized but not proved)
 */
export interface ProofTarget {
  number: number
  status: string
  prize?: string
  tags: string[]
  leanFile: string
  theorems: string[]
  categories: string[]
  difficulty: 'undergraduate' | 'research' | 'unknown'
  erdosUrl: string
}

export function getProofTargets(problems: EnrichedProblem[]): ProofTarget[] {
  return problems
    .filter(p => p.isProofTarget && p.leanFilePath)
    .map(p => {
      // Determine difficulty from Lean categories
      let difficulty: ProofTarget['difficulty'] = 'unknown'
      if (p.leanCategories.some(c => c.includes('undergraduate'))) {
        difficulty = 'undergraduate'
      } else if (p.leanCategories.some(c => c.includes('research'))) {
        difficulty = 'research'
      }

      return {
        number: p.number,
        status: p.status,
        prize: p.prize,
        tags: p.tags,
        leanFile: p.leanFilePath!,
        theorems: p.leanTheorems,
        categories: p.leanCategories,
        difficulty,
        erdosUrl: `https://www.erdosproblems.com/${p.number}`,
      }
    })
    .sort((a, b) => {
      // Sort by difficulty (undergraduate first), then by number
      const diffOrder = { undergraduate: 0, research: 1, unknown: 2 }
      const diffDelta = diffOrder[a.difficulty] - diffOrder[b.difficulty]
      return diffDelta !== 0 ? diffDelta : a.number - b.number
    })
}

/**
 * Main sync function
 */
export async function sync(options: { dryRun?: boolean; verbose?: boolean } = {}): Promise<{
  stats: SyncStats
  galleryCandidates: GalleryCandidate[]
  proofTargets: ProofTarget[]
}> {
  const { dryRun = false, verbose = false } = options

  console.log('=== External Erdős Data Sync ===\n')

  // Enrich all problems
  const problems = enrichProblems()

  // Compute statistics
  const stats = computeStats(problems)

  console.log('\n=== Statistics ===')
  console.log(`Total problems: ${stats.totalProblems}`)
  console.log(`Status breakdown:`)
  console.log(`  - Proved: ${stats.proved}`)
  console.log(`  - Disproved: ${stats.disproved}`)
  console.log(`  - Solved: ${stats.solved}`)
  console.log(`  - Open: ${stats.open}`)
  console.log(`  - Other: ${stats.other}`)
  console.log(`With prize: ${stats.withPrize}`)
  console.log(`With Lean formalization: ${stats.withLeanFormalization}`)
  console.log(`  - With complete proof: ${stats.leanWithProof}`)
  console.log(`  - With sorry (incomplete): ${stats.leanWithSorry}`)
  console.log(`Gallery candidates (resolved + Lean): ${stats.galleryCandidates}`)
  console.log(`Research candidates (open + Lean): ${stats.researchCandidates}`)
  console.log(`Proof targets (Lean + sorry): ${stats.proofTargets}`)

  // Get candidates
  const galleryCandidates = getGalleryCandidates(problems)
  const proofTargets = getProofTargets(problems)

  if (verbose) {
    console.log('\n=== Top Tags ===')
    const sortedTags = Object.entries(stats.tagDistribution)
      .sort(([, a], [, b]) => b - a)
      .slice(0, 15)
    for (const [tag, count] of sortedTags) {
      console.log(`  ${tag}: ${count}`)
    }

    console.log('\n=== Gallery Candidates (first 20) ===')
    for (const c of galleryCandidates.slice(0, 20)) {
      console.log(`  #${c.number} [${c.status}] ${c.tags.slice(0, 3).join(', ')}`)
    }

    console.log('\n=== Proof Targets by Difficulty ===')
    const undergrad = proofTargets.filter(p => p.difficulty === 'undergraduate')
    const research = proofTargets.filter(p => p.difficulty === 'research')
    console.log(`  Undergraduate: ${undergrad.length}`)
    for (const t of undergrad.slice(0, 10)) {
      console.log(`    #${t.number} - ${t.theorems[0] || 'unnamed'}`)
    }
    console.log(`  Research: ${research.length}`)
  }

  // Write output files
  if (!dryRun) {
    const { mkdirSync } = await import('fs')
    mkdirSync(OUTPUT_DIR, { recursive: true })

    // Write enriched data
    writeFileSync(
      join(OUTPUT_DIR, 'enriched-problems.json'),
      JSON.stringify(problems, null, 2)
    )
    console.log(`\nWrote ${problems.length} enriched problems to data/enriched-problems.json`)

    // Write gallery candidates
    writeFileSync(
      join(OUTPUT_DIR, 'gallery-candidates.json'),
      JSON.stringify(galleryCandidates, null, 2)
    )
    console.log(`Wrote ${galleryCandidates.length} gallery candidates to data/gallery-candidates.json`)

    // Write proof targets
    writeFileSync(
      join(OUTPUT_DIR, 'proof-targets.json'),
      JSON.stringify(proofTargets, null, 2)
    )
    console.log(`Wrote ${proofTargets.length} proof targets to data/proof-targets.json`)

    // Write stats
    writeFileSync(
      join(OUTPUT_DIR, 'sync-stats.json'),
      JSON.stringify(stats, null, 2)
    )
    console.log(`Wrote statistics to data/sync-stats.json`)
  } else {
    console.log('\n[DRY RUN] Would write files to scripts/erdos/data/')
  }

  return { stats, galleryCandidates, proofTargets }
}

/**
 * Gallery status check: compare `meta.erdosProblemStatus` in
 * src/data/proofs/<slug>/meta.json with upstream.
 *
 * Local enum (src/types/proof.ts, ErdosProblemStatus):
 *   'open' | 'solved' | 'partially-solved' | 'disproved'
 *
 * Mapping from upstream informal_status (definitions in upstream CONTRIBUTING.md):
 *   proved, solved                          -> 'solved'
 *   disproved                               -> 'disproved'
 *   open, falsifiable, verifiable, decidable -> 'open'  (upstream defines all four as open)
 *   not provable, not disprovable, independent -> no local equivalent (null)
 *
 * 'partially-solved' is a local editorial value with no upstream counterpart.
 */
export type GalleryErdosStatus = 'open' | 'solved' | 'partially-solved' | 'disproved'

export function toGalleryStatus(state: InformalState): GalleryErdosStatus | null {
  switch (state) {
    case 'proved':
    case 'solved':
      return 'solved'
    case 'disproved':
      return 'disproved'
    case 'open':
    case 'falsifiable':
    case 'verifiable':
    case 'decidable':
      return 'open'
    default:
      return null
  }
}

export type GalleryCheckVerdict =
  | 'agree'
  | 'update'      // unambiguous: set erdosProblemStatus to `target`
  | 'unresolved'  // needs a human decision; see `reason`

export interface GalleryCheckResult {
  slug: string
  erdosNumber: number
  local: string
  upstreamInformal?: InformalState
  upstreamFormal?: string
  upstreamLastUpdate?: string
  target?: GalleryErdosStatus
  verdict: GalleryCheckVerdict
  reason?: string
  applied?: boolean
}

const LOCAL_PARTIAL = ['partially-solved', 'partially solved', 'partial']
const STATUS_FIELD_RE = /("erdosProblemStatus"\s*:\s*)"([^"\\]*)"/g

export function classifyGalleryStatus(
  local: string,
  prob: ExternalProblemMeta | undefined,
): Pick<GalleryCheckResult, 'verdict' | 'target' | 'reason'> {
  if (!prob) {
    return { verdict: 'unresolved', reason: 'problem number not in upstream problems.yaml' }
  }
  const informal = getInformalState(prob)
  const formal = getFormalState(prob)
  const target = toGalleryStatus(informal)
  if (target === null) {
    return { verdict: 'unresolved', reason: `upstream "${informal}" has no local equivalent` }
  }
  if (local === target) return { verdict: 'agree', target }
  if (target === 'open') {
    if (LOCAL_PARTIAL.includes(local)) {
      // Upstream has no "partial" value; a partial result is compatible with "open".
      return local === 'partially-solved'
        ? { verdict: 'agree', target }
        : { verdict: 'unresolved', target, reason: `local "${local}" is not in the local enum (upstream: ${informal}); probably means partially-solved` }
    }
    if (formal !== 'unformalized') {
      return { verdict: 'unresolved', target, reason: `upstream is "${informal} (${formal})": a solution is formalized but the informal status is still ${informal}; local says "${local}"` }
    }
    if (local === 'solved' || local === 'disproved' || local === 'proved') {
      return { verdict: 'unresolved', target, reason: `local claims "${local}" but upstream informal status is "${informal}" (unformalized); not downgraded automatically` }
    }
  }
  return { verdict: 'update', target }
}

/**
 * Compare (and with `apply`, update in place) gallery erdosProblemStatus values.
 * Only the string value of the single "erdosProblemStatus" key is rewritten;
 * the rest of each meta.json is left byte-for-byte unchanged.
 */
export function checkGalleryStatus(options: { apply?: boolean } = {}): GalleryCheckResult[] {
  const byNumber = new Map<number, ExternalProblemMeta>()
  for (const prob of parseProblemsYaml()) {
    if (/^\d+$/.test(prob.number)) byNumber.set(parseInt(prob.number), prob)
  }

  const results: GalleryCheckResult[] = []
  for (const slug of readdirSync(GALLERY_DIR).sort()) {
    const metaPath = join(GALLERY_DIR, slug, 'meta.json')
    if (!existsSync(metaPath)) continue
    const text = readFileSync(metaPath, 'utf-8')
    if (!text.includes('"erdosProblemStatus"')) continue

    const parsed = JSON.parse(text) as { meta?: { erdosNumber?: unknown; erdosProblemStatus?: unknown } }
    const local = parsed.meta?.erdosProblemStatus
    const erdosNumber = Number(parsed.meta?.erdosNumber)
    if (typeof local !== 'string' || !Number.isInteger(erdosNumber)) continue

    const prob = byNumber.get(erdosNumber)
    const result: GalleryCheckResult = {
      slug,
      erdosNumber,
      local,
      upstreamInformal: prob ? getInformalState(prob) : undefined,
      upstreamFormal: prob ? getFormalState(prob) : undefined,
      upstreamLastUpdate: prob?.informal_status?.last_update ?? prob?.status?.last_update,
      ...classifyGalleryStatus(local, prob),
    }

    // Only the flagship entry `erdos-<N>` records the status of problem N itself.
    // In derived entries (erdos-<N>-oq-01, -wip-01, -incomplete-01, ...) the field
    // is often used for the sub-question, so a difference there is not auto-applied.
    if (result.verdict === 'update' && slug !== `erdos-${erdosNumber}`) {
      result.verdict = 'unresolved'
      result.reason = `derived entry: local "${local}" may describe the sub-question rather than problem #${erdosNumber} (upstream: ${result.upstreamInformal})`
    }

    if (result.verdict === 'update' && options.apply) {
      const matches = Array.from(text.matchAll(STATUS_FIELD_RE))
      if (matches.length !== 1 || matches[0][2] !== local) {
        result.verdict = 'unresolved'
        result.reason = 'could not locate a unique "erdosProblemStatus" field to edit in place'
      } else {
        const updated = text.replace(STATUS_FIELD_RE, `$1"${result.target}"`)
        JSON.parse(updated)
        writeFileSync(metaPath, updated)
        result.applied = true
      }
    }
    results.push(result)
  }
  return results
}

function runGalleryCheck(options: { apply: boolean; json: boolean }): void {
  const results = checkGalleryStatus({ apply: options.apply })
  if (options.json) {
    console.log(JSON.stringify(results, null, 2))
    return
  }
  const updates = results.filter(r => r.verdict === 'update')
  const unresolved = results.filter(r => r.verdict === 'unresolved')
  console.log(`Upstream: ${ERDOS_PROBLEMS_DIR}`)
  console.log(`Gallery entries with erdosProblemStatus: ${results.length}`)
  console.log(`  agree:      ${results.filter(r => r.verdict === 'agree').length}`)
  console.log(`  ${options.apply ? 'updated:   ' : 'to update: '} ${updates.length}`)
  console.log(`  unresolved: ${unresolved.length}`)
  if (updates.length > 0) {
    console.log(`\n=== ${options.apply ? 'Updated' : 'To update (re-run with --apply)'} ===`)
    for (const r of updates) {
      console.log(`  ${r.slug}: ${r.local} -> ${r.target}  (upstream: ${r.upstreamInformal}, ${r.upstreamFormal}, ${r.upstreamLastUpdate ?? 'undated'})`)
    }
  }
  if (unresolved.length > 0) {
    console.log('\n=== Unresolved ===')
    for (const r of unresolved) {
      console.log(`  ${r.slug}: ${r.reason}`)
    }
  }
}

function printUsage(): void {
  console.log(`Usage: npx tsx scripts/erdos/external-sync.ts [options]

Sync external Erdős problem metadata and formal-conjectures Lean files.

Options:
  --dry-run          Preview sync output without writing data files
  --verbose, -v      Show candidate and tag details
  --erdos-dir <path> Read teorth/erdosproblems from this local clone
                     (default: external/erdosproblems, or $ERDOS_PROBLEMS_DIR)
  --check-gallery    Only compare gallery erdosProblemStatus values with
                     upstream (needs problems.yaml only; writes nothing)
  --apply            With --check-gallery: rewrite the unambiguous values in place
  --json             With --check-gallery: print the full result as JSON
  --help, -h         Show this help message`)
}

// CLI entry point
if (import.meta.url === `file://${process.argv[1]}`) {
  const args = process.argv.slice(2)

  if (args.includes('--help') || args.includes('-h')) {
    printUsage()
    process.exit(0)
  }

  const erdosDirIndex = args.indexOf('--erdos-dir')
  if (erdosDirIndex !== -1) {
    const value = args[erdosDirIndex + 1]
    if (!value || value.startsWith('--')) {
      console.error('--erdos-dir requires a path')
      process.exit(1)
    }
    ERDOS_PROBLEMS_DIR = resolve(value)
  }

  const dryRun = args.includes('--dry-run')
  const verbose = args.includes('--verbose') || args.includes('-v')

  if (args.includes('--check-gallery')) {
    try {
      runGalleryCheck({ apply: args.includes('--apply'), json: args.includes('--json') })
    } catch (err) {
      console.error('Gallery status check failed:', err)
      process.exit(1)
    }
  } else {
    sync({ dryRun, verbose }).catch(err => {
      console.error('Sync failed:', err)
      process.exit(1)
    })
  }
}
