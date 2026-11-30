#!/usr/bin/env npx tsx
/**
 * Consistency check for the Learn page content (src/data/learn.ts).
 *
 * The Learn page quotes Lean source and states each featured entry's status.
 * Both can drift when a proof file or its metadata is edited, so this script
 * re-checks them against the repository:
 *
 *   - every slug (tracks, primer excerpts, tactic examples) is a directory
 *     under src/data/proofs/ with a meta.json
 *   - every track entry's title and status equal meta.json's
 *   - every excerpt's file is that entry's Lean file, and its code equals the
 *     file's lines starting at startLine
 *   - section ids, track ids and primer ids are unique
 *
 * No test framework is installed in this repo; this is a self-contained tsx
 * script that exits non-zero if any check fails (mirrors scripts/tests/*).
 *
 * Excerpts are pinned to exact line numbers in the Lean files, so an unrelated
 * edit to a quoted proof makes this fail. For that reason it is NOT part of
 * `make test`: run it by hand after editing src/data/learn.ts or a quoted Lean
 * file, and re-pin the line numbers if the excerpt merely moved.
 *
 * Run: pnpm test:learn-data
 */

import * as fs from 'fs'
import * as path from 'path'
import { fileURLToPath } from 'url'
import {
  LEARN_SECTIONS,
  PRIMER_STEPS,
  TACTICS,
  TACTICS_INTRO,
  TRACKS,
  TRACKS_INTRO,
  PRIMER_INTRO,
  EXTERNAL_RESOURCES,
  type LeanExcerpt,
} from '../../src/data/learn'

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..')
const PROOFS_DATA = path.join(REPO_ROOT, 'src', 'data', 'proofs')

const failures: string[] = []
let checks = 0

function check(condition: boolean, message: string): void {
  checks++
  if (!condition) failures.push(message)
}

interface Meta {
  title?: string
  meta?: { status?: string; proofRepoPath?: string }
}

function readMeta(slug: string): Meta | null {
  const file = path.join(PROOFS_DATA, slug, 'meta.json')
  if (!fs.existsSync(file)) return null
  return JSON.parse(fs.readFileSync(file, 'utf8')) as Meta
}

function checkUnique(label: string, ids: string[]): void {
  check(new Set(ids).size === ids.length, `${label}: ids are not unique (${ids.join(', ')})`)
}

function checkExcerpt(label: string, excerpt: LeanExcerpt): void {
  const meta = readMeta(excerpt.slug)
  check(meta !== null, `${label}: slug "${excerpt.slug}" has no src/data/proofs/${excerpt.slug}/meta.json`)
  if (!meta) return

  check(
    meta.title === excerpt.entryTitle,
    `${label}: entryTitle "${excerpt.entryTitle}" != meta title "${meta.title}"`
  )
  if (meta.meta?.proofRepoPath) {
    check(
      `proofs/${meta.meta.proofRepoPath}` === excerpt.file,
      `${label}: file "${excerpt.file}" is not the entry's Lean file "proofs/${meta.meta.proofRepoPath}"`
    )
  }

  const leanFile = path.join(REPO_ROOT, excerpt.file)
  check(fs.existsSync(leanFile), `${label}: ${excerpt.file} does not exist`)
  if (!fs.existsSync(leanFile)) return

  const fileLines = fs.readFileSync(leanFile, 'utf8').split('\n')
  const want = excerpt.code.split('\n')
  const got = fileLines.slice(excerpt.startLine - 1, excerpt.startLine - 1 + want.length)
  check(
    got.join('\n') === want.join('\n'),
    `${label}: excerpt does not match ${excerpt.file} at line ${excerpt.startLine}\n` +
      `    expected: ${JSON.stringify(want.join('\n'))}\n` +
      `    found:    ${JSON.stringify(got.join('\n'))}`
  )
}

// --- ids -------------------------------------------------------------------

checkUnique('LEARN_SECTIONS', LEARN_SECTIONS.map((s) => s.id))
checkUnique('TRACKS', TRACKS.map((t) => t.id))
checkUnique('PRIMER_STEPS', PRIMER_STEPS.map((s) => s.id))
checkUnique('TACTICS', TACTICS.map((t) => t.name))

// --- counts stated in prose ------------------------------------------------

const NUMBER_WORDS = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten',
  'eleven', 'twelve', 'thirteen', 'fourteen', 'fifteen', 'sixteen', 'seventeen', 'eighteen', 'nineteen', 'twenty']

function checkStatedCount(label: string, text: string, count: number): void {
  const word = NUMBER_WORDS[count]
  check(
    word !== undefined && text.toLowerCase().includes(word),
    `${label}: text does not say "${word ?? count}" but there are ${count} items`
  )
}

checkStatedCount('PRIMER_INTRO', PRIMER_INTRO, PRIMER_STEPS.length)
checkStatedCount('TRACKS_INTRO', TRACKS_INTRO, TRACKS.length)
checkStatedCount('TACTICS_INTRO', TACTICS_INTRO, TACTICS.length)

// --- tracks ----------------------------------------------------------------

const featured: string[] = []
for (const track of TRACKS) {
  check(track.entries.length > 0, `track "${track.id}" has no entries`)
  for (const entry of track.entries) {
    featured.push(entry.slug)
    const label = `track "${track.id}" entry "${entry.slug}"`
    const meta = readMeta(entry.slug)
    check(meta !== null, `${label}: no src/data/proofs/${entry.slug}/meta.json`)
    if (!meta) continue
    check(meta.title === entry.title, `${label}: title "${entry.title}" != meta title "${meta.title}"`)
    check(
      meta.meta?.status === entry.status,
      `${label}: status "${entry.status}" != meta.status "${meta.meta?.status}"`
    )
  }
}
checkUnique('featured entries', featured)

// The first track is read in order: the import-free file comes first.
check(
  TRACKS[0]?.entries[0]?.slug === 'russell-1-plus-1' && TRACKS[0]?.entries[1]?.slug === 'sqrt2-examples',
  'first track must start with russell-1-plus-1, then sqrt2-examples'
)
check(TACTICS.some((t) => t.name === 'by_cases'), 'glossary has no by_cases entry')

// --- excerpts --------------------------------------------------------------

for (const step of PRIMER_STEPS) checkExcerpt(`primer step "${step.id}"`, step.excerpt)
for (const tactic of TACTICS) checkExcerpt(`tactic "${tactic.name}"`, tactic.example)

// --- external links --------------------------------------------------------

for (const resource of EXTERNAL_RESOURCES) {
  check(resource.url.startsWith('https://'), `resource "${resource.name}": url is not https`)
}

// --- report ----------------------------------------------------------------

if (failures.length > 0) {
  console.error(`learn-data: ${failures.length} of ${checks} checks failed`)
  for (const failure of failures) console.error(`  - ${failure}`)
  process.exit(1)
}
console.log(`learn-data: ${checks} checks passed`)
