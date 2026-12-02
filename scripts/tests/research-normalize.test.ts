/**
 * Every research problem JSON must normalize to the shape ResearchProblemPage
 * dereferences, so no data file can crash the page into the error boundary.
 */
import * as fs from 'fs'
import * as path from 'path'
import { fileURLToPath } from 'url'
import { normalizeResearchProblem } from '../../src/data/research/normalize'

const dir = path.join(path.dirname(fileURLToPath(import.meta.url)), '../../src/data/research/problems')
let checked = 0
const failures: string[] = []

for (const file of fs.readdirSync(dir).filter((f) => f.endsWith('.json'))) {
  const slug = file.replace(/\.json$/, '')
  let raw: unknown
  try {
    raw = JSON.parse(fs.readFileSync(path.join(dir, file), 'utf8'))
  } catch {
    continue // unparseable files are reported by the build, not here
  }
  const p = normalizeResearchProblem(raw, slug)
  checked++
  const ok =
    p !== undefined &&
    typeof p.slug === 'string' && p.slug !== '' &&
    typeof p.title === 'string' && p.title !== '' &&
    typeof p.problemStatement === 'object' &&
    typeof p.problemStatement.plain === 'string' &&
    typeof p.problemStatement.formal === 'string' &&
    Array.isArray(p.problemStatement.whyMatters) &&
    typeof p.currentState === 'object' && p.currentState !== null &&
    Array.isArray(p.currentState.blockers) &&
    typeof p.knowledge === 'object' && p.knowledge !== null &&
    Array.isArray(p.knowledge.builtItems) &&
    Array.isArray(p.knowledge.insights) &&
    Array.isArray(p.knowledge.mathlibGaps) &&
    Array.isArray(p.knowledge.nextSteps) &&
    Array.isArray(p.tags) &&
    Array.isArray(p.relatedProofs)
  if (!ok) failures.push(slug)
}

for (const bad of [null, 'text', 42, []]) {
  if (normalizeResearchProblem(bad, 'x') !== undefined) failures.push(`non-object input ${JSON.stringify(bad)}`)
}

if (failures.length > 0) {
  console.error(`research-normalize: ${failures.length} failure(s): ${failures.slice(0, 20).join(', ')}`)
  process.exit(1)
}
console.log(`research-normalize: ${checked} problem files normalize to the page shape`)
