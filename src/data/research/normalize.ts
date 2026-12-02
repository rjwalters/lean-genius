import type { ResearchProblem } from '../../types/research'

function isRecord(v: unknown): v is Record<string, unknown> {
  return typeof v === 'object' && v !== null && !Array.isArray(v)
}

function asArray<T = unknown>(v: unknown): T[] {
  return Array.isArray(v) ? (v as T[]) : []
}

function asString(v: unknown): string {
  return typeof v === 'string' ? v : ''
}

/**
 * Coerce a research problem JSON into the shape the detail page reads.
 *
 * The files under `src/data/research/problems/` were written by many agents over
 * a long period and do not all follow `ResearchProblem`: `problemStatement` is a
 * plain string in some and absent in others, `currentState` is sometimes a
 * string, `knowledge` is sometimes a list, and `slug`/`title` are sometimes
 * recorded as `id`/`name`. The page dereferences these fields directly, so an
 * unexpected shape crashed it into the error boundary. This fills in neutral
 * defaults and never invents content: a missing statement stays empty.
 */
export function normalizeResearchProblem(raw: unknown, slug: string): ResearchProblem | undefined {
  if (!isRecord(raw)) return undefined

  const ps = raw.problemStatement
  const problemStatement = isRecord(ps)
    ? { ...ps, formal: asString(ps.formal), plain: asString(ps.plain), whyMatters: asArray<string>(ps.whyMatters) }
    : { formal: '', plain: asString(ps), whyMatters: [] }

  const cs = raw.currentState
  const currentState = isRecord(cs)
    ? {
        ...cs,
        phase: cs.phase ?? raw.phase ?? 'NEW',
        since: asString(cs.since),
        focus: asString(cs.focus),
        nextAction: asString(cs.nextAction),
        blockers: asArray(cs.blockers),
      }
    : { phase: raw.phase ?? 'NEW', since: '', iteration: 0, focus: asString(cs), nextAction: '', blockers: [] }

  const kn = raw.knowledge
  const knowledge = isRecord(kn)
    ? {
        ...kn,
        progressSummary: asString(kn.progressSummary),
        builtItems: asArray(kn.builtItems),
        insights: asArray(kn.insights),
        mathlibGaps: asArray(kn.mathlibGaps),
        nextSteps: asArray(kn.nextSteps),
      }
    : { progressSummary: '', builtItems: [], insights: asArray(kn).filter((x) => typeof x === 'string'), mathlibGaps: [], nextSteps: [] }

  return {
    ...raw,
    slug: asString(raw.slug) || asString(raw.id) || slug,
    title: asString(raw.title) || asString(raw.name) || slug,
    phase: raw.phase ?? currentState.phase,
    problemStatement,
    currentState,
    knowledge,
    tags: asArray<string>(raw.tags),
    relatedProofs: asArray<string>(raw.relatedProofs),
    leanFiles: Array.isArray(raw.leanFiles) ? raw.leanFiles : undefined,
  } as unknown as ResearchProblem
}
