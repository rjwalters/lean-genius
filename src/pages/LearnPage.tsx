import { Fragment, useEffect, type ReactNode } from 'react'
import { Link } from 'react-router-dom'
import { ArrowRight, ExternalLink, GraduationCap, Info } from 'lucide-react'
import { Github } from '@/components/icons/Github'
import { UserMenu } from '@/components/auth/UserMenu'
import { Footer } from '@/components/Footer'
import { tokenizeLine, tokenTypeToClass } from '@/lib/lean-tokenizer'
import {
  EXTERNAL_RESOURCES,
  LEARN_SECTIONS,
  PRIMER_INTRO,
  PRIMER_STEPS,
  RESOURCES_INTRO,
  TACTICS,
  TACTICS_INTRO,
  TRACKS,
  TRACKS_INTRO,
  TRUST_PARAGRAPHS,
  WELCOME,
  type LeanExcerpt,
  type LearnStatus,
  type TrackEntry,
} from '@/data/learn'

const SECTION_CLASS = 'max-w-4xl mx-auto px-4 sm:px-6 pb-14 scroll-mt-6'
const EYEBROW_CLASS = 'text-sm font-semibold uppercase tracking-wide text-muted-foreground'

export function LearnPage() {
  // This page is lazy-loaded, so the browser looks for the #fragment before the
  // sections exist. Scroll to it once the page has mounted.
  useEffect(() => {
    const hash = window.location.hash
    if (hash.length < 2) return
    let id = hash.slice(1)
    try {
      id = decodeURIComponent(id)
    } catch {
      // Malformed escape: fall back to the raw fragment.
    }
    document.getElementById(id)?.scrollIntoView()
  }, [])

  return (
    <div className="min-h-screen bg-background">
      {/* Header */}
      <header className="border-b border-border">
        <div className="max-w-6xl mx-auto px-4 sm:px-6 py-4 flex items-center justify-between gap-3">
          <Link to="/" className="text-2xl font-bold tracking-tight">
            Lean<span className="text-annotation">Genius</span>
          </Link>
          <div className="flex items-center gap-3 sm:gap-4">
            <Link
              to="/"
              className="text-sm text-muted-foreground hover:text-foreground transition-colors"
            >
              Proofs
            </Link>
            <span className="text-sm text-annotation font-medium" aria-current="page">
              Learn
            </span>
            <Link
              to="/research"
              className="text-sm text-muted-foreground hover:text-foreground transition-colors"
            >
              Research
            </Link>
            <a
              href="https://github.com/rjwalters/lean-genius"
              target="_blank"
              rel="noopener noreferrer"
              className="hidden sm:block text-muted-foreground hover:text-foreground transition-colors"
              aria-label="View on GitHub"
            >
              <Github className="h-5 w-5" />
            </a>
            <UserMenu />
          </div>
        </div>
      </header>

      {/* Welcome */}
      <section className="max-w-4xl mx-auto px-4 sm:px-6 pt-12 pb-10">
        <div className="flex items-start gap-4 mb-4">
          <div className="h-12 w-12 shrink-0 rounded-xl bg-annotation/20 flex items-center justify-center">
            <GraduationCap className="h-6 w-6 text-annotation" />
          </div>
          <h1 className="text-4xl md:text-5xl font-bold">
            Learn to read <span className="text-annotation">Lean</span>
          </h1>
        </div>
        <p className="text-lg sm:text-xl text-muted-foreground">{WELCOME.lead}</p>
        <div className="mt-4 space-y-3 text-muted-foreground leading-relaxed">
          {WELCOME.paragraphs.map((paragraph) => (
            <p key={paragraph}>
              <RichText text={paragraph} />
            </p>
          ))}
        </div>

        {/* Table of contents */}
        <nav aria-label="On this page" className="mt-8 bg-card border border-border rounded-xl p-4 sm:p-5">
          <h2 className={`${EYEBROW_CLASS} mb-3`}>On this page</h2>
          <ol className="grid gap-x-6 gap-y-2 sm:grid-cols-2 text-sm">
            {LEARN_SECTIONS.map((section, index) => (
              <li key={section.id}>
                <a href={`#${section.id}`} className="text-annotation hover:underline">
                  <span aria-hidden="true" className="text-muted-foreground tabular-nums mr-2">
                    {index + 1}.
                  </span>
                  {section.title}
                </a>
              </li>
            ))}
          </ol>
        </nav>
      </section>

      {/* How to read a Lean proof */}
      <section id="reading" className={SECTION_CLASS}>
        <SectionHeading title={sectionTitle('reading')} intro={PRIMER_INTRO} />
        <ol className="space-y-6">
          {PRIMER_STEPS.map((step, index) => (
            <li key={step.id} className="bg-card border border-border rounded-xl p-4 sm:p-6">
              <h3 className="text-lg font-semibold mb-3">
                <span className="text-annotation tabular-nums mr-2">{index + 1}.</span>
                <RichText text={step.heading} />
              </h3>
              <LeanBlock excerpt={step.excerpt} />
              <div className="mt-4 space-y-3 text-sm sm:text-base text-muted-foreground leading-relaxed">
                {step.body.map((paragraph) => (
                  <p key={paragraph}>
                    <RichText text={paragraph} />
                  </p>
                ))}
              </div>
            </li>
          ))}
        </ol>
      </section>

      {/* Start here */}
      <section id="start-here" className={SECTION_CLASS}>
        <SectionHeading title={sectionTitle('start-here')} intro={TRACKS_INTRO} />
        <ul className="flex flex-wrap gap-2 mb-8 text-sm">
          {TRACKS.map((track) => (
            <li key={track.id}>
              <a
                href={`#track-${track.id}`}
                className="inline-block px-3 py-1 rounded-full border border-border bg-card text-muted-foreground hover:text-foreground hover:border-annotation/50 transition-colors"
              >
                {track.title}
              </a>
            </li>
          ))}
        </ul>
        <div className="space-y-10">
          {TRACKS.map((track, index) => (
            <div key={track.id} id={`track-${track.id}`} className="scroll-mt-6">
              <h3 className="text-xl font-semibold mb-2">
                <span className="text-annotation tabular-nums mr-2">{index + 1}.</span>
                {track.title}
              </h3>
              <p className="text-muted-foreground leading-relaxed mb-4">
                <RichText text={track.blurb} />
              </p>
              <ul className="grid gap-4 md:grid-cols-2">
                {track.entries.map((entry) => (
                  <li key={entry.slug}>
                    <EntryCard entry={entry} />
                  </li>
                ))}
              </ul>
            </div>
          ))}
        </div>
      </section>

      {/* Tactic glossary */}
      <section id="tactics" className={SECTION_CLASS}>
        <SectionHeading title={sectionTitle('tactics')} intro={TACTICS_INTRO} />
        <ul className="flex flex-wrap gap-2 mb-6">
          {TACTICS.map((tactic) => (
            <li key={tactic.name}>
              <a
                href={`#tactic-${tactic.name}`}
                className="inline-block px-2 py-0.5 rounded bg-muted/50 border border-border font-mono text-xs text-annotation hover:border-annotation/50 transition-colors"
              >
                {tactic.name}
              </a>
            </li>
          ))}
        </ul>
        <dl className="space-y-4">
          {TACTICS.map((tactic) => (
            <div
              key={tactic.name}
              id={`tactic-${tactic.name}`}
              className="bg-card border border-border rounded-xl p-4 sm:p-6 scroll-mt-6"
            >
              <dt className="font-mono text-lg font-semibold text-annotation mb-2">{tactic.name}</dt>
              <dd className="space-y-3">
                <p className="text-sm sm:text-base text-muted-foreground leading-relaxed">
                  <RichText text={tactic.plain} />
                </p>
                <p className="text-sm">
                  <span className="text-muted-foreground">On paper: </span>
                  <span className="italic">{tactic.analogy}</span>
                </p>
                <LeanBlock excerpt={tactic.example} />
              </dd>
            </div>
          ))}
        </dl>
      </section>

      {/* What does 'verified' mean? */}
      <section id="verified" className={SECTION_CLASS}>
        <SectionHeading title={sectionTitle('verified')} />
        <div className="bg-card border border-border rounded-xl p-4 sm:p-6 space-y-5">
          {TRUST_PARAGRAPHS.map((paragraph) => (
            <div key={paragraph.heading}>
              <h3 className="font-semibold mb-1">{paragraph.heading}</h3>
              <p className="text-sm sm:text-base text-muted-foreground leading-relaxed">
                <RichText text={paragraph.body} />
              </p>
            </div>
          ))}
        </div>
      </section>

      {/* Keep learning */}
      <section id="keep-learning" className={SECTION_CLASS}>
        <SectionHeading title={sectionTitle('keep-learning')} intro={RESOURCES_INTRO} />
        <ul className="grid gap-4 md:grid-cols-2">
          {EXTERNAL_RESOURCES.map((resource) => (
            <li key={resource.url}>
              <a
                href={resource.url}
                target="_blank"
                rel="noopener noreferrer"
                className="group block h-full bg-card border border-border rounded-xl p-4 sm:p-5 hover:border-annotation/50 transition-colors"
              >
                <h3 className="flex items-center gap-1.5 font-semibold group-hover:text-annotation transition-colors">
                  {resource.name}
                  <ExternalLink className="h-3.5 w-3.5 shrink-0 text-muted-foreground" />
                </h3>
                <p className="mt-1 text-sm text-muted-foreground leading-relaxed">
                  <RichText text={resource.what} />
                </p>
              </a>
            </li>
          ))}
        </ul>
        <p className="mt-8 text-muted-foreground">
          Ready to explore?{' '}
          <Link to="/" className="text-annotation hover:underline">
            Browse the full proof gallery
          </Link>
          .
        </p>
      </section>

      <Footer />
    </div>
  )
}

function sectionTitle(id: string): string {
  return LEARN_SECTIONS.find((section) => section.id === id)?.title ?? ''
}

function SectionHeading({ title, intro }: { title: string; intro?: string }) {
  return (
    <div className="mb-6 border-t border-border pt-10">
      <h2 className="text-2xl sm:text-3xl font-bold">{title}</h2>
      {intro && (
        <p className="mt-2 text-muted-foreground leading-relaxed">
          <RichText text={intro} />
        </p>
      )}
    </div>
  )
}

/** Renders text from the data module, turning `backticked` spans into inline code. */
function RichText({ text }: { text: string }): ReactNode {
  const parts = text.split('`')
  return (
    <>
      {parts.map((part, index) =>
        index % 2 === 1 ? (
          <code
            key={index}
            className="px-1 py-0.5 rounded bg-muted/60 text-[0.9em] text-foreground break-words"
          >
            {part}
          </code>
        ) : (
          <Fragment key={index}>{part}</Fragment>
        )
      )}
    </>
  )
}

/** A syntax-highlighted excerpt with real line numbers and a link to its entry. */
function LeanBlock({ excerpt }: { excerpt: LeanExcerpt }) {
  const lines = excerpt.code.split('\n')
  const lastLine = excerpt.startLine + lines.length - 1
  const lineLabel =
    lines.length === 1 ? `line ${excerpt.startLine}` : `lines ${excerpt.startLine}-${lastLine}`

  // Carry block-comment state from one line to the next.
  const tokenized: ReturnType<typeof tokenizeLine>['tokens'][] = []
  let inBlockComment = false
  for (const line of lines) {
    const result = tokenizeLine(line, inBlockComment)
    tokenized.push(result.tokens)
    inBlockComment = result.endsInBlockComment
  }

  return (
    <figure className="rounded-lg border border-border bg-background overflow-hidden">
      <pre className="overflow-x-auto py-3 text-xs sm:text-sm leading-6">
        <code className="block w-max min-w-full">
          {lines.map((line, lineIndex) => {
            const tokens = tokenized[lineIndex]
            const pieces: ReactNode[] = []
            let lastEnd = 0
            tokens.forEach((token, tokenIndex) => {
              if (token.start > lastEnd) pieces.push(line.slice(lastEnd, token.start))
              pieces.push(
                <span key={tokenIndex} className={tokenTypeToClass(token.type)}>
                  {token.value}
                </span>
              )
              lastEnd = token.end
            })
            if (lastEnd < line.length) pieces.push(line.slice(lastEnd))
            return (
              <span key={lineIndex} className="block pr-4">
                <span
                  aria-hidden="true"
                  className="inline-block w-10 pr-3 text-right text-muted-foreground/60 select-none tabular-nums"
                >
                  {excerpt.startLine + lineIndex}
                </span>
                {pieces}
                {'\n'}
              </span>
            )
          })}
        </code>
      </pre>
      <figcaption className="border-t border-border px-3 py-2 text-xs text-muted-foreground">
        From{' '}
        <Link to={`/proof/${excerpt.slug}`} className="text-annotation hover:underline">
          {excerpt.entryTitle}
        </Link>
        , {lineLabel}
      </figcaption>
    </figure>
  )
}

const STATUS_INFO: Record<LearnStatus, { label: string; className: string; title: string }> = {
  verified: {
    label: 'Verified',
    className: 'bg-green-500/15 text-green-400',
    title: 'Lean accepts the file with no sorry and no added assumptions',
  },
  axiomatized: {
    label: 'Axiomatized',
    className: 'bg-annotation/20 text-annotation',
    title: 'Checked by Lean relative to assumptions the entry states',
  },
}

function EntryCard({ entry }: { entry: TrackEntry }) {
  const status = STATUS_INFO[entry.status]
  return (
    <div className="h-full flex flex-col bg-card border border-border rounded-xl p-4 sm:p-5">
      <div className="flex items-start justify-between gap-3 mb-2">
        <Link
          to={`/proof/${entry.slug}`}
          className="group inline-flex items-start gap-1 font-semibold hover:text-annotation transition-colors"
        >
          <span>{entry.title}</span>
          <ArrowRight className="h-4 w-4 mt-1 shrink-0 text-muted-foreground group-hover:text-annotation transition-colors" />
        </Link>
        <a
          href="#verified"
          title={status.title}
          aria-label={`${status.label}: what this status means`}
          className={`shrink-0 px-2 py-0.5 rounded text-xs font-medium ${status.className}`}
        >
          {status.label}
        </a>
      </div>
      <p className="text-sm text-muted-foreground leading-relaxed">
        <span className="text-foreground">You will learn: </span>
        <RichText text={entry.youWillLearn} />
      </p>
      {entry.caveat && (
        <p className="mt-3 pt-3 border-t border-border flex gap-2 text-xs text-muted-foreground leading-relaxed">
          <Info className="h-3.5 w-3.5 mt-0.5 shrink-0 text-annotation" />
          <span>
            <span className="text-foreground">Know before you read: </span>
            <RichText text={entry.caveat} />
          </span>
        </p>
      )}
    </div>
  )
}
