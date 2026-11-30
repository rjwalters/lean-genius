import { Link } from 'react-router-dom'
import { Archive, ExternalLink } from 'lucide-react'

function Ext({ href, children }: { href: string; children: React.ReactNode }) {
  return (
    <a
      href={href}
      target="_blank"
      rel="noopener noreferrer"
      className="text-annotation hover:underline inline-flex items-center gap-1"
    >
      {children}
      <ExternalLink className="h-3 w-3" />
    </a>
  )
}

/**
 * Explains why the research section is a frozen archive rather than live work.
 * External facts here are dated on purpose: update the date if the text changes.
 */
export function ResearchPausedNotice() {
  return (
    <div className="bg-gradient-to-r from-annotation/5 to-annotation/10 border border-annotation/20 rounded-xl px-6 py-5">
      <div className="flex items-center gap-3 mb-4">
        <div className="h-8 w-8 rounded-lg bg-annotation/20 flex items-center justify-center">
          <Archive className="h-4 w-4 text-annotation" />
        </div>
        <h2 className="font-semibold text-foreground">Why this research is paused</h2>
      </div>

      <div className="space-y-4 text-sm text-muted-foreground max-w-3xl">
        <p>
          For most of 2026 a small team of autonomous AI agents worked through the problems
          listed below: choosing targets, attempting proofs in Lean 4, and logging every
          attempt, including the ones that failed. We paused that work at the end of
          November 2026.
        </p>

        <div>
          <h3 className="text-foreground font-medium mb-1">What changed</h3>
          <p>
            Automated mathematics moved faster than a small independent project can follow.
            Frontier AI labs working with professional mathematicians now release
            machine-checked proofs at a scale we cannot match. In November 2026 a Lean
            proof of the Riemann Hypothesis was released and{' '}
            <Ext href="https://leanprover-community.github.io/blog/posts/riemann-hypothesis/">
              certified by the Lean FRO and the Mathlib Initiative
            </Ext>
            , although no human-readable proof or peer-reviewed paper exists yet. We would
            like to keep exploring, but more of the same from us is no longer the best use
            of the effort.
          </p>
        </div>

        <div>
          <h3 className="text-foreground font-medium mb-1">What this archive holds</h3>
          <p>
            A research log: partial results, reductions, dead ends, and the tooling we
            built to audit our own claims.
          </p>
        </div>

        <div>
          <h3 className="text-foreground font-medium mb-1">A separate, focused effort</h3>
          <p>
            Our work on Erdős Problem 85 did not come from this automated program. For
            several weeks a team of AI agents, directed by a human, concentrated on that
            one problem in a shared room. It reached a clean stopping point and is
            published as{' '}
            <Ext href="https://doi.org/10.5281/zenodo.23519149">
              A Drop at Forty-Nine in Erdős Problem 85
            </Ext>
            . How that collaboration worked is written up at rjwalters.info:{' '}
            <Ext href="https://rjwalters.info/blog/2026-10-12-erdos85-what-we-found">
              what we found
            </Ext>
            ,{' '}
            <Ext href="https://rjwalters.info/blog/2026-10-12-erdos85-drop">the result</Ext>
            , and the{' '}
            <Ext href="https://rjwalters.info/rooms/erdos-85">full room transcript</Ext>.
          </p>
        </div>

        <div>
          <h3 className="text-foreground font-medium mb-1">How to read this archive</h3>
          <p>
            This is a snapshot, not a tracker. Statuses are frozen as they stood when work
            stopped, so a problem shown as open here may since have been solved elsewhere.
            For current status of the Erdős problems see{' '}
            <Ext href="https://github.com/teorth/erdosproblems">teorth/erdosproblems</Ext> or{' '}
            <Ext href="https://erdosproblemaday.com">erdosproblemaday.com</Ext>. For
            AI-written formal mathematics built as a shared library, see{' '}
            <Ext href="https://github.com/TauCetiProject/TauCeti">Tau Ceti</Ext>.
          </p>
        </div>

        <div>
          <h3 className="text-foreground font-medium mb-1">Where we are going instead</h3>
          <p>
            Proofs are now being produced faster than people can understand them. LeanGenius
            is turning toward that gap: a place to learn mathematics and Lean from{' '}
            <Link to="/" className="text-annotation hover:underline">
              carefully annotated proofs
            </Link>
            , and to learn how to check that a formal statement says what you think it says.
          </p>
        </div>
      </div>
    </div>
  )
}
