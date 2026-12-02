# Roadmap

Last reviewed: 2026-12-01.

Lean Genius is a learning and teaching resource: a gallery of annotated Lean 4
proofs that a newcomer can read. The automated research program that produced
much of the gallery is paused (see [Paused](#paused)). The governing statement of
direction is the "Project Direction" section of [CLAUDE.md](CLAUDE.md); if this
file and that section disagree, that section wins.

This roadmap describes the kind of work that is in scope. It makes no schedule
commitments, and it does not propose new research or new problem coverage.

## Current state (2026-12-01)

Counts are rounded down and dated because they go stale; the commands that
produce them are listed so they can be re-run.

| What | Size | How it was counted |
|------|------|--------------------|
| Gallery entries | over 4,800 | `ls src/data/proofs/*/meta.json \| wc -l` |
| Lean files under `proofs/Proofs/` | over 6,000 | `git ls-files 'proofs/Proofs/*.lean' \| wc -l` |
| Erdős problem entries (snapshot) | over 1,500 | `ls -d src/data/proofs/erdos-*/ \| wc -l` |
| Archived research problems | over 2,600 | `ls -d research/problems/*/ \| wc -l` |

- Site: [leangenius.org](https://leangenius.org), with a starting page for
  newcomers at [/learn](https://leangenius.org/learn).
- Lean toolchain: 4.31.0 (`proofs/lean-toolchain`), with Mathlib.
- Lean builds go through `./proofs/scripts/docker-build.sh`; direct
  `lake build` is not safe on this project (see CLAUDE.md).
- Checks on gallery data run as part of `pnpm build`. There is no CI workflow
  that builds proofs or validates data on pull requests (`.github/workflows/`
  holds only branch cleanup and issue labelling).
- No releases are cut: `package.json` is at version 0.0.0 and there is no
  project changelog.

## In scope: depth and correctness

The direction is depth over breadth. All existing gallery entries stay available
and first-class; nothing is hidden, archived or demoted without the owner's
say-so. For a given entry, "done" means all three of the following hold.

### Annotation quality

- The annotations explain the proof to a reader who is learning: what each step
  does and why, not a restatement of the Lean syntax.
- Annotation line ranges point at the lines they describe in the current Lean
  file (`pnpm annotations:validate` reports no errors for the entry).
- Prose in `meta.json` and the annotations describes what the Lean file
  contains, not what an earlier version contained or what was planned.

### Correct statements

- The Lean statement says what the entry's title and description say it does,
  with no vacuous, trivially true or inconsistent formulations.
- Every `axiom` is a true statement of the result it stands in for.
- The file builds on the pinned toolchain through the Docker wrapper.

### Honest status

- `status`, `badge` and `axiomCount` follow the Axiom Integrity Policy in
  CLAUDE.md: `verified` only with no sorries, no `axiom` declarations and no
  assumptions carried in structure fields; substantive use of `native_decide`
  is counted and disclosed; when in doubt, `axiomatized`.
- Open problems and conjectures are `axiomatized`, with the conditions written
  out in `assumptions`.
- External results are described with dated, hedged wording ("machine-verified
  in Lean" is not "peer reviewed"), and an entry's local status changes only
  when the proof is actually imported.
- Erdős problem statuses are a snapshot. The current source is
  [teorth/erdosproblems](https://github.com/teorth/erdosproblems);
  erdosproblems.com is not scraped.

Site work that serves readers (the Learn page, navigation, search, page
performance) is in scope on the same terms.

## Paused

The automated research program is paused as of 2026-11-30. This covers the
Researcher, Seeker, Aristotle, Erdős Enhancer and Herald agents, and with them
new research on open problems and new problem coverage. They are not started
unless the owner asks.

- The record of that work stays on the site as the Research Archive at
  [leangenius.org/research](https://leangenius.org/research). Its statuses are a
  snapshot, not a live tracker.
- The research files stay in the repository under `research/problems/` and
  `src/data/research/`.
- The rules for agents are in "Project Direction" in [CLAUDE.md](CLAUDE.md).
  [START_WORK.md](START_WORK.md) is kept as a record of how the agent team was
  launched.

## Undecided

The owner has not decided these, and this file does not decide them.

- Whether, when or in what form the research program resumes.
- The order in which entries get depth and correctness work, and whether there
  is a target for how many reach the "done" bar above.
- Which of the remaining agents (Enricher, Auditor, Mechanic, Deployer, Tester)
  are run, and how often.
- Release hygiene: whether to adopt a changelog and real version numbers or to
  record that the deploy cadence replaces releases (issue #43688).
- What happens to [PROOFS_ROADMAP.md](PROOFS_ROADMAP.md), a December 2025 list
  of proofs to add that is no longer maintained.

## History

The first version of this file (January 2026) planned complete Erdős coverage
and increasingly autonomous research agents. That plan was superseded on
2026-11-30; the old text is in the git history of this file.
