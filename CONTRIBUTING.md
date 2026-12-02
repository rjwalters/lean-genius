# Contributing to Lean Genius

Thank you for your interest in contributing to the Lean Genius proof gallery! This guide covers the research contribution workflow.

> **Direction (2026-11-30).** Lean Genius is now a learning and teaching resource, and the automated research program is paused. The most useful contributions are to existing entries: clearer annotations, corrected statements, and status fields that say exactly what is machine-checked and what is assumed. The research workflow below is kept as a record; see [ROADMAP.md](ROADMAP.md) and "Project Direction" in `CLAUDE.md`.

## Overview

Lean Genius maintains a gallery of formalized mathematical proofs in Lean 4, along with research documentation tracking progress on open problems. Contributors can help by:

- Researching new problems and documenting findings
- Improving existing proofs
- Building missing Mathlib infrastructure
- Reviewing and testing proofs

## Getting Started

### Prerequisites

- [Lean 4](https://lean-lang.org/install/) and Lake
- [Node.js](https://nodejs.org/) (20.19+, per `engines` in `package.json`) and pnpm
- Git and GitHub CLI (`gh`)
- [Docker](https://docs.docker.com/get-docker/) — required to build Lean proofs
  (the Docker wrapper is the only sanctioned build path)
- **A primed Lean/Mathlib build cache** — a one-time, per-host step. See
  [One-time host cache prime](#one-time-host-cache-prime-required-before-any-lean-build)
  below. **Required before running any autonomous/Loom agent session on a new
  machine.**

### Setup

1. **Fork the repository** on GitHub

2. **Clone your fork:**
   ```bash
   git clone https://github.com/YOUR_USERNAME/lean-genius.git
   cd lean-genius
   ```

3. **Install dependencies:**
   ```bash
   pnpm install
   ```

4. **Rebuild the local research database** (optional, and not possible on a
   fresh clone as of 2026-12-01):
   ```bash
   pnpm db:rebuild
   ```
   This creates `research/db/knowledge.db` from `research/db/schema.sql` and the
   SQL dump files. Those inputs are gitignored and `schema.sql` is absent from the
   repository, so the script exits with "Schema file not found" unless you
   already have them. The website build (`pnpm build`) does not need this
   database.

5. **Prime the Lean build cache** (once per host, only if you will build Lean
   files — see [the next section](#one-time-host-cache-prime-required-before-any-lean-build)
   for what it downloads and how long it takes):
   ```bash
   ./proofs/scripts/prime-cache.sh
   ```

6. **Build proofs** (optional, only if modifying Lean files):
   ```bash
   ./proofs/scripts/docker-build.sh Proofs.YourProof
   ```

   > **Never run `lake build` directly.** It can consume 100GB+ of memory in
   > seconds and crash the host. Always use the Docker wrapper. See the DANGER
   > section in the repository root `CLAUDE.md`.

### One-time host cache prime (required before any Lean build)

A freshly cloned host has neither the Lean toolchain image nor the Mathlib cache
that `./proofs/scripts/docker-build.sh` needs. Both live outside the repo — a
Docker image plus two named Docker volumes shared by every worktree on the host —
so cloning the repo again does not create them, and priming them once serves all
worktrees:

| Artifact | What it is | Approx. size on this host |
|----------|------------|---------------------------|
| `lean4-arm64:v4.36.0` image | elan + the pinned Lean 4.36.0 toolchain | ~4.5 GB |
| `lean-mathlib-packages-v4.36.0` volume | pinned Mathlib source checkout + oleans (`proofs/.lake/packages`) | ~8 GB |
| `lean-mathlib-cache-v4.36.0` volume | this project's build output (`proofs/.lake/build`) | ~2.5 GB, grows with use |

Prime them with a single command, **in the foreground**:

```bash
./proofs/scripts/prime-cache.sh
```

- **Duration:** tens of minutes on a fast connection the first time — the image
  build pulls the Lean toolchain, and `lake exe cache get` fetches ~8,500 Mathlib
  olean files. Budget an hour on a cold host. On an already-primed host the same
  command re-verifies the cache and exits in well under a minute (measured: 25s
  for 8,560 files), which is why it is safe to re-run.
- **Idempotent and resumable:** re-running skips the image build if the image
  exists and skips already-downloaded cache files, so an interrupted run (Ctrl-C,
  reboot, flaky network) resumes rather than restarting.
- **Check without priming:**
  ```bash
  ./proofs/scripts/check-cache-primed.sh     # exit 0 = primed, 1 = cold
  ./proofs/scripts/prime-cache.sh --check    # same check, via the prime script
  ./proofs/scripts/prime-cache.sh --dry-run  # print the plan, change nothing
  ```

#### Why this is a prerequisite for autonomous/Loom operation

`docker-build.sh` runs a fast preflight (metadata lookups only — no container
start, so it costs nothing on a warm host) and **fails fast with the prime
instruction** when the image or volumes are missing, instead of starting the
multi-GB download inline. That is deliberate: an autonomous/headless agent
session that kicks off this download, treats it as a background task and ends
its turn **loses the download when its process exits** — the session reports "no
work done" and the issue it claimed is left untouched (issue #43620; three
builder sessions stalled exactly this way on a fresh host).

So: prime the cache as an attended operator step **before** starting Loom or
Lean-Genius agents on a new machine. If you deliberately want the old inline
behaviour for an attended interactive first build, set
`LEAN_ALLOW_COLD_CACHE=1`.

## Research Contribution Workflow

> **Paused (2026-11-30).** The research program is paused; do not start new
> research or problem-coverage work unless the owner asks. The branch, commit and
> pull-request steps below apply to any change; pull requests target `main`.

### 1. Create a Branch

```bash
git checkout -b research/your-topic
```

### 2. Run Research

Use the `/lean-research` skill in Claude Code, or manually:

1. Check available problems:
   ```bash
   jq '.candidates[] | select(.status == "available")' .lean/state/candidate-pool.json
   ```

2. Work on a problem - update these files:
   - `src/data/research/problems/<id>.json` - structured knowledge
   - `research/problems/<id>/knowledge.md` - session logs (if exists)
   - `.lean/state/candidate-pool.json` - status updates

### 3. Export Database Changes

If you made database changes (new sessions, insights, etc.):

```bash
pnpm db:export
```

This exports the database to merge-friendly SQL files in `research/db/data/`.

### 4. Commit and Push

```bash
git add -A
git commit -m "Research: <problem-id> - brief description"
git push -u origin research/your-topic
```

### 5. Open a Pull Request

```bash
gh pr create --title "Research: <topic>" --body "Summary of findings..."
```

## Data Architecture

### Source of Truth

| File Type | Purpose | Version Controlled |
|-----------|---------|-------------------|
| `src/data/research/problems/*.json` | Problem definitions, current knowledge | Yes |
| `.lean/state/candidate-pool.json` | Problem registry and status | No (gitignored; lives in the main checkout) |
| `research/db/data/*.sql` | Historical sessions, detailed records | No (gitignored; dir may not exist) |
| `research/db/schema.sql` | Research DB schema (read by `pnpm db:rebuild`) | No (gitignored; the file is currently absent — only `research/db/sync_pool.py` is tracked; see the Known-Gaps Ledger in `.lean/roles/COMMON.md`) |
| `research/db/knowledge.db` | Local SQLite database | No (gitignored) |

> `shared/db/schema.ts` is a different schema: the tracked Drizzle definition of the
> website's Cloudflare D1 database (users, sessions, comments), not the research DB.

### Database Workflow

The SQLite database is a **local working copy** rebuilt from SQL dump files:

```
SQL files (research/db/, gitignored) ──db:rebuild──> Local DB (gitignored) ──db:export──> SQL files
```

- `pnpm db:rebuild` - Create local DB from SQL files (needs `research/db/schema.sql`, which is not in the repository; see the table above)
- `pnpm db:export` - Export DB changes to SQL files (run before commit)

### Contributor Attribution

All database tables with contributor data include a `github_username` column. This:
- Tracks who contributed what
- Prevents ID collisions (rows are namespaced by contributor)
- Enables filtering by contributor

Your GitHub username is automatically captured when you run research sessions.

## Avoiding Merge Conflicts

### JSON Files

JSON files may conflict when multiple contributors modify the same problem. To minimize conflicts:

- Make focused changes to specific problems
- Coordinate via GitHub issues for high-activity problems
- Keep array additions small and atomic

### SQL Files

SQL dump files are designed to be merge-friendly:
- Each INSERT is on its own line
- Git can merge additions from different contributors
- The `github_username` column prevents ID collisions

If you do get conflicts:
1. Accept both versions of INSERT statements
2. Run `pnpm db:rebuild` to verify the merged SQL is valid
3. If IDs truly conflict, manually renumber one contributor's rows

## Coordination

### Claiming Problems

Before starting significant work on a problem:

1. Check if someone else is working on it:
   ```bash
   jq '.candidates[] | select(.id == "problem-id")' .lean/state/candidate-pool.json
   ```

2. Consider opening a GitHub issue to announce your work

3. Update the pool status to `in-progress` early in your branch

### Communication

- Use GitHub issues for coordination
- Reference issues in your PR descriptions
- Check recent PRs before starting work on a problem

## Code Standards

### Lean Proofs

- Follow Mathlib conventions
- Use `sorry` sparingly - document what's needed to remove it
- Include docstrings for theorems
- Add examples demonstrating usage

### Research Documentation

- Use clear, dated session entries in knowledge.md
- Update the `progressSummary` in JSON files
- Document blockers and next steps
- Reference sources (papers, Mathlib docs, etc.)

## Review Process

1. PRs are reviewed for:
   - Proof correctness (if Lean files changed)
   - Documentation quality
   - Merge conflict risk

2. There is no CI job that builds proofs or validates data files (as of 2026-12-01). Before opening a PR, build any changed Lean file with `./proofs/scripts/docker-build.sh` and run `pnpm build` if you changed gallery data

3. Maintainers may request changes or ask questions

4. Once approved, PRs are merged and deployed

## Quick Reference

```bash
# Initial setup
pnpm install

# Initial setup, once per host, only if building Lean proofs (~15GB, tens of minutes)
./proofs/scripts/prime-cache.sh

# Start work
git checkout -b research/topic

# After research
pnpm db:export
git add -A && git commit -m "Research: topic"
git push -u origin research/topic
gh pr create

# After pulling changes (only if you have the research DB inputs; see Data Architecture)
pnpm db:rebuild
```

## Questions?

- Open a GitHub issue for questions
- Check existing issues and PRs for context
- Review the `/lean-research` skill documentation in Claude Code
