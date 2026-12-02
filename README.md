# LeanGenius

> *"The Truth Mines were a honeycomb of abstract constructs..."*
> — Greg Egan, *Diaspora*

An interactive gallery of formal mathematics — annotated Lean 4 proofs with line-by-line explanations, built as a place to learn mathematics and Lean.

**Live site**: [leangenius.org](https://leangenius.org)

**New here?** Start at [leangenius.org/learn](https://leangenius.org/learn).

## Goals

- Be a learning and teaching resource: annotated Lean 4 proofs a newcomer can read and learn from
- Keep the gallery honest: every entry states what is machine-checked and what is assumed
- Keep the existing gallery available in full

**Direction (November 2026).** The project's automated research program — agents working on open problems, including the Erdős problems — is paused. Frontier labs and professional mathematicians now produce machine-checked proofs at a scale a small project cannot match, so the effort here goes into explanation instead. The research record stays on the site as an archive; its statuses are a snapshot, not a live tracker. The proofs and annotations in this repository were produced with AI assistance and checked by Lean.

See [ROADMAP.md](ROADMAP.md) for what is in scope, what is paused and what is undecided.

## Status

Counts as of 2026-12-01, rounded down; [ROADMAP.md](ROADMAP.md) lists the commands that produce them.

| Metric | Count |
|--------|-------|
| Lean proof files | 6,000+ |
| Gallery proofs | 4,800+ |
| Erdos problem entries (snapshot) | 1,500+ |
| Research problems (archived) | 2,600+ |

### Infrastructure

- **Multi-agent orchestration**: Enricher, auditor, mechanic and deployer agents; the researcher, seeker and Aristotle (proof search) agents are paused
- **Smart account management**: Load balancing across multiple OAuth accounts with usage-aware scheduling
- **Docker builds**: Memory-safe Lean compilation (direct `lake build` can consume 100GB+)
- **Deploy pipeline**: `make deploy` merges PRs, syncs data, builds and deploys to Cloudflare Pages; it is run by hand or by the deployer agent, not by CI

## Related Projects

| Project | Focus |
|---------|-------|
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Lean 4 mathematical library |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti) | AI-written Lean library downstream of Mathlib, with human-written roadmaps |
| [teorth/erdosproblems](https://github.com/teorth/erdosproblems) | Current status data for the Erdős problems |
| [erdosproblemaday.com](https://erdosproblemaday.com) | AI-friendly Erdős problem tracker and review site |

## Tech Stack

**Frontend**
- React 19 + TypeScript
- Vite
- Tailwind CSS 4
- Radix UI primitives
- KaTeX for math rendering
- React Router

**Backend**
- Cloudflare Pages Functions
- Cloudflare D1 (SQLite)
- Drizzle ORM

**Proofs**
- Lean 4.31.0
- Mathlib

## Getting Started

### Prerequisites

- Node.js 20.19+ (Vite 7 and React Router 7 require it)
- pnpm
- Docker (for building proofs)
- Wrangler CLI (for backend development)

### Installation

```bash
pnpm install
```

### Development

Start the frontend dev server:

```bash
pnpm dev
```

### Build

```bash
pnpm build
```

`pnpm build` is more than a bundler run: it raises the Node heap limit to 8 GB and chains the gallery checks, `annotations:build`, `research:build`, `research:enrich`, `tsc -b`, `vite build` and a bundle-size check (see `scripts.build` in `package.json`). It regenerates data files under `src/data/` and `public/`.

### Linting

```bash
pnpm lint
```

### Scripts

The `pnpm` scripts a contributor is likely to run, as defined in `package.json` on 2026-12-01. Scripts that exist mainly as steps of `pnpm build`, one-off migrations and scripts used by the paused research agents (`research:validate-seeker-stubs`, `db:*`, `aristotle*`) are omitted; `package.json` has the full list. `make help` lists the Makefile targets (cleanup, agent control, deploy).

| Group | Script | What it does |
|-------|--------|--------------|
| Build | `pnpm dev` | Start the Vite dev server |
| Build | `pnpm build` | Full production build (checks, data generation, type-check, bundle) |
| Build | `pnpm preview` | Serve the built `dist/` locally |
| Build | `pnpm lint` | Run ESLint |
| Build | `pnpm deploy` | `pnpm build`, then deploy `dist/` to Cloudflare Pages with Wrangler (maintainers) |
| Test | `pnpm test:oq-slug` | Open-question slug tests |
| Test | `pnpm test:oq-group` | Open-question grouping tests |
| Test | `pnpm test:research-state` | Tests for the parser of research `state.md` headings |
| Test | `pnpm test:learn-data` | Check Learn page content against the proofs and metadata it quotes |
| Annotations | `pnpm annotations:build` | Resolve annotations to line numbers and write the files the site reads |
| Annotations | `pnpm annotations:validate` | Same, but fail on any annotation error |
| Annotations | `pnpm annotations:normalize-check` | Report non-canonical enum values in annotations (`annotations:normalize` rewrites them) |
| Annotations | `pnpm annotations:realign` | Report legacy line-based annotations that no longer line up with the Lean source (`annotations:realign-apply` writes the fixes) |
| Gallery data | `pnpm gallery:check-size` | Warn about oversized `meta.json` files (`gallery:check-size:strict` fails on violations; `gallery:size-report` prints a report) |
| Gallery data | `pnpm gallery:check-search-index` | Check that the built search index carries full descriptions (run after the annotation and research builds) |
| Gallery data | `pnpm gallery:check-verified-companions` | Check that entries marked `verified` list no companion Lean file containing `sorry` |
| Gallery data | `pnpm gallery:check-bundle-budget` | Fail if a JS chunk in `dist/assets/` exceeds the size budget (run after a build) |
| Research data | `pnpm research:build` | Rebuild the research archive data the site reads (runs `research:sync` first) |

There is no `pnpm test` script; `make test` runs the first three test scripts.

## Project Structure

```
src/
├── assets/           # Static assets bundled by Vite
├── components/       # React components
│   ├── auth/         # Authentication (login, signup, profile)
│   ├── comments/     # Threaded discussion system
│   ├── proof/        # Proof viewer, gallery cards, annotations
│   ├── research/     # Research problem cards and phase indicators
│   ├── ui/           # Shared UI primitives
│   └── visualizations/ # Proof-specific visualizations (e.g. knight's tour)
├── contexts/         # React contexts (auth)
├── data/proofs/      # Proof content (annotations, metadata) — one dir per proof
├── data/research/    # Research problem JSON (synced from research/problems/*/meta.json)
├── hooks/            # Shared React hooks
├── lib/              # Utilities (Lean tokenizer, gallery search, OQ slugs)
├── pages/            # Route pages
├── types/            # TypeScript types
└── utils/            # Misc helpers

proofs/
├── Proofs/           # Individual Lean proof files
├── Proofs.lean       # Root module (no imports; modules discovered by lakefile globs)
├── lakefile.toml     # Lean 4 project config (Mathlib dependency)
├── lake-manifest.json # Lake dependency lockfile
├── lean-toolchain    # Lean version pin
├── Dockerfile        # Memory-limited build image used by scripts/docker-build.sh
├── bin/              # `lake` safety wrapper that blocks direct `lake build`
├── batch2/           # v4.26→v4.31 migration ledger (verify-results.tsv) and diagnostics
├── scripts/          # Build and extraction scripts (docker-build.sh, setup.sh, ...)
├── MATHLIB_STYLE.md  # Style/naming notes for files headed to Mathlib
└── BADGE_TAXONOMY.md # Proof badge definitions

functions/            # Cloudflare Pages Functions (API endpoints)
shared/               # Shared code between frontend and backend
drizzle/              # Database migrations
scripts/              # Build, agent, and deployment scripts
research/             # Research problem tracking and state (archive; program paused)
infra/                # Infrastructure-as-code (unapplied Terraform skeleton)
mcp-servers/          # MCP server implementations
external/             # Git submodules (erdosproblems, formal-conjectures)
public/               # Build-generated static assets (gitignored)
aristotle-results/    # Retrieved Aristotle proof-search output (gitignored)
```

Top-level documents and helpers:

| File | Purpose |
|------|---------|
| `CLAUDE.md` / `AGENTS.md` | Agent instructions (Claude Code reads `CLAUDE.md`; Codex and other AGENTS.md-aware runtimes read `AGENTS.md`) |
| `CONTRIBUTING.md` | Contribution workflow and data architecture |
| `ROADMAP.md` | Scope of current work, what is paused, what is undecided |
| `PROOFS_ROADMAP.md` | Historical (December 2025) list of proofs to add; not maintained |
| `START_WORK.md` / `STOP_WORK.md` | Recipes for launching and gracefully stopping the agent team (the research agents are paused; see `CLAUDE.md`) |
| `Makefile` | `make help` lists build, cleanup, and agent-control targets |
| `loom.sh` | Wrapper to start the Loom daemon from the repo root |

## Working with Proofs

Lean proofs are in the `proofs/` directory, a Lean 4 project with Mathlib.

### Building Proofs

**Always use the Docker wrapper** — direct `lake build` can consume 100GB+ memory and crash the host.

```bash
# Build a specific proof
./proofs/scripts/docker-build.sh Proofs.YourProof

# Build with custom memory limit (default: 32GB)
LEAN_MEMORY_LIMIT=8192 ./proofs/scripts/docker-build.sh Proofs.YourProof
```

### Adding a New Proof

1. Create the Lean proof in `proofs/Proofs/YourProof.lean`
2. Build: `./proofs/scripts/docker-build.sh Proofs.YourProof`
3. Create gallery data in `src/data/proofs/your-proof/`:
   - `meta.json` — Proof metadata, sections, overview
   - `annotations.json` — Line-by-line annotations
4. Verify: `pnpm build`
