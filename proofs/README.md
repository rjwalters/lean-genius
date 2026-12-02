# LeanGenius Proofs

Lean 4 mathematical proofs with Mathlib, integrated into the LeanGenius monorepo.

## Proof Status

| Status | Description |
|--------|-------------|
| ✅ Verified | Compiles without sorry/axioms |
| ⚠️ WIP | Contains sorry or custom axioms |

> The lists below cover only the original core proofs. The project now holds
> 6,000+ Lean files (including 2,000+ Erdős problem formalizations); per-proof
> status is tracked in the gallery metadata under `src/data/proofs/`.

### Verified Proofs
- `Sqrt2.lean` - Basic √2 properties
- `Sqrt2Irrational.lean` - √2 is irrational
- `OnePlusOne.lean` - 1 + 1 = 2
- `FundamentalTheoremCalculus.lean` - FTC
- `InfinitudePrimes.lean` - Infinitely many primes
- `CantorDiagonalization.lean` - Cantor's diagonal argument
- `AbelRuffini.lean` - Quintic unsolvability
- `GodelIncompleteness.lean` - Gödel's incompleteness
- `EulerIdentity.lean` - Euler's identity
- `FundamentalTheoremAlgebra.lean` - FTA
- `HaltingProblem.lean` - Halting problem
- `PythagoreanTheorem.lean` - Pythagorean theorem

### Work in Progress (contain sorry/axioms)
- `NavierStokes.lean` - Navier-Stokes regularity (θₖ approach; sorries)
- `BrouwerFixedPoint.lean` - Brouwer fixed point (axioms)
- `FourColorTheorem.lean` - Four color theorem (axioms)
- `RamanujanSumFallacy.lean` - 1+2+3+... = -1/12 fallacy (axioms)

## Version Compatibility

| Component | Version |
|-----------|---------|
| Lean | 4.36.0 (authoritative: `proofs/lean-toolchain`) |
| Mathlib | `v4.36.0` (authoritative: `proofs/lakefile.toml`) |

Gallery entries record the Mathlib release used for that entry in `meta.mathlib_version`. The 4.36.0 migration checked the Learn-page proofs, the core proofs above, and the modules and gallery companions covered by the port. For an entry still recording 4.31.0, the [last project revision on that toolchain](https://github.com/rjwalters/lean-genius/tree/1ea032c306b7/proofs) includes the matching source and dependency lock.

## Setup

### Prerequisites

1. **Install elan** (Lean version manager):
   ```bash
   brew install elan
   ```

### Build

```bash
./proofs/scripts/prime-cache.sh
./proofs/scripts/docker-build.sh Proofs.Sqrt2Irrational
```

Run these commands from the repository root. The first downloads the pinned toolchain and Mathlib cache. The second builds the selected proof inside Docker.

## Adding New Proofs

1. Create a new `.lean` file in `Proofs/`:
   ```lean
   -- Proofs/MyTheorem.lean
   import Mathlib.Tactic

   theorem my_theorem : P := by
     sorry
   ```

2. No import registration is needed — `lakefile.toml` uses
   `globs = ["Proofs", "Proofs.*"]`, so every file under `Proofs/` is picked up
   automatically. Do **not** add `import Proofs.MyTheorem` to `Proofs.lean`
   (see the note at the top of that file — per-file imports there caused
   constant merge conflicts).

3. Build:
   ```bash
   ./proofs/scripts/docker-build.sh Proofs.MyTheorem
   ```

   > **Never run `lake build` directly.** It can consume 100GB+ of memory in
   > seconds and crash the host. Always use the Docker wrapper. See the DANGER
   > section in the repository root `CLAUDE.md`.

## Extracting Goal States (LeanInk)

Use LeanInk to extract goal states for the web viewer:

```bash
./scripts/extract-proof-info.sh Proofs/Sqrt2Irrational.lean
./scripts/extract-proof-info.sh --all  # All proofs
```

Output is saved as `<filename>.leanInk` JSON files.

## Project Structure

```
proofs/
├── lakefile.toml        # Lake configuration
├── lake-manifest.json   # Lake dependency lockfile
├── lean-toolchain       # Lean 4.36.0
├── Dockerfile           # Memory-limited build image used by scripts/docker-build.sh
├── Proofs.lean          # Root module (intentionally no imports; modules found by lakefile globs)
├── Proofs/              # Individual proofs
│   ├── Sqrt2Irrational.lean  # ✅ Verified
│   ├── NavierStokes.lean     # ⚠️ WIP (axioms)
│   └── ...
├── bin/                 # Safety wrapper blocking direct `lake build`
├── batch2/              # v4.26→v4.31 migration ledger + #43756 safe-subset build receipts — see its README
├── MATHLIB_STYLE.md     # Style/naming notes for files headed to Mathlib
├── BADGE_TAXONOMY.md    # Proof badge definitions
└── scripts/
    ├── setup.sh
    ├── docker-build.sh          # REQUIRED build path (memory-limited)
    ├── build-safe-subset.sh
    ├── activate-safety.sh
    ├── DOCKER-BUILD-RUNBOOK.md
    ├── extract-proof-info.sh
    └── ...                      # cache priming/repair, safe-build, verify_*.py numeric checks
```

## Troubleshooting

### macOS Sequoia (15+) Issues

If you see `__DATA_CONST segment missing SG_READ_ONLY flag`:
```bash
MACOSX_DEPLOYMENT_TARGET=15.0 ./proofs/scripts/docker-build.sh
```
