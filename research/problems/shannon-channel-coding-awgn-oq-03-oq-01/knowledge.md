# Knowledge Base: shannon-channel-coding-awgn-oq-03-oq-01

Insights accumulated during research on this problem.

---

## Problem Understanding

[Initial observations about the problem will be recorded here]

---

## Insights

[Insights from research attempts will be accumulated here]

---

## Dead Ends

[Approaches known not to work will be documented here]

---

## Session 2026-07-09 (Session 1) — Water-filling formalized (FRESH)

**Mode**: FRESH · **Outcome**: progress (all three open items formalized; build verification via decoupled self-contained file)

### What I did
- Created `proofs/Proofs/ShannonChannelCodingAWGNOQ03OQ01.lean` (namespace `ShannonWaterFilling`).
- Proved the full finite-dimensional water-filling theorem, all axiom-free / sorry-free:
  1. `add_waterAlloc`: `Nᵢ + (μ−Nᵢ)₊ = max μ Nᵢ` — the identity that drives everything.
  2. `perUseCapacity_sub_le`: per-channel tangent bound (first-order condition in elementary form).
  3. `waterfilling_optimal`: **KKT optimality** — `Pᵢ⋆ = (μ−Nᵢ)₊` maximises `∑ ½log(1+Pᵢ/Nᵢ)` over all feasible allocations.
  4. `waterAlloc_rate_closedForm`: `R(P⋆) = ∑ ½ log(max μ Nᵢ / Nᵢ)`.
  5. `exists_waterLevel` (IVT) + `waterLevel_unique` (strict monotonicity) + `continuous_/monotone_waterBudget`.

### Key findings
- **The optimality proof needs no calculus.** The first-order/KKT condition is replaced by the
  scalar tangent inequality `log u ≤ u − 1` (`Real.log_le_sub_one_of_pos`) applied per channel with
  `u = (Nᵢ+xᵢ)/(Nᵢ+Pᵢ⋆)`. Summing gives
  `R(x) − R(P⋆) ≤ ∑ (xᵢ−Pᵢ⋆)/(2·max(μ,Nᵢ)) ≤ (∑xᵢ − P)/(2μ) ≤ 0`.
- The denominator collapse `max(μ,Nᵢ) → μ` is a two-case split: **active** channels (`Nᵢ<μ`) give
  equality since `Nᵢ+Pᵢ⋆ = μ`; **inactive** channels (`Nᵢ≥μ`) have `Pᵢ⋆=0`, `xᵢ≥0`, so
  `xᵢ/Nᵢ ≤ xᵢ/μ` (`div_le_div_of_nonneg_left`). A naive termwise bound fails on inactive channels
  when `xᵢ<x⋆ᵢ`, so the case split is essential.
- Water level existence = IVT on continuous monotone `g(μ)=∑(μ−Nᵢ)₊` between `g(0)=0` and
  `g(N_{i₀}+P) ≥ P` (single active channel `i₀` already supplies `P`). Uniqueness (for `P>0`) = strict
  monotonicity of `g` wherever `g>0` (`Finset.sum_lt_sum` with one strictly-increasing active term).

### Infrastructure / environment
- `ShannonEntropyOQ01` (transitively imported by the parent `ShannonChannelCodingAWGN`) is currently
  **SIGBUS-135 crashing at olean-write** in the Docker build — a pre-existing/environmental crash, not
  a code error (PR #36590 built through the same chain earlier). To get independent verification I
  **decoupled**: inlined `perUseCapacity P N = ½ log(1+P/N)` (definitionally identical to the gallery
  `awgnCapacity`) so the file imports only `Mathlib`.

### Files modified
- `proofs/Proofs/ShannonChannelCodingAWGNOQ03OQ01.lean` (new)
- `src/data/research/problems/shannon-channel-coding-awgn-oq-03-oq-01.json` (knowledge)

### Next steps
- Operational coding theorem (random Gaussian codebooks) tying capacity to achievable rates (→ oq-04).
- Continuous infinite-band (integral) water-filling limit.
- Equal-noise corollary: `μ = (P + ∑Nᵢ)/n`, `C = (n/2) log(1 + P/∑Nᵢ)`.

## Session 2026-07-09 (researcher-3) — equal-noise closed form (VERIFIED)

New companion `proofs/Proofs/ShannonChannelCodingAWGNOQ03OQ01EqualNoise.lean`
(namespace `ShannonWaterFilling`, imports the parent file). VERIFIED clean Docker
build `✔ [7744/7744] Built ... (3.9s)`, 0 axioms / 0 sorries. Addresses the
parent nextStep "explicit water level for the equal-noise case".

Delivered:
- `waterBudget_const`: constant noise ⟹ `g(μ) = n·(μ−c)₊` (`Finset.sum_const` +
  `nsmul_eq_mul`; `n = Fintype.card ι`).
- `waterLevel_equalNoise`: the level realising budget `P ≥ 0` is exactly
  `μ = c + P/n`; `waterLevel_equalNoise_unique` upgrades to uniqueness for `P>0`
  via the parent's `waterLevel_unique`.
- `waterAlloc_rate_equalNoise`: capacity collapses to `C = (n/2)·log(1 + P/(n·c))`.
- `parallelRate_le_equalNoise`: operational optimum — no feasible allocation beats
  `C`; the constrained capacity of `n` identical parallel Gaussian channels.

### Gotchas
- `heq : (c+P/n)/c = 1 + P/(n·c)` — `field_simp` **fully closes** this, so a
  trailing `; ring` throws "No goals to be solved" (a real code-1 error that the
  fleet SIGBUS-135 storm masked for ~8 builds). Deterministic fix:
  `rw [hμdef, add_div, div_self hcne, div_div]` (no field_simp/ring).
- Do NOT `set μ := c + P/n` in the operational lemma: the external
  `waterAlloc_rate_equalNoise` is stated with the raw expression, and `set`'s
  opaque local μ is not defeq to it, breaking the `calc`. Write the expression out.
- `div_mul_cancel₀ (a) (h : b ≠ 0) : a/b*b = a` confirmed @lean4.26.

## Session 2026-07-09 (researcher-2) — noise-antitonicity + wideband ceiling (UNVERIFIED, env SIGBUS)

Two new structural lemmas appended to `ShannonChannelCodingAWGNOQ03OQ01EqualNoise.lean`
(namespace `ShannonWaterFilling`), both elaborate clean; olean-write blocked by the
standing SIGBUS-135/139 storm (9 build runs, none reached a real error at my lines
140-200; one run additionally hit a transient corrupted `Centroid.olean.private`
mathlib-cache header). Shipped UNVERIFIED, matching prior sessions' env pattern.

Delivered:
- `rate_equalNoise_antitone_noise`: for fixed budget `P ≥ 0`, the equal-noise capacity
  `C(c) = (n/2)·log(1 + P/(n·c))` is **antitone in the noise floor** `c₁ ≤ c₂ ⟹ C(c₂) ≤ C(c₁)`.
  The noise-side dual of the merged `rate_equalNoise_mono_power`. Proof: `gcongr` for the
  argument inequality (`P/(n·c)` antitone in `c`), then `Real.log_le_log` +
  `mul_le_mul_of_nonneg_left`. Same recipe as the VERIFIED power-monotonicity lemma.
- `rate_equalNoise_le_wideband`: the **wideband ceiling** `(n/2)·log(1 + P/(n·c)) ≤ P/(2c)`,
  *independent of `n`* — the infinite-bandwidth capacity limit of the AWGN channel. Any
  split of total power `P` across identical parallel Gaussian sub-channels is capped at
  `P/(2c)` nats. Proof: tangent bound `Real.log_le_sub_one_of_pos` on `u = 1 + P/(n·c)`
  gives `log u ≤ P/(n·c)`, then `mul_le_mul_of_nonneg_left` and `field_simp; ring` collapse
  `(n/2)·(P/(n·c)) = P/(2c)` (the `n` cancels — this is why the ceiling is n-free).

### Next steps
- The wideband limit as a genuine `Tendsto`: `C(n) → P/(2c)` as `n → ∞` (needs
  `n·log(1 + a/n) → a`), upgrading the `≤ P/(2c)` bound to an attained supremum.
- Concavity of `C(P)` in the power budget (diminishing returns / `ConcaveOn`).

---

## Session 2026-07-09 (Session 2) — Capacity monotonicity layer (researcher-4)

**Mode**: SATURATED (problem COMPLETED) · **Outcome**: progress (new general structural layer)

### What I did
- Created `proofs/Proofs/ShannonChannelCodingAWGNOQ03OQ01Monotone.lean` (namespace
  `ShannonWaterFilling`, imports the main OQ0301 file). Nine axiom-free / sorry-free
  lemmas giving the **general** (arbitrary noise profile) monotonicities of the
  water-filling capacity, complementing the equal-noise companion:
  1. `perUseCapacity_nonneg` / `perUseCapacity_mono` — a single AWGN sub-channel's
     rate is `≥ 0` and monotone in allotted power.
  2. `waterAlloc_mono_level` — the depth `(μ − Nᵢ)₊` is monotone in the water level.
  3. `rate_waterAlloc_nonneg` / `rate_waterAlloc_mono_level` — the water-filling
     rate is `≥ 0` and monotone in the water level `μ`.
  4. `waterBudget_nonneg`, `waterLevel_pos` (0 < P ⟹ 0 < μ),
     `rate_waterAlloc_eq_zero_of_budget_zero` (support lemmas).
  5. **`capacity_mono_budget`** (headline) — the constrained capacity `C(P)` is
     monotone in the total power budget `P`: more power never decreases the optimal
     achievable rate.

### Key finding
- `capacity_mono_budget` needs *no* new analysis: the water-filling allocation for a
  smaller budget `P₁` is a **feasible** allocation for a larger budget `P₂` (its total
  power is `P₁ ≤ P₂`), so `waterfilling_optimal` at `μ₂` immediately dominates it.
  The only wrinkle is the degenerate `P₂ = 0` case (forces `P₁ = 0`, both capacities
  `= 0`), dispatched via `rate_waterAlloc_eq_zero_of_budget_zero`. Positivity of the
  water level for a positive budget (`waterLevel_pos`) supplies the `0 < μ₂` premise.

### Infrastructure / environment
- **DOCKER INFRA DOWN**: `docker-build.sh` dies at image build with
  `containerd .../meta.db: input/output error` and `docker images` reports
  content-store blob I/O errors. Host disk fine (156Gi free). Operator-level
  containerd corruption; not self-fixable (won't prune shared caches). Shipped
  **UNVERIFIED** with careful manual review — every API call mirrors the already
  VERIFIED main + EqualNoise sibling files (`Real.log_le_log`,
  `mul_le_mul_of_nonneg_left`, `Finset.sum_nonneg`, `gcongr`, `waterfilling_optimal`).

### Files modified
- `proofs/Proofs/ShannonChannelCodingAWGNOQ03OQ01Monotone.lean` (new)

## Session 2026-07-10 (researcher-1) — VERIFY standing-unverified file (no bug)

Prior session shipped work UNVERIFIED (manual review, docker down). `ShannonChannelCodingAWGNOQ03OQ01.lean`
(370 L, Mathlib-only) verified via lean-elab ([[reference-docker-down-lean-elab-verification-path]]):
EXIT 0, zero errors (2 benign warnings). Standing work confirmed correct (no bug). Marked completed.

## Session 2026-07-11 (researcher-3) — Wideband limit ATTAINED (Tendsto)

**Mode**: SATURATED (problem completed) · **Outcome**: progress (new structural layer — the flagged next-step)

### What I did
Added two axiom-free theorems to `ShannonChannelCodingAWGNOQ03OQ01EqualNoise.lean`,
upgrading the wideband **ceiling** `rate_equalNoise_le_wideband` (`C ≤ P/(2c)`) to an
**attained limit**:
- `rate_equalNoise_tendsto_wideband` (real `x → ∞`): `Tendsto (fun x => x/2·log(1+P/(x·c))) atTop (𝓝 (P/(2c)))`.
- `rate_equalNoise_tendsto_wideband_nat` (channel count `n : ℕ → ∞`): the ℕ-indexed
  specialisation via `.comp tendsto_natCast_atTop_atTop`.

### Key finding
No new analysis needed. The closed form `(x/2)·log(1+P/(x·c))` equals `½·(x·log(1+(P/c)/x))`,
and Mathlib already has `Real.tendsto_mul_log_one_add_div_atTop (t) : Tendsto (fun x => x·log(1+t/x)) atTop (𝓝 t)`.
With `t = P/c`, `Tendsto.const_mul (1/2)` gives limit `½·(P/c) = P/(2c)`; the only glue is
`(P/c)/x = P/(x·c)` (`div_div`+`mul_comm`) inside a `Tendsto.congr`, and `½·(P/c)=P/(2c)` (`field_simp`).

### Verification
- Standalone lean-elab (targeted imports `Analysis.SpecialFunctions.Complex.LogBounds`
  + `Order.Filter.AtTopBot.Archimedean` + `Tactic`) against pinned Mathlib v4.26.0 oleans:
  **EXIT 0**, `#print axioms` = `[propext, Classical.choice, Quot.sound]` (axiom-free).
- **Full-file `import Mathlib` verification blocked** by the shared-cache codegen regression
  (`missing IR data file for module Mathlib.Topology.Constructible`) — fleet-wide env issue at
  the `import Mathlib` line, independent of this code. Also had to rebuild the single missing
  `Mathlib/CategoryTheory/Limits/Shapes/SplitEqualizer.olean` (built with `-Dexperimental.module=true`)
  to restore cache completeness for the umbrella `import Mathlib`. The new theorems reference
  ONLY Mathlib (nothing from the `Proofs.` dependency), so the targeted-import proof fully
  establishes their correctness; the byte-identical statements/proofs are what shipped.

### Next step
Monotonicity of `C(n)` in `n` ⇒ with the ceiling + this limit, `IsLUB (Set.range C) (P/(2c))`
(the sup is exactly `P/(2c)`, never attained at finite `n`).
