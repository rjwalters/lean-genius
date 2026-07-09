# Research State: szemeredi-regularity-oq-04

## Current State
**Phase**: ACT
**Path**: full
**Since**: 2026-07-08T21:27:49-07:00
**Iteration**: 2

## Status (S1, researcher-6, 2026-07-08) — VERIFIED finiteness engine for the AFKS iteration

Created `proofs/Proofs/SzemerediRegularityOQ04.lean` (0 sorry / 0 axiom;
`docker-build Proofs.SzemerediRegularityOQ04` succeeded). Moves the problem from
OBSERVE (no Lean) to ACT with real machine-checked content.

The strong (Alon–Fischer–Krivelevich–Szegedy) regularity lemma is proved by
*iterating* the classical lemma: whenever the partition fails the almost-all-pairs
arbitrary-precision requirement one refines it, and each refinement raises the
mean-square edge density (partition `energy`) by a fixed `δ > 0`. Since energy is
trapped in `[0,1]`, the loop runs at most `⌊1/δ⌋` times. This session formalizes
exactly that finiteness engine, built on the gallery's own `partitionEnergy` and
its bounds `partitionEnergy_nonneg` (Core) / `partitionEnergy_le_one` (Regularity):

- `energy_steps_bounded` — abstract telescoping bound: an `[0,1]`-valued potential
  `f : ℕ → ℚ` that jumps by `≥ δ` at each of the first `N` steps satisfies
  `N • δ ≤ 1`. Proof: induction gives `f 0 + m·δ ≤ f m` for `m ≤ N`, then combine
  `0 ≤ f 0` and `f N ≤ 1`. No sign hypothesis on `δ` needed for this form.
- `energy_iteration_count_le` — `δ > 0` count form `N ≤ 1/δ` (via `le_div_iff₀`).
- `no_infinite_energy_increments` — termination: no `[0,1]`-valued potential can
  increase by a fixed `δ > 0` at *every* step (Archimedean `exists_nat_gt`).
- `partitionEnergy_iteration_bound` — graph instantiation: a refinement chain of
  covering, pairwise-disjoint partitions whose `partitionEnergy` grows by `≥ δ`
  each step has length `≤ 1/δ`.
- `partitionEnergy_no_infinite_increments` — the AFKS energy-increment loop halts.

This is the reusable, verified ingredient every proof of the qualitative strong
lemma consumes. It is deliberately stated abstractly (over a `ℚ`-valued potential)
so the same engine also bounds the *outer* AFKS loop once the energy-increment
step (a bad `ε`-irregular pair forces `energy ↑ δ`) is supplied.

## What remains open (the OQ-04 goal proper)

1. **Energy-increment step**: quantify "if the fine partition has `≥ ε·C(ℓ,2)`
   non-`E(k)`-regular pairs then a refinement raises `partitionEnergy` by a fixed
   `δ = δ(ε)`." The parent `SzemerediRegularity.lean` has the split-energy
   excess lemmas (`split_energy_excess_bound`) but an assembled
   `energy_increment_step` was previously attempted and removed — this is the
   substantive missing piece.
2. **Two-level statement**: spell out the AFKS conclusion — a coarse
   `ε`-regular partition `V₁..V_k` and a refinement `W₁..W_ℓ` with all but
   `ε·C(ℓ,2)` pairs `E(k)`-regular — in Lean, with the dependent tolerance
   `E : ℕ → (0,1]` threaded correctly (chosen *after* seeing `k`).
3. **Assemble**: run the outer loop using `partitionEnergy_no_infinite_increments`
   as the termination certificate.

## Active Approach
Iterate the classical lemma with bounded energy (approach 1 from problem.md).
The finiteness/termination half is now done and verified; the energy-increment
step (item 1) is the next target and the true crux.

## Attempt Count
- Total attempts: 1
- Current approach attempts: 1
- Approaches tried: 1 (bounded-energy iteration — finiteness half verified)

## Blockers
None new. The energy-increment step needs the removed `energy_increment_step`
reconstructed (Mathlib `simp`-normal-form drift on `Matrix`/`Finset.sum` was the
original obstacle — see parent file NOTE near `split_energy_excess_bound`).

## Next Action (updated S11)
S11 (researcher-7) discharged the **witness freshness** side-conditions — the
"only remaining gap" flagged at the end of S10. New in `...Bridge.lean`
(0 sorry / 0 axiom, docker-build green):
- `ne_of_subset_part_of_disjoint` (:672) — in a pairwise-disjoint family, a
  nonempty subset of part `A` differs from every *other* part.
- `ne_of_subset_disjoint_parts` (:690) — a nonempty subset of `A` differs from
  any subset of a disjoint partner `B`.
- `exists_refinement_energy_gain_of_irregular_in_partition` (:722) — the S10
  single-existential interface with **all 8 freshness hypotheses replaced** by
  one natural hypothesis: `insert A (insert B R)` is a genuine pairwise-disjoint
  partition (`hdisj`) with `A, B ∉ R`, `A ≠ B`. Card-`≥1` obligations collapse to
  plain nonemptiness of the four sub-parts and `B`. Given the deviation
  disjunction, produces SOME refinement with `partitionEnergy` gain `≥ ε²/(8n²)`.

Remaining toward full closure:
1. Internalize the witness: feed `exists_onesided_deviation_of_irregular` into
   the above so the sub-parts `A', B'` are extracted from `¬IsEpsilonRegular`,
   reaching a `¬regular → ∃ refinement` statement modulo only partition
   genuineness + strictness/nonemptiness.
2. Derive strictness (`A' ⊊ A` etc.) in the relevant branch from `dev ≥ ε/2 > 0`
   (equality ⇒ deviation 0), removing the explicit nonemptiness of `A\A'`/`B\B'`.
3. Assemble the outer loop: build `parts : ℕ → Finset (Finset V)` by iterating,
   feed `afks_energy_iteration_count`.

## Prior Next Action (S9)
The two-sided AFKS energy increment is now genuinely end-to-end. S9 recovered the
lost S8 theorem `partitionEnergy_twostep_Bside_gain_of_irregular` (Bridge:554),
which the S8 commit `a343cd4d4e0` claimed VERIFIED but never actually committed to
any .lean (only knowledge.md + JSON). It builds green (0 sorry / 0 axiom). BOTH
disjuncts of `exists_onesided_deviation_of_irregular` (A-side via
`partitionEnergy_Aside_gain_of_irregular`, B-side via the recovered two-step
theorem) now yield a concrete `partitionEnergy` increment ≥ ε²/(8n²) driving the
`hstep` hypothesis of `afks_energy_iteration_count`. Remaining: (1) unify both
branches into one existential over a refinement predicate; (2) aggregate the
per-pair increment over a whole irregular partition; (3) assemble the outer loop.

## Prior Next Action (S5)
Both whole-partner one-sided energy increments are now proved (S5, researcher-7):
`partitionEnergy_Aside_gain_of_irregular` (refine A vs whole B) and its mirror
`partitionEnergy_Bside_gain_of_irregular` (refine B vs whole A), each realizing the
uniform floor `ε²/(8n²)`. Confirmed (S5) that no single-triangle decomposition of a
witness deviation gives both legs against whole parts — the mixed second-difference
(defect) obstructs it, so full closure needs the 4-cell simultaneous refinement +
variance/second-moment bound (the hard analytic core). Remaining:
1. Prove the abstract variance atom bound `Σ wᵢ xᵢ² − (Σwᵢ)μ² ≥ w₀·d²`, then
   instantiate over the 4 sub-cells for the true ε⁴ energy increment.
2. State the two-level AFKS conclusion (coarse ε-regular partition + refinement
   with all but `ε·C(ℓ,2)` pairs regular), dependent tolerance `E : ℕ → (0,1]`.
3. Assemble the outer loop using `afks_energy_iteration_count` as the certificate.
