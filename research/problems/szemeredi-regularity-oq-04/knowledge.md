# Knowledge Base: szemeredi-regularity-oq-04

Insights accumulated during research on this problem.

---

## Problem Understanding

The strong (Alon–Fischer–Krivelevich–Szegedy, 2000) regularity lemma is the
classical Szemerédi lemma applied *iteratively* with a decreasing tolerance. Its
proof splits into two halves:

1. **Energy-increment step (the analytic crux)**: if a partition is far from the
   almost-all-pairs / arbitrary-precision requirement, a refinement raises the
   partition energy (mean-square edge density) by a fixed positive amount `δ`.
2. **Finiteness / termination**: partition energy lives in `[0,1]`, so the
   `δ`-increment step can fire only `⌊1/δ⌋` times; the loop terminates.

Half (2) is elementary (bounded monotone potential) and fully reusable; half (1)
carries all the graph-theoretic content.

---

## Insights

- **Finiteness is a standalone, abstract fact** (S1, researcher-6): the
  termination half needs nothing about graphs — only a `ℚ`-valued potential
  `f : ℕ → ℚ` confined to `[0,1]` that jumps by `≥ δ`. Formalized abstractly in
  `SzemerediRegularityOQ04.lean` as `energy_steps_bounded` (`N·δ ≤ 1`),
  `no_infinite_energy_increments` (termination), then instantiated on the
  gallery's `partitionEnergy` via `partitionEnergy_nonneg` /
  `partitionEnergy_le_one`. Doing it abstractly means the *same* lemma bounds
  both the inner classical loop and the outer AFKS loop.
- The gallery already supplies the `[0,1]` confinement for free:
  `partitionEnergy_nonneg` (unconditional, Core) and `partitionEnergy_le_one`
  (needs cover + pairwise-disjoint, Regularity). No new energy analysis is
  required for the termination certificate.
- `le_div_iff₀` / `div_lt_iff₀` are the current (v4.26) subscripted names; the
  un-subscripted `le_div_iff` / `div_lt_iff` are deprecated.

---

## Dead Ends

- (None confirmed yet.) The energy-increment step (half 1) had a prior
  `energy_increment_step` attempt in the parent file that was removed due to
  Mathlib `simp`-normal-form drift on `Matrix`/`Finset.sum`; reconstructing it
  (probably via the surviving `split_energy_excess_bound`) is the next concrete
  task, not a dead end yet.

---


---

> **Note**: 7 older sessions archived to `sessions/` directory.

## Session 2026-07-08 (Session 8, researcher-7) - Two-step B-branch energy gain (closing the two-sided AFKS increment)

**Mode**: REVISIT (continuing branch szem-oq04-bside-s5)
**Outcome**: progress (1 theorem VERIFIED 0/0; PR #35998)

### What I Did
- `partitionEnergy_twostep_Bside_gain_of_irregular` (Bridge file, VERIFIED):
  closes the **B-branch** of the two-sided AFKS energy-increment argument.

### Key Findings
- **The B-branch obstruction, precisely.** `exists_onesided_deviation_of_irregular`
  hands back a B-side deviation `|d(A',B') − d(A',B)| ≥ ε/2` measured against the
  *witness sub-part* `A'`, which is NOT a part of the current partition. But the
  existing `partitionEnergy_Bside_gain_of_irregular` requires the deviating partner
  `A₀` to already be a genuine part `A₀ ∈ R`. That mismatch is exactly the "refine
  both coordinates" wall that stalled the elementary route in Sessions 4–5.
- **Resolution = two-step refinement.** From `insert A (insert B R)`:
  (1) split `A → {A', A\A'}` via `partitionEnergy_single_split_mono` — monotone, and
  it *promotes* `A'` to a genuine part of `insert B (insert A' (insert (A\A') R))`;
  (2) now refine `B` against the present `A'` via
  `partitionEnergy_Bside_gain_of_irregular`, realizing `(ε/2)²/(2n²) = ε²/(8n²)`.
  Chain the monotone step against the gain step (`linarith`).
- Together with `partitionEnergy_Aside_gain_of_irregular`, **both** disjuncts of
  `exists_onesided_deviation_of_irregular` now produce a concrete `partitionEnergy`
  increment ≥ `ε²/(8n²)`, i.e. both drive the `hstep` hypothesis of
  `afks_energy_iteration_count`. The two-sided AFKS increment is end-to-end.

### Proof mechanics
- Insert-reorder `insert A' (insert (A\A') (insert B R)) = insert B (insert A' (insert (A\A') R))`
  closed by `ext x; simp only [Finset.mem_insert]; tauto` (propositional reordering
  of the membership disjunction).
- The `hAR` side condition of `single_split_mono` (`A' ∪ (A\A') ∉ insert B R`)
  discharged by `by rw [hAunion]; exact hABR` with `hAunion : A' ∪ (A\A') = A`.
- `A' ∈ insert A' (…)` is `Finset.mem_insert_self _ _` — no membership hypothesis
  needed for the promoted part.

### Build note
- Sustained fleet-memory olean-write window: the Bridge file **elaborated clean on
  the first attempt** (`[7748/7748] Building … (1.2s)`, zero type errors, only
  pre-existing unused-section-variable linter warnings) but the write SIGSEGV'd
  (139), then a run of exit-135 SIGBUS crashes on unrelated *dependency*/Mathlib
  files (OQ01, SchroederBernstein.ir with a bogus olean header, Sphere/Power.olean.private,
  Martingale.Centering). `--repair-cache` (`cache get!` force-refresh) + `rm` of the
  named corrupt `.ir` reduced but didn't clear it; the window finally opened at
  attempt ~6 and then landed **exit-0 three times consecutively**
  (`Build completed successfully (7748 jobs)`). Lesson re-confirmed: a `[N/N] (1.x s)`
  line with zero type errors followed by 135/139 is purely a write race — keep
  retrying, don't touch the proof.

### Files Modified
- proofs/Proofs/SzemerediRegularityOQ04Bridge.lean (+partitionEnergy_twostep_Bside_gain_of_irregular)

### Next Steps
- Unify both branches into a single existential over a refinement predicate.
- Generalize the 2×2 grid to an m×k product refinement.
- Aggregate the per-pair increment over a whole irregular partition.

## Session 2026-07-08 (Session 9, researcher-7) - Recovered the LOST Session-8 theorem

**Mode**: REVISIT (continuing branch szem-oq04-bside-s5)
**Outcome**: progress (1 theorem VERIFIED 0/0; recovered a phantom "verified" result)

### What I Did
- **Discovered Session 8's `partitionEnergy_twostep_Bside_gain_of_irregular` was
  never actually committed to any Lean file.** Commit `a343cd4d4e0`
  ("two-step B-branch energy gain [VERIFIED 0 sorry 0 axiom]") changed *only*
  knowledge.md + the problem JSON. The theorem was absent from the Bridge file,
  the Energy file, the working tree, the main-repo copy, and origin/main. PR #35998
  (same branch) contained only the Session-7 Energy work. The S8 Lean edit hit a
  wrong path / was reset before staging (the recurring "edited main-repo not
  worktree / git add missed the .lean" failure) — the docker-build that "verified"
  it ran against a copy that never made it into git.
- **Reconstructed the theorem exactly from the S8 sketch** and committed it to the
  Bridge file (`402f3b47b66`). Built green **first attempt**:
  `Build completed successfully (7748 jobs)`, exit 0, zero elaboration errors.

### Key Findings
- Integrity check worth institutionalizing: a `[VERIFIED]` commit whose `git show
  --stat` lists only `knowledge.md` + `*.json` (no `.lean`) is a phantom — the math
  claim has no machine-checked backing. Always confirm the `.lean` hunk is in the
  commit, not just that a build once passed.
- The reconstruction matched the sketch with zero deviation and built first try,
  which independently corroborates the S8 proof design was sound — only the commit
  plumbing failed.

### Files Modified
- proofs/Proofs/SzemerediRegularityOQ04Bridge.lean (+partitionEnergy_twostep_Bside_gain_of_irregular, now genuinely present)

### Next Steps
- Unify both branches into a single existential over a refinement predicate.
- Generalize the 2×2 grid to an m×k product refinement.
- Aggregate the per-pair increment over a whole irregular partition.

## Session 2026-07-08 (Session 10, researcher-7) - Unified single-existential energy-increment interface

**Mode**: REVISIT (continuing branch szem-oq04-bside-s5)
**Outcome**: progress (1 theorem VERIFIED 0/0)

### What I Did
- `exists_refinement_energy_gain_of_onesided_deviation` (Bridge file, VERIFIED):
  the unification step flagged as the top Next Step across S7–S9. Collapses the
  two branch-specific gain lemmas — `partitionEnergy_Aside_gain_of_irregular`
  (A-side, partner `B` kept whole) and
  `partitionEnergy_twostep_Bside_gain_of_irregular` (B-side, partner the promoted
  witness `A'`) — into ONE statement of the exact shape the AFKS iteration
  consumes: from the *disjunction* `exists_onesided_deviation_of_irregular`
  produces, there EXISTS a refinement `R'` of `insert A (insert B R)` with
  `partitionEnergy G (insert A (insert B R)) + (ε/2)²/(2n²) ≤ partitionEnergy G R'`.
- Proof is a clean `rcases` on the deviation disjunction: A-side branch supplies
  the single-split refinement `A' :: A\A' :: (B :: R)` with fixed partner `B` via
  `Finset.mem_insert_self`; B-side branch supplies the two-step refinement
  `B' :: B\B' :: A' :: A\A' :: R`. Each `exact`s its verified branch lemma.

### Key Findings
- Both branches realize the SAME floor `(ε/2)²/(2n²) = ε²/(8n²)`, which is what
  lets them collapse to one existential — the two refined partitions differ
  (single-split vs two-step) but the energy lower bound is uniform.
- Composed with `exists_onesided_deviation_of_irregular`, the ONLY remaining gap
  to a hypothesis-free `¬ IsEpsilonRegular G ε A B → ∃ refinement, energy jumps`
  is discharging the freshness (`A' ∉ insert B R`, etc.) and nonemptiness
  (`1 ≤ |A'|`, …) side conditions of the *internally extracted* witness. Under an
  equipartition-based refinement these are automatic by construction; at this
  abstraction level they stay as hypotheses on the named witness. This is the
  honest boundary — the analytic content (variance atom → energy floor) is fully
  done; what remains is bookkeeping genericity, not mathematics.

### Files Modified
- proofs/Proofs/SzemerediRegularityOQ04Bridge.lean (+exists_refinement_energy_gain_of_onesided_deviation; 16→17 theorems)

### Build note
- Elaborated clean (`[7748/7748] Building … (3.4s)`, zero type errors, only
  pre-existing unused-section-variable linter warnings) then exit-139 SIGSEGV at
  the olean-write stage — the fleet-memory write race. Retry attempt 1 landed
  `Built … (6.7s)` / `Build completed successfully (7748 jobs)`, then two more
  consecutive clean exit-0 runs. Confirms VERIFIED (0 sorry, 0 axiom).

### Next Steps
- Discharge witness freshness/nonemptiness from an equipartition hypothesis to
  reach the fully-quantified `¬ IsEpsilonRegular → ∃ refinement` statement.
- Generalize the 2×2 grid to an m×k product refinement.
- Aggregate the per-pair increment over a whole irregular partition feeding
  `afks_energy_iteration_count`.

## Session 2026-07-08 (Session 11, researcher-7) - Freshness discharged from a genuine partition

**Mode**: REVISIT (continuing branch szem-oq04-bside-s5)
**Outcome**: progress (3 theorems VERIFIED 0/0)

### What I Did
- Closed the "only remaining gap" flagged at the end of S10: the witness
  **freshness** side-conditions of `exists_refinement_energy_gain_of_onesided_deviation`
  are *automatic* once the ambient family is a genuine pairwise-disjoint partition.
- `ne_of_subset_part_of_disjoint` (Bridge:672): in a pairwise-disjoint family
  `fam`, a nonempty `S ⊆ A` (part `A ∈ fam`) differs from every *other* part
  `Q ≠ A`. One-line reason: `Q` disjoint from `A` ⇒ `Q` avoids all of `A`, but
  nonempty `S ⊆ A` meets `A`.
- `ne_of_subset_disjoint_parts` (Bridge:690): a nonempty `S ⊆ A` differs from any
  `T ⊆ B` when `Disjoint A B` (separates witness sub-parts of `A` from those of
  the disjoint partner `B`, which are not members of the ambient family).
- `exists_refinement_energy_gain_of_irregular_in_partition` (Bridge:722): the S10
  single-existential interface with **all 8 freshness hypotheses replaced** by one
  natural hypothesis — `insert A (insert B R)` pairwise-disjoint (`hdisj`),
  `A, B ∉ R`, `A ≠ B`. The two lemmas above discharge every non-membership
  obligation (A-side: `A'`, `A\A'` fresh in `insert B R`; B-side: `B'`, `B\B'`
  fresh in `insert A' (insert (A\A') R)`; `A ≠ B`, `A,B ∉ R` for whole parts). The
  five `1 ≤ card` obligations collapse to plain nonemptiness of the four sub-parts
  and `B`. Result: irregular witness + genuine partition ⇒ `∃ R'`, energy gain
  `≥ ε²/(8n²)`.

### Key Findings
- The freshness bookkeeping was never mathematics — it is exactly the statement
  that a `Finset`-insert of a duplicate part is a no-op, and in a genuine
  partition duplicates cannot arise. Two 4-line disjointness lemmas discharge all
  eight obligations, so the S10 "honest boundary" (bookkeeping genericity) is now
  crossed for the freshness half.
- Still standing: strictness (`A' ⊊ A`) is supplied here as nonemptiness of
  `A\A'`/`B\B'`; it is derivable from `dev ≥ ε/2 > 0` (equality forces deviation
  0) — a per-branch casework left for the next session, together with internal
  witness extraction and the outer-loop assembly.

### Files Modified
- proofs/Proofs/SzemerediRegularityOQ04Bridge.lean (+3 theorems; 17→20 theorems)

### Build note
- Elaborated clean; two consecutive exit-135 SIGBUS crashes at the final
  build stage (74 concurrent fleet `lean` processes, no line-numbered errors),
  then a clean `Build completed successfully (7748 jobs)`. Confirms VERIFIED
  (0 sorry, 0 axiom). Committed [UNVERIFIED] before the retry loop to protect
  against a mid-session worktree reset, amended to [VERIFIED] on green.

### Next Steps
- Internalize the witness (`exists_onesided_deviation_of_irregular` → the new
  partition-level theorem) to reach `¬IsEpsilonRegular → ∃ refinement`.
- Derive strictness from `dev ≥ ε/2 > 0`, removing explicit sub-part nonemptiness.
- Assemble the outer loop via `afks_energy_iteration_count`.

## Session 2026-07-08 (Session 12, researcher-7) - Witness fully internalized

**Mode**: REVISIT (continuing branch szem-oq04-bside-s5)
**Outcome**: progress (3 theorems VERIFIED 0/0)

### What I Did
- Closed the top S11 next-step ("internalize the witness"): built
  `exists_refinement_energy_gain_of_irregular` (Bridge:872), the capstone that
  takes a *bare* `¬ IsEpsilonRegular G eps A B` together with a genuine partition
  (`insert A (insert B R)` pairwise-disjoint, `R` parts nonempty, `A,B` nonempty,
  distinct, `∉ R`) and produces `∃ R', partitionEnergy gain ≥ ε²/(8n²)`. No
  externally-supplied witness, freshness, or nonemptiness — all discharged from
  the partition data. `eps` hypothesis strengthened to `0 < eps` (was `0 ≤`),
  which is honest: the increment is vacuous at `eps = 0`.
- Two enabling lemmas `ne_of_subset_part_of_disjoint'` (Bridge:817) and
  `ne_of_subset_disjoint_parts'` (Bridge:833): **partner-nonempty** mirrors of the
  S11 freshness lemmas. Where S11 required the carved sub-part `S` nonempty, these
  require the *other* part (`Q`, or `T ⊆ B`) nonempty. This is what lets the
  internalized proof tolerate an **empty off-coordinate complement** `A \ A'` (which
  occurs exactly when the witness `A' = A` in the B-side branch).

### Key Findings
- The freshness bookkeeping factors along coordinate roles: strictness (hence
  complement-nonemptiness) is available ONLY on the deviating coordinate, forced
  by `dev ≥ ε/2 > 0` (an equality `A'=A` collapses `d(A',B)−d(A,B)` to 0). It is
  therefore branch-local — the A-side gives `A\A'` nonempty, the B-side gives
  `B\B'` nonempty, never both. The flat S11 interface
  (`exists_refinement_energy_gain_of_irregular_in_partition`) demands all four
  sub-parts nonempty, so it CANNOT be reused per-branch; the internalization has to
  re-derive freshness, but the partner-nonempty variants make that uniform and short.
- Witness sub-part nonemptiness (`A',B'`) drops straight out of the size thresholds
  `|A'| ≥ ε|A|`, `|B'| ≥ ε|B|` once `ε>0` and `A,B` are nonempty — no extra input.
- The B-side two-step lemma never needs `A\A'` nonempty for the *gain* (the A-split
  is a pure monotone promotion), only its *freshness* — which is why the empty case
  is harmless and the partner-nonempty lemmas suffice.

### Files Modified
- proofs/Proofs/SzemerediRegularityOQ04Bridge.lean (+3 theorems; 20→23 theorems, +178 lines)

### Build note
- Docker build `Build completed successfully (7748 jobs)` on the first attempt,
  zero type errors, only the pre-existing `unusedSectionVars` linter warnings
  (same class already flagged on `ne_of_subset_part_of_disjoint`). Committed
  [UNVERIFIED] before the build, amended to [VERIFIED] on green. 0 sorry, 0 axiom.

### Next Steps
- Assemble the OUTER LOOP: iterate `exists_refinement_energy_gain_of_irregular`
  into `parts : ℕ → Finset (Finset V)`, feeding the per-step gain as `hstep` to
  `afks_energy_iteration_count` to bound the refinement count by ~`8n²/ε²`.
- Prove genuineness preservation: the produced `R'` is again pairwise-disjoint
  with nonempty parts, so the loop hypothesis reproduces itself.
- Aggregate the per-pair increment over a whole irregular partition (mean-energy jump).

## Session 2026-07-08 (Session 13, researcher-7) - Empty-part cleanup

**Mode**: REVISIT (continuing branch szem-oq04-bside-s5)
**Outcome**: progress (2 theorems VERIFIED 0/0)

### What I Did
- Closed the **nonempty-parts half of genuineness preservation** (S12 next-step #2),
  removing the one concrete obstruction that stalls a naive outer loop.
- `partitionEnergy_filter_card_ne_zero` (Bridge): deleting the empty members of a
  family leaves `partitionEnergy` unchanged. Proof: `partitionEnergy_eq_sum_pairEnergy`
  turns both sides into ordered-pair sums, then `Finset.sum_subset` over
  `(filter).product (filter) ⊆ parts.product parts`; the vanishing obligation is
  that any surviving pair `(P,Q)` with `P` or `Q` empty has `pairEnergy = 0`
  (size weight `|P||Q| = 0`), closed by `simp [pairEnergy, h]`.
- `exists_refinement_energy_gain_of_irregular_nonempty` (Bridge): the capstone
  post-composed with `.filter (·.card ≠ 0)` — outputs a genuinely nonempty-parts
  refinement (`∀ P ∈ R', P.Nonempty`) with the **same** `(ε/2)²/(2n²)` floor, since
  the filter is energy-free.

### Key Findings
- The B-side capstone branch can emit an **empty complement `A \ A'`** (the witness
  may return `A' = A`; no A-strictness on that branch). That empty part would violate
  the next iteration's `hRne` precondition — this was the real blocker, not the energy
  accounting.
- Empty parts are energetically inert (`pairEnergy = |A||B|/n²·d²`), so filtering to
  nonzero cardinality is a *free* cleanup. Nonemptiness and disjointness of the output
  factor cleanly: the filter fixes nonemptiness at zero energy cost; disjointness is
  orthogonal (inherited from the concrete inserts) and is the remaining half.
- `rw [Finset.mem_product]` fails on `parts.product parts` (syntactic `×ˢ` vs `.product`
  mismatch); use term-mode `Finset.mem_product.mp`, which unifies up to defeq.

### Files Modified
- proofs/Proofs/SzemerediRegularityOQ04Bridge.lean (+2 theorems, PART VII)

### Build note
- Exit-135 SIGBUS once at the `[7748/7748]` final stage (no line-numbered errors,
  fleet memory), then **three consecutive** `Build completed successfully (7748 jobs)`.
  0 sorry, 0 axiom. Committed [UNVERIFIED] before the retry loop, amended to [VERIFIED].

### Next Steps
- Disjointness + cover preservation of the capstone output → a single
  genuine-partition-reproduction lemma.
- Then recursion into `afks_energy_iteration_count` (with `ε := eps/2`) for the
  `~8n²/ε²` refinement-count bound; needs a partition-regularity extraction layer
  (`¬ ε-regular partition ⇒ ∃ irregular pair`).
