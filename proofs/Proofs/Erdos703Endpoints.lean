/-
# Erdős #703 — the bottom endpoint of the L-avoiding hierarchy

`Erdos703Problem` pins the **top** endpoint of the antitone hierarchy `L ↦ T_L n L` with
the sharp iff `T_L_eq_pow_iff` (`T_L n L = 2ⁿ ↔ ∀ r ∈ L, n < r`), but the **bottom**
endpoint is stated only one-directionally: `T_L_eq_zero_of_range_subset` shows
`range (n+1) ⊆ L ⟹ T_L n L = 0` with no converse.

This companion supplies the missing converse and packages the sharp bottom-endpoint iff

  `T_L n L = 0 ↔ range (n+1) ⊆ L`                       (`T_L_eq_zero_iff`),

completing the "pins both extremes" picture, and reads off the singleton specialization

  `T n r = 0 ↔ n = 0 ∧ r = 0`                           (`T_eq_zero_iff`).

All results are `0`-axiom (`#print axioms` = `[propext, Classical.choice, Quot.sound]`); the
deep `frankl_rodl_1987` axiom is untouched.
-/

import Proofs.Erdos703Problem

open Finset
open scoped Classical

namespace Erdos703

/-- **General nonempty admissible witness.** If some *attainable* size `k ≤ n` is not
forbidden (`k ∉ L`), the singleton family `{[k]}` — with `[k] = range k ⊆ [n]` of size `k`,
whose only (self-)intersection has size `k ∉ L` — is `L`-avoiding, so `T_L n L ≥ 1`.  This
strictly generalizes `one_le_T_L_of_zero_notMem` (the `k = 0`, `A = ∅` case) and is the
lower-bound engine for the bottom-endpoint characterization below. -/
theorem one_le_T_L_of_notMem_range {n : ℕ} {L : Finset ℕ} {k : ℕ}
    (hk : k ≤ n) (hkL : k ∉ L) : 1 ≤ T_L n L := by
  unfold T_L
  have hAsub : Finset.range k ⊆ Finset.range n := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  have hmem : ({Finset.range k} : Finset (Finset ℕ)) ∈
      ((Finset.range n).powerset.powerset).filter (avoidsLIntersections L) := by
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro B hB
      rw [Finset.mem_singleton] at hB
      subst hB
      exact Finset.mem_powerset.mpr hAsub
    · intro A B hA hB
      rw [Finset.mem_singleton] at hA hB
      subst hA; subst hB
      rw [Finset.inter_self, Finset.card_range]
      exact hkL
  calc 1 = ({Finset.range k} : Finset (Finset ℕ)).card := (Finset.card_singleton _).symm
    _ ≤ _ := Finset.le_sup hmem

/-- **Sharp bottom-endpoint characterization `T_L n L = 0 ↔ range (n+1) ⊆ L`.**  The
antitone hierarchy `L ↦ T_L n L` bottoms out at `0` *exactly* when every attainable
intersection size `0, 1, …, n` is forbidden: for then even a single set is inadmissible
(its self-intersection has some size `≤ n`, hence in `L`), killing the family entirely.
The mirror of the top-endpoint `T_L_eq_pow_iff`; `⟸` is `T_L_eq_zero_of_range_subset`,
and `⟹` is the contrapositive of `one_le_T_L_of_notMem_range`. -/
theorem T_L_eq_zero_iff {n : ℕ} {L : Finset ℕ} :
    T_L n L = 0 ↔ Finset.range (n + 1) ⊆ L := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨k, hkrange, hkL⟩ := Finset.not_subset.mp hcon
    rw [Finset.mem_range] at hkrange
    have := one_le_T_L_of_notMem_range (n := n) (L := L) (k := k) (by omega) hkL
    omega
  · exact T_L_eq_zero_of_range_subset

/-- **Vanishing of `T(n, r)` is degenerate: `T n r = 0 ↔ n = 0 ∧ r = 0`.**  The singleton
specialization of `T_L_eq_zero_iff` through `T_L_singleton`: `range (n+1) ⊆ {r}` forces
`n + 1 ≤ 1` (a singleton cannot contain the two distinct values `0` and `1`), i.e. `n = 0`,
and then `r = 0`.  So the extremal `r`-avoidance count is nonzero in every nondegenerate
case — consistent with `T_n_0` (`T n 0 = 2ⁿ⁻¹`) and `one_le_T`. -/
theorem T_eq_zero_iff {n r : ℕ} : T n r = 0 ↔ n = 0 ∧ r = 0 := by
  rw [← T_L_singleton, T_L_eq_zero_iff]
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({r} : Finset ℕ) := h (Finset.mem_range.mpr (by omega))
    rw [Finset.mem_singleton] at h0
    refine ⟨?_, by omega⟩
    by_contra hn
    have h1 : (1 : ℕ) ∈ ({r} : Finset ℕ) := h (Finset.mem_range.mpr (by omega))
    rw [Finset.mem_singleton] at h1
    omega
  · rintro ⟨rfl, rfl⟩
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Finset.mem_singleton]
    omega

end Erdos703
