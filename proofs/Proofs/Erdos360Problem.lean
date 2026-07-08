/-
Erdős Problem #360: Partition Sum-Free Classes

Let f(n) be minimal such that {1,...,n-1} can be partitioned into f(n) classes
so that n cannot be expressed as a sum of distinct elements from any single class.
How fast does f(n) grow?

**Answer**: f(n) ≍ n^{1/3} / (log n)^{1/3} (log log n)^{2/3} · (n/φ(n))

Determined up to a multiplicative constant by Conlon-Fox-Pham (2021).

Reference: https://erdosproblems.com/360
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient

namespace Erdos360

/-
## Overview

This problem concerns the minimum number of classes needed to partition {1,...,n-1}
such that no class contains a subset summing to n. This is related to sum-free sets
and Ramsey-type problems in additive combinatorics.

### Key Definitions

A **sum-free subset** of integers avoids representing any element as a sum of
distinct elements from the same set. Here we want each partition class to be
"n-sum-free" - no subset sums to exactly n.
-/

/-- A set S ⊆ {1,...,n-1} is n-sum-free if no subset of distinct elements sums to n. -/
def IsNSumFree (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ T : Finset ℕ, T ⊆ S → T.sum id ≠ n

/-- A partition of {1,...,n-1} into classes that are all n-sum-free. -/
def IsValidPartition (n : ℕ) (parts : Finset (Finset ℕ)) : Prop :=
  -- All elements are from {1,...,n-1}
  (∀ P ∈ parts, ∀ x ∈ P, 1 ≤ x ∧ x < n) ∧
  -- Parts are disjoint
  (∀ P Q : Finset ℕ, P ∈ parts → Q ∈ parts → P ≠ Q → Disjoint P Q) ∧
  -- Union covers {1,...,n-1}
  (∀ x : ℕ, 1 ≤ x → x < n → ∃ P ∈ parts, x ∈ P) ∧
  -- Each part is n-sum-free
  (∀ P ∈ parts, IsNSumFree n P)

/-
## The Function f(n)

f(n) is the minimum number of parts in a valid partition.
-/

/-- The set of valid partition sizes for n. -/
def ValidPartitionSizes (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ parts : Finset (Finset ℕ), parts.card = k ∧ IsValidPartition n parts}

/-- f(n) is the minimum valid partition size. -/
noncomputable def f (n : ℕ) : ℕ := sInf (ValidPartitionSizes n)

/-
## Historical Results

### Alon-Erdős (1996)
Proved that f(n) = n^{1/3 + o(1)}, with explicit bounds:
  n^{1/3} / (log n)^{4/3} ≪ f(n) ≪ n^{1/3} / (log n)^{1/3} · (log log n)^{1/3}

### Vu (2007)
Improved the lower bound to:
  f(n) ≫ n^{1/3} / log n

### Conlon-Fox-Pham (2021)
Determined the exact order of growth:
  f(n) ≍ n^{1/3} · (n/φ(n)) / ((log n)^{1/3} · (log log n)^{2/3})
-/

/-- Alon-Erdős (1996): f(n) grows like n^{1/3 + o(1)}.
This establishes the basic growth rate. -/
axiom alon_erdos_1996 :
  ∃ c₁ c₂ : ℝ, c₁ > 0 ∧ c₂ > 0 ∧
  ∀ n : ℕ, n ≥ 2 →
    c₁ * (n : ℝ)^(1/3 : ℝ) / (Real.log n)^(4/3 : ℝ) ≤ f n ∧
    (f n : ℝ) ≤ c₂ * (n : ℝ)^(1/3 : ℝ) / (Real.log n)^(1/3 : ℝ) * (Real.log (Real.log n))^(1/3 : ℝ)

/-- Vu (2007): Improved lower bound f(n) ≫ n^{1/3} / log n. -/
axiom vu_2007 :
  ∃ c : ℝ, c > 0 ∧
  ∀ n : ℕ, n ≥ 3 →
    c * (n : ℝ)^(1/3 : ℝ) / Real.log n ≤ f n

/-- Conlon-Fox-Pham (2021): Determined exact order of growth.
f(n) ≍ n^{1/3} · (n/φ(n)) / ((log n)^{1/3} · (log log n)^{2/3}) -/
axiom conlon_fox_pham_2021 :
  ∃ c₁ c₂ : ℝ, c₁ > 0 ∧ c₂ > 0 ∧
  ∀ n : ℕ, n ≥ 10 →
    let φn := Nat.totient n
    c₁ * (n : ℝ)^(1/3 : ℝ) * (n / φn) / ((Real.log n)^(1/3 : ℝ) * (Real.log (Real.log n))^(2/3 : ℝ)) ≤ f n ∧
    (f n : ℝ) ≤ c₂ * (n : ℝ)^(1/3 : ℝ) * (n / φn) / ((Real.log n)^(1/3 : ℝ) * (Real.log (Real.log n))^(2/3 : ℝ))

/-
## Key Observations

### Why n^{1/3}?

The greedy bound: The largest element ≤ n-1 that can be in a sum-free class is roughly
the cube root. If we include elements up to n^{1/3}, then choosing 3 such elements
can easily sum to n. This gives a rough lower bound of n^{1/3} classes.

### Role of n/φ(n)

The factor n/φ(n) captures arithmetic structure. When n has many small prime factors,
φ(n) is much smaller than n, making n/φ(n) large. This means more partitions are needed
because arithmetic progressions with common factors create more sum constraints.
-/

/-- For prime n, φ(n) = n - 1, so n/φ(n) ≈ 1. -/
theorem prime_totient_ratio (p : ℕ) (hp : Nat.Prime p) :
    (p : ℚ) / Nat.totient p = p / (p - 1) := by
  rw [Nat.Prime.totient_eq_pred hp]
  ring_nf
  simp

/-- For highly composite n, n/φ(n) can be large (like log log n for primorials). -/
axiom primorial_totient_ratio :
  ∀ k : ℕ, k ≥ 2 →
    let n := (Finset.range k).prod (fun i => Nat.nth Nat.Prime i)
    (n : ℝ) / Nat.totient n ≥ Real.log (Real.log k)

/-
## Small Cases

For small n, we can compute f(n) directly.
-/

/-- A set whose total sum is below `n` is automatically `n`-sum-free:
    any subset sum is bounded by the whole-set sum. -/
theorem isNSumFree_of_sum_lt {n : ℕ} {S : Finset ℕ} (h : S.sum id < n) :
    IsNSumFree n S := by
  intro T hT
  have hle : T.sum id ≤ S.sum id := Finset.sum_le_sum_of_subset hT
  omega

/-- f(2) = 1: {1} is already 2-sum-free (can't sum to 2 with one element),
    and no partition can use 0 classes. -/
theorem f_2 : f 2 = 1 := by
  have hvalid : IsValidPartition 2 {{1}} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP x hx
      simp only [Finset.mem_singleton] at hP
      subst hP
      simp only [Finset.mem_singleton] at hx
      subst hx
      omega
    · intro P Q hP hQ hPQ
      simp only [Finset.mem_singleton] at hP hQ
      subst hP; subst hQ
      exact absurd rfl hPQ
    · intro x hx1 hx2
      interval_cases x
      exact ⟨{1}, by decide, by decide⟩
    · intro P hP
      simp only [Finset.mem_singleton] at hP
      subst hP
      apply isNSumFree_of_sum_lt
      decide
  have hmem : (1 : ℕ) ∈ ValidPartitionSizes 2 := ⟨{{1}}, by decide, hvalid⟩
  unfold f
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · rw [Nat.one_le_iff_ne_zero]
    intro h
    rw [Nat.sInf_eq_zero] at h
    rcases h with h0 | hempty
    · obtain ⟨parts, hcard, hvp⟩ := h0
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      obtain ⟨_, _, hcover, _⟩ := hvp
      obtain ⟨P, hP, _⟩ := hcover 1 (by omega) (by omega)
      exact absurd hP (Finset.not_mem_empty P)
    · rw [Set.eq_empty_iff_forall_not_mem] at hempty
      exact hempty 1 hmem

/-- f(4) = 2: the classes {1,2} and {3} are both 4-sum-free and cover {1,2,3},
    while a single class must contain {1,3}, which sums to 4. -/
theorem f_4 : f 4 = 2 := by
  have hvalid : IsValidPartition 4 {{1, 2}, {3}} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with hP | hP <;> subst hP <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx <;> omega
    · intro P Q hP hQ hPQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP hQ
      rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> subst hP <;> subst hQ
      · exact absurd rfl hPQ
      · exact Finset.disjoint_left.mpr (by decide)
      · exact Finset.disjoint_left.mpr (by decide)
      · exact absurd rfl hPQ
    · intro x hx1 hx2
      interval_cases x
      · exact ⟨{1, 2}, by decide, by decide⟩
      · exact ⟨{1, 2}, by decide, by decide⟩
      · exact ⟨{3}, by decide, by decide⟩
    · intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with hP | hP <;> subst hP <;>
        apply isNSumFree_of_sum_lt <;> decide
  have hmem2 : (2 : ℕ) ∈ ValidPartitionSizes 4 := ⟨{{1, 2}, {3}}, by decide, hvalid⟩
  have hno0 : (0 : ℕ) ∉ ValidPartitionSizes 4 := by
    rintro ⟨parts, hcard, hvp⟩
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    obtain ⟨_, _, hcover, _⟩ := hvp
    obtain ⟨P, hP, _⟩ := hcover 1 (by omega) (by omega)
    exact absurd hP (Finset.not_mem_empty P)
  have hno1 : (1 : ℕ) ∉ ValidPartitionSizes 4 := by
    rintro ⟨parts, hcard, hvp⟩
    rw [Finset.card_eq_one] at hcard
    obtain ⟨P, hPeq⟩ := hcard
    subst hPeq
    obtain ⟨_, _, hcover, hsf⟩ := hvp
    obtain ⟨Q1, hQ1, h1P⟩ := hcover 1 (by omega) (by omega)
    obtain ⟨Q3, hQ3, h3P⟩ := hcover 3 (by omega) (by omega)
    simp only [Finset.mem_singleton] at hQ1 hQ3
    subst hQ1; subst hQ3
    have hsfP : IsNSumFree 4 P := hsf P (Finset.mem_singleton_self P)
    have hsub : ({1, 3} : Finset ℕ) ⊆ P := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h <;> subst h <;> assumption
    exact hsfP {1, 3} hsub (by decide)
  unfold f
  apply le_antisymm
  · exact Nat.sInf_le hmem2
  · have hne : (ValidPartitionSizes 4).Nonempty := ⟨2, hmem2⟩
    have hm := Nat.sInf_mem hne
    by_contra hlt
    push_neg at hlt
    have hcase : sInf (ValidPartitionSizes 4) = 0 ∨ sInf (ValidPartitionSizes 4) = 1 := by
      omega
    rcases hcase with h | h <;> rw [h] at hm
    · exact hno0 hm
    · exact hno1 hm

/-
## Connection to Subset Sums and Ramsey Theory

This problem is closely related to:
1. **Sum-free sets**: Sets where no element is a sum of two others
2. **Schur numbers**: Minimum k such that {1,...,n} can be k-colored avoiding x + y = z
3. **Complete sequences**: Sequences where every sufficiently large n is representable

The factor (log log n)^{2/3} in the denominator reflects deep structure from
analytic number theory and probabilistic combinatorics.
-/

/-- The main result: Problem #360 is solved. Exact order: f(n) ≍ n^{1/3}·(n/φ(n)) / ((log n)^{1/3}·(log log n)^{2/3}). -/
theorem erdos_360_solved :
    ∃ c₁ c₂ : ℝ, c₁ > 0 ∧ c₂ > 0 ∧
    ∀ n : ℕ, n ≥ 10 →
      let φn := Nat.totient n
      c₁ * (n : ℝ)^(1/3 : ℝ) * (n / φn) / ((Real.log n)^(1/3 : ℝ) * (Real.log (Real.log n))^(2/3 : ℝ)) ≤ f n ∧
      (f n : ℝ) ≤ c₂ * (n : ℝ)^(1/3 : ℝ) * (n / φn) / ((Real.log n)^(1/3 : ℝ) * (Real.log (Real.log n))^(2/3 : ℝ)) :=
  conlon_fox_pham_2021

end Erdos360
