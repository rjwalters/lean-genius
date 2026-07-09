/-
# Erdős #1204 (general lower bound): the prime-3 sieve term  A(k) ≥ 3(k − 2)

`Erdos1204Problem.lean` proves the parity lower bound `A(k) ≥ 2(k − 1)`
(`two_mul_sub_one_le_A`), the leading prime-`2` term of the sieve heuristic behind
the conjecture `A(k) ∼ k log k`. This file adds the next prime.

An admissible set misses a residue class modulo **every** prime, in particular
modulo `3` as well as modulo `2`. Combining the two constraints, its elements lie
in a single parity class *and* in only two of the three classes mod `3`; by the
Chinese Remainder Theorem they occupy at most `1 × 2 = 2` of the `6` residue
classes mod `6`. So an admissible `k`-set of diameter `D` has `k ≤ D/3 + O(1)`,
giving the general bound

  `A(k) ≥ 3(k − 2)`,

which strengthens the parity bound `2(k − 1)` for every `k ≥ 5`. This is the
prime-`2` · prime-`3` partial product of the sieve density `∏_p (p − 1)/p`.

No axioms, no `native_decide`; kernel-checked (`#print axioms three_mul_sub_two_le_A`
lists only `propext / Classical.choice / Quot.sound`).
-/
import Proofs.Erdos1204Problem

namespace Erdos1204

/-- **Counting in two residue classes mod 3.** A finite set of naturals, each `≤ n`,
that misses a fixed residue class `t < 3` modulo `3` occupies at most two of the three
classes, so it has at most `2·⌊n/3⌋ + 2` elements.

Proof: the order-preserving *rank among the non-`t` residues*
`y ↦ y − ⌊(y + 2 − t)/3⌋` injects the set into `{0, 1, …, 2·⌊n/3⌋ + 1}`. -/
theorem card_le_of_avoid_mod3 {s : Finset ℕ} {n t : ℕ} (ht : t < 3)
    (hbound : ∀ y ∈ s, y ≤ n) (havoid : ∀ y ∈ s, y % 3 ≠ t) :
    s.card ≤ 2 * (n / 3) + 2 := by
  have hmap : ∀ y ∈ s, y - (y + 2 - t) / 3 ∈ Finset.range (2 * (n / 3) + 2) := by
    intro y hy
    rw [Finset.mem_range]
    have h1 := hbound y hy
    have h2 := havoid y hy
    omega
  have hinj : Set.InjOn (fun y => y - (y + 2 - t) / 3) s := by
    intro y hy y' hy' h
    simp only at h
    have h2 := havoid y hy
    have h2' := havoid y' hy'
    omega
  calc s.card ≤ (Finset.range (2 * (n / 3) + 2)).card :=
        Finset.card_le_card_of_injOn hmap hinj
    _ = 2 * (n / 3) + 2 := Finset.card_range _

/-- **Prime-`2`·prime-`3` diameter bound.** Any nonempty admissible set has diameter
`max − min ≥ 3(card − 2)`.

Its elements share parity (prime `2`), so `y := (x − min)/2` is a well-defined
half-coordinate ranging over `{0, …, (max−min)/2}`; and they miss a class mod `3`
(prime `3`), which transports to the half-coordinate as a missed residue class of `y`.
`card_le_of_avoid_mod3` then bounds the count by `2·⌊(max−min)/2/3⌋ + 2`, and the
arithmetic gives `max − min ≥ 3(card − 2)`. -/
theorem admissible_diam_ge3 {a : Finset ℕ} (ha : Admissible a) (hne : a.Nonempty) :
    3 * (a.card - 2) ≤ a.max' hne - a.min' hne := by
  classical
  haveI : NeZero 3 := ⟨by norm_num⟩
  -- prime 2: every element is `≡ min (mod 2)`, hence `2 ∣ x - min`
  have hdvd : ∀ x ∈ a, 2 ∣ (x - a.min' hne) := by
    intro x hx
    have hmx : a.min' hne ≤ x := a.min'_le x hx
    have hpar : ((a.min' hne : ℕ) : ZMod 2) = (x : ZMod 2) :=
      admissible_same_parity ha (a.min'_mem hne) hx
    rw [ZMod.natCast_eq_natCast_iff] at hpar
    exact (Nat.modEq_iff_dvd' hmx).mp hpar
  -- prime 3: `a` misses a class `r3`; transport it to the half-coordinate `y = (x-min)/2`
  obtain ⟨r3, hr3⟩ := ha 3 (by norm_num)
  set s3 : ZMod 3 := 2 * (r3 - (a.min' hne : ZMod 3)) with hs3
  have hzinv : ∀ z : ZMod 3, (2 : ZMod 3) * (2 * z) = z := by decide
  have havoidZ : ∀ x ∈ a, (((x - a.min' hne) / 2 : ℕ) : ZMod 3) ≠ s3 := by
    intro x hx
    have hmx : a.min' hne ≤ x := a.min'_le x hx
    obtain ⟨u, hu⟩ := hdvd x hx
    have hxu : x = a.min' hne + 2 * u := by omega
    have hy : ((x - a.min' hne) / 2 : ℕ) = u := by omega
    rw [hy]
    intro hcon                                   -- (u : ZMod 3) = s3
    apply hr3 x hx
    have hcast : (x : ZMod 3) = (a.min' hne : ZMod 3) + 2 * (u : ZMod 3) := by
      rw [hxu]; push_cast; ring
    rw [hcast, hcon, hs3, hzinv]
    ring
  -- convert the missed ZMod-3 class to a missed Nat residue `t < 3`
  set t : ℕ := s3.val with ht
  have htlt : t < 3 := s3.val_lt
  have havoid : ∀ x ∈ a, ((x - a.min' hne) / 2) % 3 ≠ t := by
    intro x hx hmod
    apply havoidZ x hx
    have e1 : (((x - a.min' hne) / 2 : ℕ) : ZMod 3)
        = ((((x - a.min' hne) / 2) % 3 : ℕ) : ZMod 3) :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ 3)).symm
    rw [e1, hmod, ht]
    exact ZMod.natCast_rightInverse s3
  -- pass to the half-coordinate set `S = { (x-min)/2 : x ∈ a }`, then count via
  -- `card_le_of_avoid_mod3`
  set S := a.image (fun x => (x - a.min' hne) / 2) with hS
  have hScard : S.card = a.card := by
    rw [hS]
    apply Finset.card_image_of_injOn
    intro x hx x' hx' h
    simp only at h
    have hmx : a.min' hne ≤ x := a.min'_le x hx
    have hmx' : a.min' hne ≤ x' := a.min'_le x' hx'
    obtain ⟨u, hu⟩ := hdvd x hx
    obtain ⟨u', hu'⟩ := hdvd x' hx'
    omega
  have hSbound : ∀ y ∈ S, y ≤ (a.max' hne - a.min' hne) / 2 := by
    intro y hy
    rw [hS] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hmx : a.min' hne ≤ x := a.min'_le x hx
    have hxM : x ≤ a.max' hne := a.le_max' x hx
    obtain ⟨u, hu⟩ := hdvd x hx
    omega
  have hSavoid : ∀ y ∈ S, y % 3 ≠ t := by
    intro y hy
    rw [hS] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact havoid x hx
  have hcard : a.card ≤ 2 * ((a.max' hne - a.min' hne) / 2 / 3) + 2 := by
    rw [← hScard]
    exact card_le_of_avoid_mod3 htlt hSbound hSavoid
  omega

/-- **Sharpened lower bound (primes 2 and 3).** Any admissible `k`-set has largest
element `a.sup id ≥ 3(k − 2)`: its diameter is `≥ 3(k − 2)` (`admissible_diam_ge3`)
and its least element is `≥ 0`. -/
theorem admissible_three_mul_sub_two_le_sup {a : Finset ℕ} (ha : Admissible a) :
    3 * (a.card - 2) ≤ a.sup id := by
  rcases a.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hdiam := admissible_diam_ge3 ha hne
    have hmax_le_sup : a.max' hne ≤ a.sup id := Finset.le_sup (f := id) (a.max'_mem hne)
    omega

/-- **`A(k) ≥ 3(k − 2)`,** the prime-`2`·prime-`3` sieve lower bound. This strengthens
the parity bound `two_mul_sub_one_le_A : A(k) ≥ 2(k − 1)` for every `k ≥ 5`
(`3(k − 2) > 2(k − 1) ⇔ k > 4`), and is the first general lower bound for Erdős #1204
that uses the prime `3`. It is consistent with the computed exact values
`A(5) = 12 ≥ 9`, `A(6) = 16 ≥ 12`, `A(7) = 20 ≥ 15`.

Each further prime `p` would contribute a factor `p/(p−1)` (an admissible set occupies
`≤ p − 1` of the `p` classes); summing these `log`-divergent factors over the primes
`≤ k` is the sieve heuristic behind the conjecture `A(k) ∼ k log k`, which stays OPEN. -/
theorem three_mul_sub_two_le_A (k : ℕ) : 3 * (k - 2) ≤ A k := by
  obtain ⟨a, hcard, ha, hsup⟩ := A_mem k
  have h := admissible_three_mul_sub_two_le_sup ha
  rw [hcard, hsup] at h
  exact h

end Erdos1204
