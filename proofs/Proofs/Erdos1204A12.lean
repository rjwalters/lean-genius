import Proofs.Erdos1204A11

/-
# Erdős #1204 — the exact value `A(12) = 42`

Continues the exact-value frontier
`A(2)=2, A(3)=6, A(4)=8, A(5)=12, A(6)=16, A(7)=20, A(8)=26, A(9)=30, A(10)=32, A(11)=36`
(`Erdos1204Problem.lean`, `Erdos1204A4`–`A11`) with the next Hardy–Littlewood minimal
diameter `A(12) = H(12) = 42` (OEIS A008407), verified and axiom-free.

- **Upper bound** `A(12) ≤ 42` (`A_twelve_le`): the witness
  `{0,2,6,8,12,18,20,26,30,32,36,42}` (the `A(11)` witness extended by `42`) is admissible —
  all even (misses the odd class mod 2); residues `0,2,0,2,0,0,2,2,0,2,0,0` mod 3 (misses
  class 1); residues `0,2,1,3,2,3,0,1,0,2,1,2` mod 5 (misses class 4); residues
  `0,2,6,1,5,4,6,5,2,4,1,0` mod 7 (misses class 3); residues `0,2,6,8,1,7,9,4,8,10,3,9` mod 11
  (misses class 5). Primes `p ≥ 13` are automatic since `|a| = 12 < p`.
- **Lower bound** `A(12) ≥ 42` (`admissible_twelve_sup_ge`): here the frontier crosses the
  point where the mod-`2,3,5` sieve stops sufficing. On the window `{0,…,41}` (length `42`)
  the mod-`2,3,5` density is `42·(1/2)(2/3)(4/5) = 11.2` on average but its exact maximum
  over the `30` missed-class triples is **`12`** — no longer `< 12`, so `p = 5` alone can no
  longer close the bound (worst triple: miss `0` mod `2`, `0` mod `3`, `3` mod `5`). Adding
  the prime `7` restores the margin: over all `2·3·5·7 = 210` choices of a missed class
  modulo each of `2,3,5,7`, the surviving residues inside `{0,…,41}` number at most `11`
  (checked by `decide`). So an admissible set contained in `{0,…,41}` has at most `11 < 12`
  elements, and any admissible `12`-set therefore has an element `≥ 42`.

**Why `p = 7` becomes binding.** Through `A(11)` the window sat close enough to the
primorial `2·3·5 = 30` that the mod-`2,3,5` sieve density stayed below the target. At
`A(12)` the window `{0,…,41}` climbs to length `42 > 30`, and the mod-`2,3,5` survivor count
reaches exactly `12`. This is the first frontier value past `A(8)` where the small-`{2,3,5}`
sieve is insufficient and the next prime `7` must be brought in — the sieve analogue of the
forced-set analysis `A(8)` required.

The asymptotics `A(k) ∼ k log k` remain OPEN (need sieve theory).
-/

namespace Erdos1204

open Finset

/-- The witness `{0,2,6,8,12,18,20,26,30,32,36,42}` (the `A(11)` witness plus `42`) is
admissible: even ⇒ misses the odd class mod 2; residues `0,2,0,2,0,0,2,2,0,2,0,0` mod 3 ⇒
misses class 1; residues `0,2,1,3,2,3,0,1,0,2,1,2` mod 5 ⇒ misses class 4; residues
`0,2,6,1,5,4,6,5,2,4,1,0` mod 7 ⇒ misses class 3; residues `0,2,6,8,1,7,9,4,8,10,3,9` mod 11
⇒ misses class 5. (Primes `p ≥ 13` are automatic since `|a| = 12 < p`.) Gives `A(12) ≤ 42`. -/
theorem admissible_witness_twelve :
    Admissible ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42} : Finset ℕ) := by
  rw [admissible_iff_card]
  intro p hp hcard
  have hc : ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42} : Finset ℕ).card = 12 := by decide
  rw [hc] at hcard
  interval_cases p
  · exact absurd hp (by decide)   -- p = 0
  · exact absurd hp (by decide)   -- p = 1
  · exact ⟨1, by intro x hx; fin_cases hx <;> decide⟩   -- p = 2: miss class 1
  · exact ⟨1, by intro x hx; fin_cases hx <;> decide⟩   -- p = 3: miss class 1
  · exact absurd hp (by decide)   -- p = 4: not prime
  · exact ⟨4, by intro x hx; fin_cases hx <;> decide⟩   -- p = 5: miss class 4
  · exact absurd hp (by decide)   -- p = 6: not prime
  · exact ⟨3, by intro x hx; fin_cases hx <;> decide⟩   -- p = 7: miss class 3
  · exact absurd hp (by decide)   -- p = 8: not prime
  · exact absurd hp (by decide)   -- p = 9: not prime
  · exact absurd hp (by decide)   -- p = 10: not prime
  · exact ⟨5, by intro x hx; fin_cases hx <;> decide⟩   -- p = 11: miss class 5
  · exact absurd hp (by decide)   -- p = 12: not prime

/-- **`A(12) ≤ 42`.** The admissible `12`-set `{0,2,6,8,12,18,20,26,30,32,36,42}` has largest
element `42`, so the minimal largest element of an admissible `12`-set is at most `42`.
This is the upper half of the Hardy–Littlewood value `H(12) = 42`. -/
theorem A_twelve_le : A 12 ≤ 42 := by
  have h := A_le (k := 12) (a := ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42} : Finset ℕ))
    (by decide) admissible_witness_twelve
  have hs : ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42} : Finset ℕ).sup id = 42 := by decide
  rwa [hs] at h

/-- **Lower-bound core.** Every admissible `12`-set has largest element at least `42`.

If the maximum were `≤ 41`, the set would sit in `{0,…,41}`. Admissibility supplies a
missed residue class modulo each of `2`, `3`, `5` and `7`, so the set is contained in the
filter of `{0,…,41}` avoiding all four classes. That filter has at most `11` elements for
*every* choice of the four missed classes (checked by `decide` over the `2·3·5·7 = 210`
combinations). Hence the set has at most `11 < 12` elements — impossible.

Unlike `A(9)`–`A(11)`, the prime `7` is now *needed*: the mod-`2,3,5` sieve density on
`{0,…,41}` reaches `12`, so `p = 5` alone no longer closes the bound. -/
theorem admissible_twelve_sup_ge {a : Finset ℕ} (hcard : a.card = 12)
    (ha : Admissible a) : 42 ≤ a.sup id := by
  by_contra hlt
  push_neg at hlt
  have hbound : ∀ x ∈ a, x ≤ 41 := by
    intro x hx
    have h1 : id x ≤ a.sup id := Finset.le_sup hx
    simp only [id_eq] at h1
    omega
  obtain ⟨r2, hr2⟩ := ha 2 (by decide)
  obtain ⟨r3, hr3⟩ := ha 3 (by decide)
  obtain ⟨r5, hr5⟩ := ha 5 (by decide)
  obtain ⟨r7, hr7⟩ := ha 7 (by decide)
  -- Every element of `a` lies in `{0,…,41}` and dodges the four missed classes.
  have hsub : a ⊆ (Finset.range 42).filter
      (fun x : ℕ => (x : ZMod 2) ≠ r2 ∧ (x : ZMod 3) ≠ r3 ∧ (x : ZMod 5) ≠ r5 ∧
        (x : ZMod 7) ≠ r7) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hbound x hx; omega, hr2 x hx, hr3 x hx, hr5 x hx, hr7 x hx⟩
  -- For every 4-tuple of missed classes the surviving filter has at most `11` elements.
  have hcardf : ((Finset.range 42).filter
      (fun x : ℕ => (x : ZMod 2) ≠ r2 ∧ (x : ZMod 3) ≠ r3 ∧ (x : ZMod 5) ≠ r5 ∧
        (x : ZMod 7) ≠ r7)).card ≤ 11 := by
    fin_cases r2 <;> fin_cases r3 <;> fin_cases r5 <;> fin_cases r7 <;> decide
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  omega

/-- **`A(12) = 42`.** The minimal largest element of an admissible `12`-set is `42`,
attained by `{0,2,6,8,12,18,20,26,30,32,36,42}`. This matches the Hardy–Littlewood minimal
diameter `H(12) = 42` (OEIS A008407) and continues the frontier
`A(2)=2, …, A(11)=36, A(12)=42`. It is the first frontier value past `A(8)` where the
mod-`2,3,5` sieve no longer suffices and the prime `7` must be brought in. -/
theorem A_twelve : A 12 = 42 := by
  refine le_antisymm A_twelve_le ?_
  obtain ⟨a, hcard, ha, hsup⟩ := A_mem 12
  have hge := admissible_twelve_sup_ge hcard ha
  omega

/-- **`A(12) ≥ 42`.** Restatement of the lower bound now that the exact value is known. -/
theorem A_twelve_ge : 42 ≤ A 12 := by rw [A_twelve]

/-- **`A(12) = 42`, as the sharp two-sided sandwich.** -/
theorem A_twelve_bounds : 42 ≤ A 12 ∧ A 12 ≤ 42 :=
  ⟨A_twelve_ge, A_twelve_le⟩

-- Axiom audit: axiom-free (only `propext, Classical.choice, Quot.sound`).
#print axioms A_twelve

end Erdos1204
