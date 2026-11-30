#!/usr/bin/env python3
"""Generate proofs/Proofs/CyclotomicPolynomialsOQ02OQ16.lean — the octic layer."""
from math import gcd

CONFIG = [  # (n, second-focus exponent j)
    (15, 2), (16, 3), (20, 3), (24, 5), (30, 7),
]
NAMES = {15: "fifteen", 16: "sixteen", 20: "twenty", 24: "twentyfour", 30: "thirty"}

HEADER = r'''/-
# OCTIC cyclotomic lemniscates: the `φ(n) = 8` layer closes (n = 15, 16, 20, 24, 30)

## What this file proves

The sextic layer (OQ14/OQ15) closed all `φ(n) = 6` cyclotomic lemniscates.
This file closes the OCTIC layer — all five `φ(n) = 8` values at once:

* `not_isPreconnected_levelSet_fifteen` … `_thirty` — `{z : ‖Φₙ(z)‖ < C}` is
  disconnected for every `0 < C < 1/1679616` and `n ∈ {15, 16, 20, 24, 30}`.
* `not_isPreconnected_levelSet_octic` — the uniform capstone (threshold
  `(1/6)⁸ = 1/1679616`), with path-connectivity corollaries throughout.

## Method: ONE radical bound replaces every minimal polynomial

The sextic sessions needed the minimal cubics of `cos (2π/9)` and `cos (2π/7)`.
The octic layer needs `cos (2π/15)` — whose minimal polynomial is an
irreducible QUARTIC — plus `cos (π/8)`, `cos (π/5)`, `cos (π/6)`.  None of
them is computed here.  The observation making that possible: with engine
radius `r = 1/6` the separation criterion `2r < dist` amounts to
`cos Δ < 17/18` for each angle gap `Δ`, and EVERY folded gap between distinct
primitive n-th roots (`n` in the octic family) is at least `π/8`:
the smallest is `2π/15 = 24° > 22.5°` (at `n = 15, 30`; coprimality disposes
of all nearer non-primitive neighbours).  Since `cos` decreases on `[0, π]`,
a single analytic input

  `cos (π/8) = √(2+√2)/2 < 17/18`   (`cos_pi_div_eight_lt`,
  half-angle formula + `√2 < 1.415` — no quartic, no heptagon trick)

drives all `5 × 7` separation branches through the shared monotonicity
criterion `cos_gap_lt : π/8 ≤ δ → δ ≤ π → cos δ < 17/18`.

Everything else is the OQ13 engine `not_isPreconnected_lemniscate` over the
abstract `primitiveRoots` factorization exactly as in OQ14/OQ15, with the
chord–cosine bridge `dist_exp_mul_I_sq` imported from OQ14.

No axioms, no sorries.
-/

import Mathlib
import Proofs.CyclotomicPolynomialsOQ02OQ13
import Proofs.CyclotomicPolynomialsOQ02OQ14

open Complex Polynomial Metric

namespace CyclotomicPolynomialsOQ02OQ16

open CyclotomicPolynomialsOQ02OQ13
open CyclotomicPolynomialsOQ02OQ14 (dist_exp_mul_I_sq)

/-! ## The one analytic input: `cos (π/8) < 17/18` -/

/-- **`cos (π/8) < 17/18`.**  Half-angle: `cos²(π/8) = 1/2 + cos(π/4)/2
= (2+√2)/4`; with `√2 < 1.415` this is `< (17/18)²`, and `cos (π/8) ≥ 0`. -/
lemma cos_pi_div_eight_lt : Real.cos (Real.pi / 8) < 17 / 18 := by
  have hsq : Real.cos (Real.pi / 8) ^ 2 = 1 / 2 + Real.cos (Real.pi / 4) / 2 := by
    have h := Real.cos_sq (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at h
    exact h
  rw [Real.cos_pi_div_four] at hsq
  have hs2 : Real.sqrt 2 < 1.415 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpos : 0 ≤ Real.cos (Real.pi / 8) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  nlinarith [hsq, hs2, hpos]

/-- **The shared gap criterion**: any angle gap in `[π/8, π]` has cosine
below the `r = 1/6` separation threshold `17/18` (monotonicity of `cos`
on `[0, π]` down to `cos_pi_div_eight_lt`). -/
lemma cos_gap_lt {δ : ℝ} (h1 : Real.pi / 8 ≤ δ) (h2 : δ ≤ Real.pi) :
    Real.cos δ < 17 / 18 := by
  have hmono : Real.cos δ ≤ Real.cos (Real.pi / 8) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  linarith [cos_pi_div_eight_lt]

/-- The chord criterion used with `r = 1/6`: a cosine gap below `17/18` puts
the two circle points at distance `> 1/3`. -/
lemma one_third_lt_dist_of_cos_lt {α β : ℝ} (h : Real.cos (α - β) < 17 / 18) :
    2 * (1 / 6 : ℝ) < dist (Complex.exp (↑α * Complex.I)) (Complex.exp (↑β * Complex.I)) := by
  have hd := dist_exp_mul_I_sq α β
  have h0 : (0 : ℝ) ≤ dist (Complex.exp (↑α * Complex.I)) (Complex.exp (↑β * Complex.I)) :=
    dist_nonneg
  nlinarith [hd, h, h0]
'''

THEOREM = r'''
/-! ## `n = {n}`: the lemniscate of `Φ{sub}` disconnects -/

/-- **The octic lemniscate `{{|Φ{sub}(z)| < C}}` is disconnected for
`C < 1/1679616`.**  The ball of radius `1/6` at `ζ = exp(2πi/{n})` splits off:
every other primitive {n}th root sits at a folded angle gap `≥ π/8`, hence at
distance `> 1/3` (`cos_gap_lt`). -/
theorem not_isPreconnected_levelSet_{name} {{C : ℝ}} (hC : 0 < C)
    (hC' : C < 1 / 1679616) :
    ¬ IsPreconnected {{z : ℂ | ‖(cyclotomic {n} ℂ).eval z‖ < C}} := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / {n})) {n} :=
    Complex.isPrimitiveRoot_exp {n} (by norm_num)
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / {n}) with hζdef
  have hζexp : ∀ i : ℕ, ζ ^ i = Complex.exp (↑(2 * Real.pi * i / {n}) * Complex.I) := by
    intro i
    rw [hζdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hζ1 : ζ = Complex.exp (↑(2 * Real.pi / {n}) * Complex.I) := by
    have h := hζexp 1
    rw [pow_one] at h
    rw [h]
    congr 2
    push_cast
    ring
  have hset : {{z : ℂ | ‖(cyclotomic {n} ℂ).eval z‖ < C}}
      = {{z : ℂ | ‖∏ μ ∈ primitiveRoots {n} ℂ, (z - μ)‖ < C}} := by
    ext z
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, cyclotomic_eq_prod_X_sub_primitiveRoots hζ,
      Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hset]
  have hcard : (primitiveRoots {n} ℂ).card = 8 := by
    rw [Complex.card_primitiveRoots]
    decide
  refine not_isPreconnected_lemniscate (a := ζ) (b := ζ ^ {j}) ?_ ?_ ?_ hC
    (by norm_num : (0 : ℝ) ≤ 1 / 6) ?_ ?_
  · exact (mem_primitiveRoots (by norm_num)).mpr hζ
  · exact (mem_primitiveRoots (by norm_num)).mpr
      ((hζ.pow_iff_coprime (by norm_num) {j}).mpr (by decide))
  · -- `ζ^{j} ≠ ζ`
    intro h
    have hne : ζ ≠ 0 := Complex.exp_ne_zero _
    have hj : ζ ^ {jm1} = 1 := by
      have h' : ζ * ζ ^ {jm1} = ζ * 1 := by
        rw [mul_one, ← pow_succ']
        exact h
      exact mul_left_cancel₀ hne h'
    have hdvd : ({n} : ℕ) ∣ {jm1} := hζ.dvd_of_pow_eq_one {jm1} hj
    omega
  · rw [hcard]
    have : ((1 : ℝ) / 6) ^ 8 = 1 / 1679616 := by norm_num
    linarith
  · intro μ hμ hμζ
    haveI : NeZero ({n} : ℕ) := ⟨by norm_num⟩
    have hμprim : IsPrimitiveRoot μ {n} := (mem_primitiveRoots (by norm_num)).mp hμ
    obtain ⟨i, hilt, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμprim.pow_eq_one
    have hcop : Nat.Coprime i {n} := (hζ.pow_iff_coprime (by norm_num) i).mp hμprim
    rw [dist_comm, hζexp i, hζ1]
    interval_cases i
{branches}

/-- `Φ{sub}` lemniscates are not path-connected in the sub-threshold regime. -/
theorem not_isPathConnected_levelSet_{name} {{C : ℝ}} (hC : 0 < C)
    (hC' : C < 1 / 1679616) :
    ¬ IsPathConnected {{z : ℂ | ‖(cyclotomic {n} ℂ).eval z‖ < C}} :=
  fun h => not_isPreconnected_levelSet_{name} hC hC' h.isConnected.isPreconnected
'''

CAPSTONE = r'''
/-! ## The octic capstone -/

/-- **The `φ(n) = 8` layer is CLOSED**: for every `n` with `φ(n) = 8` — i.e.
`n ∈ {15, 16, 20, 24, 30}` — the cyclotomic lemniscate `{z : ‖Φₙ(z)‖ < C}` is
disconnected for every `0 < C < 1/1679616` (uniform threshold `(1/6)⁸`). -/
theorem not_isPreconnected_levelSet_octic {n : ℕ}
    (hn : n ∈ ({15, 16, 20, 24, 30} : Finset ℕ)) {C : ℝ} (hC : 0 < C)
    (hC' : C < 1 / 1679616) :
    ¬ IsPreconnected {z : ℂ | ‖(cyclotomic n ℂ).eval z‖ < C} := by
  fin_cases hn
  · exact not_isPreconnected_levelSet_fifteen hC hC'
  · exact not_isPreconnected_levelSet_sixteen hC hC'
  · exact not_isPreconnected_levelSet_twenty hC hC'
  · exact not_isPreconnected_levelSet_twentyfour hC hC'
  · exact not_isPreconnected_levelSet_thirty hC hC'

/-- Path-connectivity form of the octic capstone. -/
theorem not_isPathConnected_levelSet_octic {n : ℕ}
    (hn : n ∈ ({15, 16, 20, 24, 30} : Finset ℕ)) {C : ℝ} (hC : 0 < C)
    (hC' : C < 1 / 1679616) :
    ¬ IsPathConnected {z : ℂ | ‖(cyclotomic n ℂ).eval z‖ < C} :=
  fun h => not_isPreconnected_levelSet_octic hn hC hC' h.isConnected.isPreconnected

#check @cos_pi_div_eight_lt
#check @cos_gap_lt
#check @not_isPreconnected_levelSet_fifteen
#check @not_isPreconnected_levelSet_sixteen
#check @not_isPreconnected_levelSet_twenty
#check @not_isPreconnected_levelSet_twentyfour
#check @not_isPreconnected_levelSet_thirty
#check @not_isPreconnected_levelSet_octic
#check @not_isPathConnected_levelSet_octic

end CyclotomicPolynomialsOQ02OQ16
'''


def branches_for(n: int) -> str:
    out = []
    for i in range(n):
        if gcd(i, n) != 1:
            out.append("    · exact absurd hcop (by decide)")
            continue
        if i == 1:
            out.append("    · exact absurd (pow_one ζ) hμζ")
            continue
        K = 2 * (i - 1)
        if K <= n:  # non-reflex gap 2(i-1)π/n
            deg = 360 * (i - 1) // n if (360 * (i - 1)) % n == 0 else None
            comment = f"gap `{K}π/{n}`"
            out.append(f"    · -- `i = {i}`, {comment}")
            out.append("      apply one_third_lt_dist_of_cos_lt")
            out.append("      push_cast")
            out.append(
                f"      rw [show 2 * Real.pi * {i} / {n} - 2 * Real.pi / {n} "
                f"= {K} * Real.pi / {n} by ring]")
            out.append(
                "      exact cos_gap_lt (by nlinarith [Real.pi_pos]) "
                "(by nlinarith [Real.pi_pos])")
            # sanity: folded gap >= pi/8  <=>  16*(i-1) >= n
            assert 16 * (i - 1) >= n, (n, i)
        else:  # reflex: fold via cos(2π − δ)
            K2 = 2 * (n - i + 1)
            out.append(f"    · -- `i = {i}`, reflex gap, folds to `{K2}π/{n}`")
            out.append("      apply one_third_lt_dist_of_cos_lt")
            out.append("      push_cast")
            out.append(
                f"      rw [show 2 * Real.pi * {i} / {n} - 2 * Real.pi / {n} "
                f"= 2 * Real.pi - {K2} * Real.pi / {n} by ring, Real.cos_two_pi_sub]")
            out.append(
                "      exact cos_gap_lt (by nlinarith [Real.pi_pos]) "
                "(by nlinarith [Real.pi_pos])")
            assert 16 * (n - i + 1) >= n, (n, i)
            assert K2 <= n, (n, i)
    return "\n".join(out)


parts = [HEADER]
for n, j in CONFIG:
    assert gcd(j, n) == 1 and j != 1
    parts.append(THEOREM.format(n=n, j=j, jm1=j - 1, name=NAMES[n],
                                sub="₁₅ ₁₆ ₂₀ ₂₄ ₃₀".split()[
                                    [15, 16, 20, 24, 30].index(n)],
                                branches=branches_for(n)))
parts.append(CAPSTONE)

with open("proofs/Proofs/CyclotomicPolynomialsOQ02OQ16.lean", "w") as f:
    f.write("".join(parts))
print("generated", sum(p.count("\n") for p in parts), "lines")
