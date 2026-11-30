/-
# Littlewood's Equivalence:  RH  ⟺  M(x) = O(x^{1/2+ε})

This file formalizes the classical theorem of Littlewood (1912):

  The Riemann Hypothesis is *equivalent* to the statement that, for every ε > 0,
  the Mertens function M(x) = Σ_{n ≤ x} μ(n) satisfies M(x) = O(x^{1/2+ε}).

**Status**: axiomatized.  Both directions of the equivalence need analytic
machinery that is not in Mathlib, so each is taken as an axiom and the
biconditional is assembled from them.  (A Lean 4 formal proof of RH itself was
released on 20 November 2026 and certified by the Lean FRO and the Mathlib
Initiative on 21 November 2026; as of 30 November 2026 there is no
human-readable proof and no peer-reviewed paper.  This file does not import
that proof, and Littlewood's equivalence is a separate statement.)

* Forward direction (`rh_implies_littlewood_bound`) is the axiom
  `rh_implies_mertens_eps_bound`: RH gives `|M(n)| ≤ C_ε · n^{1/2+ε}` for every
  `ε > 0` (Littlewood 1912; Titchmarsh, Thm 14.25(C)).  **Correction
  (2026-11-30):** an earlier version of this file instead axiomatized the
  sharper bound `|M(x)| ≤ C·√x` and derived the ε-form from it.  RH does *not*
  imply the `√x` bound, and that bound is believed false, so the axiom was
  replaced by the ε-form.  The machine-checked step `n^{1/2} ≤ n^{1/2+ε}` for
  `n ≥ 1` is kept as the hypothesis-explicit lemma
  `sqrt_bound_implies_littlewood_bound`.

* Reverse direction (`littlewood_bound_implies_rh`) is the deep half.  It follows
  from the convergence of the Dirichlet series Σ μ(n) n^{-s} = 1/ζ(s) for
  Re(s) > 1/2 (via partial summation of the M(n) bound), which forces ζ to be
  zero-free there.  The analytic machinery (Perron / partial summation with the
  Dirichlet series of 1/ζ) is not yet in Mathlib, so this direction is an axiom.

Thus the biconditional `littlewood_equivalence` is **not** axiomatized directly;
it is assembled from the two axiomatized implications.

**Historical note.**  The Mertens *conjecture* |M(x)| < √x (a strictly stronger
statement than Littlewood's O(x^{1/2+ε})) was disproved by Odlyzko and te Riele
(1985), and even `M(x) = O(√x)` is believed false.  Littlewood's weaker
ε-form is what RH actually gives.

Mathlib already provides `RiemannHypothesis`
(see `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`) and the Möbius function
`ArithmeticFunction.moebius`.
-/

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace RHConsequencesOQ03

open ArithmeticFunction

/-!
## The Mertens function

`M(n) = Σ_{k ≤ n} μ(k)`, the summatory function of the Möbius function.
We sum over `Finset.range (n+1)` so that `M(n)` includes the term `k = n`.
(The `k = 0` term contributes `μ(0) = 0`.)
-/

/-- The Mertens function `M(n) = Σ_{k ≤ n} μ(k)`. -/
def mertens (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.moebius k

/-- `M(n+1) = M(n) + μ(n+1)`: the Mertens function steps by one Möbius value. -/
theorem mertens_step (n : ℕ) :
    mertens (n + 1) = mertens n + ArithmeticFunction.moebius (n + 1) := by
  simp [mertens, Finset.sum_range_succ]

/-- `M(0) = 0` since `μ(0) = 0`. -/
theorem mertens_zero : mertens 0 = 0 := by
  simp [mertens]

/-- `M(1) = 1` since `μ(0) + μ(1) = 0 + 1`. -/
theorem mertens_one : mertens 1 = 1 := by
  simp [mertens, Finset.sum_range_succ]

/-!
## The Littlewood big-O condition

`LittlewoodBound` is the statement `∀ ε > 0, M(x) = O(x^{1/2+ε})`, spelled out
with an explicit constant: for every `ε > 0` there is `C > 0` with
`|M(n)| ≤ C · n^{1/2+ε}` for all `n ≥ 1`.
-/

/-- The Littlewood growth condition on the Mertens function:
for every `ε > 0` there is a constant `C > 0` such that
`|M(n)| ≤ C · n^{1/2+ε}` for all `n ≥ 1`. -/
def LittlewoodBound : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-!
## The two classical inputs
-/

/-- **Classical (RH ⟹ ε-bound; Littlewood 1912).**  The Riemann Hypothesis
implies that for every `ε > 0` there is `C > 0` with `|M(n)| ≤ C·n^{1/2+ε}`.
Its proof needs Perron's formula and a conditional bound for `1/ζ` that are not
yet available in Mathlib, so it is stated as an axiom.  RH does **not** imply
the sharper bound `|M(n)| ≤ C·√n` (believed false), which an earlier version
of this file wrongly axiomatized. -/
axiom rh_implies_mertens_eps_bound :
    RiemannHypothesis →
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
          |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- **Deep direction of Littlewood's equivalence (ε-bound ⟹ RH).**  If
`M(x) = O(x^{1/2+ε})` for every `ε > 0`, then the Dirichlet series
`Σ μ(n) n^{-s} = 1/ζ(s)` converges for `Re(s) > 1/2` (partial summation), so
`ζ` has no zeros with `Re(s) > 1/2`; by the functional equation, none with
`Re(s) < 1/2` either, which is RH.  The analytic input (partial summation
against the Dirichlet series of `1/ζ`) is not in Mathlib, so this is an axiom. -/
axiom littlewood_bound_implies_rh :
    LittlewoodBound → RiemannHypothesis

/-!
## Auxiliary monotonicity

The exponent in the Littlewood condition is monotone: a bound at exponent `ε`
automatically gives a (weaker) bound at any `ε' ≥ ε`, because `n ≥ 1`.
-/

/-- A valid `|M(n)| ≤ C·n^{1/2+ε}` bound also holds at any larger exponent
`ε' ≥ ε` (with the same constant), since `n^{1/2+ε} ≤ n^{1/2+ε'}` for `n ≥ 1`. -/
theorem mertens_bound_exponent_mono {ε ε' C : ℝ} (hle : ε ≤ ε') (hC : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε') :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc |(mertens n : ℝ)|
      ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := h n hn
    _ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε') :=
        mul_le_mul_of_nonneg_left hpow hC.le

/-!
## Forward direction

The forward direction is the ε-form axiom.  The machine-checked content here is
the comparison lemma: *if* a `√x` bound held, the ε-bound would follow, using
`√n = n^{1/2} ≤ n^{1/2+ε}` for `n ≥ 1`, `ε > 0`.  The `√x` bound is an explicit
hypothesis of that lemma; it is not asserted (and is believed false).
-/

/-- **A `√x` bound would imply the Littlewood bound (proved).**  The ε-relaxed
bound is weaker than a `√x` bound: `√n = n^{1/2} ≤ n^{1/2+ε}` once `n ≥ 1`.
The `√x` bound is a hypothesis here, not a claim. -/
theorem sqrt_bound_implies_littlewood_bound
    (hsqrtBound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |(mertens n : ℝ)| ≤ C * Real.sqrt n) : LittlewoodBound := by
  obtain ⟨C, hC, hbound⟩ := hsqrtBound
  intro ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- `√n = n^{1/2}`
  have hsqrt : Real.sqrt n = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
  -- `n^{1/2} ≤ n^{1/2+ε}` since the base is ≥ 1 and the exponent grows
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc |(mertens n : ℝ)|
      ≤ C * Real.sqrt n := hbound n hn
    _ = C * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [hsqrt]
    _ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_left hpow hC.le

/-- **RH ⟹ Littlewood bound.**  This is the ε-form axiom
`rh_implies_mertens_eps_bound`, restated with `LittlewoodBound`. -/
theorem rh_implies_littlewood_bound (h : RiemannHypothesis) : LittlewoodBound :=
  rh_implies_mertens_eps_bound h

/-!
## Littlewood's equivalence

Assembling the two axiomatized directions.
-/

/-- **Littlewood's equivalence (1912):**
`RH ⟺ (∀ ε > 0, M(x) = O(x^{1/2+ε}))`.

Both implications are taken as axioms: the forward one in its ε-form
(`rh_implies_mertens_eps_bound`), the reverse one as
`littlewood_bound_implies_rh`. -/
theorem littlewood_equivalence : RiemannHypothesis ↔ LittlewoodBound :=
  ⟨rh_implies_littlewood_bound, littlewood_bound_implies_rh⟩

/-- Restatement of the equivalence with the big-O condition written out in full. -/
theorem littlewood_equivalence_unfolded :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
          |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  littlewood_equivalence

/-- Immediate corollary: under RH, for every `ε > 0` there is an explicit growth
constant for the Mertens function. -/
theorem rh_gives_explicit_constant (h : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  (littlewood_equivalence.mp h) ε hε

end RHConsequencesOQ03
