import Mathlib
import Proofs.CauchyInterlacingPoincareSubmatrixEigenvalues

/-
# The matrix Ky Fan / Schur trace bound for a principal submatrix

`CauchyInterlacingPoincareSubmatrixEigenvalues.lean` restates Poincaré separation
in Mathlib's native matrix eigenvalues `Matrix.IsHermitian.eigenvalues₀`
(`poincare_separation_submatrix_eigenvalues₀`): for a Hermitian `(n+m) × (n+m)`
matrix `A` with descending eigenvalues `λ := hA.eigenvalues₀`, and an injective
choice of retained coordinates `e : Fin n → Fin (n+m)` giving the principal
submatrix `A.submatrix e e` with descending eigenvalues `μ := (hA.submatrix e).eigenvalues₀`,

  `λ ⟨k+m⟩ ≤ μ ⟨k⟩`   and   `μ ⟨k⟩ ≤ λ ⟨k⟩`   for every `k : Fin n`.

This file reads those **termwise** inequalities as a statement about **sums**,
i.e. about the **trace** of the principal submatrix.  Summing the pointwise bounds
over all of `Fin n` and identifying `∑ μ` with the trace of the submatrix (via
Mathlib's `Matrix.IsHermitian.trace_eq_sum_eigenvalues`) gives the sharp
enclosure of the submatrix trace between the extremal partial spectra of `A`:

  `∑_{k : Fin n} λ ⟨k+m⟩  ≤  re (tr (A.submatrix e e))  ≤  ∑_{k : Fin n} λ ⟨k⟩`.

The upper bound is the **Schur / Ky Fan maximum principle** specialised to
coordinate compressions: *the trace of any `n × n` principal submatrix is at most
the sum of the `n` largest eigenvalues of the full matrix* — equivalently, the
spectrum of `A.submatrix e e` is weakly majorised by the top `n` eigenvalues of
`A`.  The lower bound is the dual statement with the `n` smallest eigenvalues.

Both are pure structural consequences of `poincare_separation_submatrix_eigenvalues₀`:
no new spectral theory, only `Finset.sum_le_sum` on the termwise interlacing and
the trace/eigenvalue bridge.

This is the native-matrix, principal-submatrix analogue of the abstract
operator-level Ky Fan trace bound `CauchyInterlacing.KyFan.trace_interlacing`
(that one is stated for an abstract orthogonal compression through
`LinearMap.IsSymmetric.eigenvalues`; this one is fully matrix facing, tying the
concrete `Matrix.trace` to `eigenvalues₀`).

Research file — intentionally NOT registered in `Proofs.lean`.
-/

open scoped InnerProductSpace Matrix
open Matrix

namespace CauchyInterlacing.PoincareSubmatrix

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-! ### Bridge: the sum of `eigenvalues₀` over `Fin n` is the (real) trace -/

/-- The sum of a Hermitian `n × n` matrix's descending eigenvalues `eigenvalues₀`,
reindexed along `Fin n`, is the real part of its trace.  Combines Mathlib's
`trace_eq_sum_eigenvalues` (which sums the `n`-indexed `eigenvalues`) with the
`eigenvalues₀ ∘ equiv = eigenvalues` reindexing that *defines* `eigenvalues`. -/
theorem sum_eigenvalues₀_fin_eq_re_trace {N : ℕ} (B : Matrix (Fin N) (Fin N) 𝕜)
    (hB : B.IsHermitian) :
    ∑ k : Fin N, hB.eigenvalues₀ ⟨(k : ℕ), by rw [Fintype.card_fin]; exact k.isLt⟩
      = RCLike.re B.trace := by
  -- `re (trace) = ∑_{i : Fin N} eigenvalues i`, real coercions dropping through `re`.
  have htr : RCLike.re B.trace = ∑ i : Fin N, hB.eigenvalues i := by
    rw [hB.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum, RCLike.ofReal_re]
  rw [htr]
  -- Reindex the `⟨k, _⟩`-sum over `Fin N` to the full `Fin (card (Fin N))`-sum
  -- (propositional reindex along `finCongr`; no kernel `equivOfCardEq` reduction).
  have hsum : ∑ k : Fin N, hB.eigenvalues₀ ⟨(k : ℕ), by rw [Fintype.card_fin]; exact k.isLt⟩
      = ∑ j : Fin (Fintype.card (Fin N)), hB.eigenvalues₀ j :=
    Fintype.sum_equiv (finCongr (Fintype.card_fin N).symm) _ _
      (fun k => congrArg hB.eigenvalues₀ (Fin.ext rfl))
  rw [hsum]
  -- `∑_j eigenvalues₀ j = ∑_i eigenvalues i`: `eigenvalues` is *defined* as
  -- `eigenvalues₀ ∘ (equivOfCardEq _).symm`; unfold it propositionally and reindex.
  simp only [Matrix.IsHermitian.eigenvalues]
  exact (Equiv.sum_comp _ hB.eigenvalues₀).symm

/-! ### The Schur / Ky Fan trace enclosure in native matrix form -/

/-- **Schur / Ky Fan upper bound (native matrix form).**  The real part of the
trace of an `n × n` principal submatrix `A.submatrix e e` is at most the sum of
the `n` largest eigenvalues of the Hermitian matrix `A`.  This is the
matrix-facing Schur inequality: summing the pointwise interlacing `μ ⟨k⟩ ≤ λ ⟨k⟩`
over `Fin n`. -/
theorem re_trace_submatrix_le_sum_top_eigenvalues₀
    (A : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜) (hA : A.IsHermitian)
    (e : Fin n → Fin (n + m)) (he : Function.Injective e) :
    RCLike.re (A.submatrix e e).trace
      ≤ ∑ k : Fin n, hA.eigenvalues₀ ⟨(k : ℕ), by rw [Fintype.card_fin]; have := k.isLt; omega⟩ := by
  rw [← sum_eigenvalues₀_fin_eq_re_trace (A.submatrix e e) (hA.submatrix e)]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (poincare_separation_submatrix_eigenvalues₀ A hA e he k).2

/-- **Dual Ky Fan lower bound (native matrix form).**  The real part of the trace
of an `n × n` principal submatrix `A.submatrix e e` is at least the sum of the
`n` smallest eigenvalues of the Hermitian matrix `A`.  Summing the pointwise
interlacing `λ ⟨k+m⟩ ≤ μ ⟨k⟩` over `Fin n`. -/
theorem sum_bot_eigenvalues₀_le_re_trace_submatrix
    (A : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜) (hA : A.IsHermitian)
    (e : Fin n → Fin (n + m)) (he : Function.Injective e) :
    ∑ k : Fin n, hA.eigenvalues₀ ⟨(k : ℕ) + m, by rw [Fintype.card_fin]; have := k.isLt; omega⟩
      ≤ RCLike.re (A.submatrix e e).trace := by
  rw [← sum_eigenvalues₀_fin_eq_re_trace (A.submatrix e e) (hA.submatrix e)]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (poincare_separation_submatrix_eigenvalues₀ A hA e he k).1

/-- **Trace interlacing / Schur enclosure (native matrix form).**  The trace of an
`n × n` principal submatrix of a Hermitian `(n+m) × (n+m)` matrix `A` lies between
the sum of the `n` smallest and the sum of the `n` largest eigenvalues of `A`:

  `∑_{k} λ ⟨k+m⟩ ≤ re (tr (A.submatrix e e)) ≤ ∑_{k} λ ⟨k⟩`.

The two-sided sharp enclosure combining the Ky Fan maximum principle with its
dual, stated entirely through `Matrix.trace` and `Matrix.IsHermitian.eigenvalues₀`. -/
theorem trace_submatrix_interlacing_eigenvalues₀
    (A : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜) (hA : A.IsHermitian)
    (e : Fin n → Fin (n + m)) (he : Function.Injective e) :
    (∑ k : Fin n, hA.eigenvalues₀ ⟨(k : ℕ) + m, by rw [Fintype.card_fin]; have := k.isLt; omega⟩
        ≤ RCLike.re (A.submatrix e e).trace)
    ∧ (RCLike.re (A.submatrix e e).trace
        ≤ ∑ k : Fin n, hA.eigenvalues₀ ⟨(k : ℕ), by rw [Fintype.card_fin]; have := k.isLt; omega⟩) :=
  ⟨sum_bot_eigenvalues₀_le_re_trace_submatrix A hA e he,
    re_trace_submatrix_le_sum_top_eigenvalues₀ A hA e he⟩

end CauchyInterlacing.PoincareSubmatrix
