/-
# Unimodular completion: a primitive vector extends to a `ℤ`-basis

Research: bezout-identity-oq-01-oq-02-oq-02

The parent file `BezoutIdentityOQ01OQ02OQ02.lean` establishes that `SLₙ(ℤ)` acts
transitively on primitive integer vectors (`exists_sl_mulVec_basis_of_isPrimitive`,
`isPrimitive_iff_exists_sl_column`) and repeatedly asserts, in prose, the classical
consequence that

> a primitive integer vector **extends to a `ℤ`-basis** of `ℤⁿ` (unimodular
> completion): the columns of `SLₙ(ℤ)` are exactly the primitive vectors.

That statement is only ever phrased there through the *matrix* datum `↑ₘA *ᵥ eₖ = v`.
This file turns it into the honest object it is describing: an actual
`Basis (Fin n) ℤ (Fin n → ℤ)` one of whose members is the prescribed vector.  Nothing
here is axiomatized — everything reduces to the parent transitivity theorem and the
standard `Matrix`/`Basis` bridge, so the whole file is `propext`/`Classical.choice`/
`Quot.sound`-only.

* `slColumnBasis A` — the `ℤ`-basis of `ℤⁿ` given by the **columns** of `A ∈ SLₙ(ℤ)`,
  built as the image of the standard basis under the linear equivalence
  `SpecialLinearGroup.toLin' A`.  `slColumnBasis_apply` identifies its `k`-th member
  with the column `↑ₘA *ᵥ eₖ`.
* `slColumnBasis_isPrimitive` — every member of such a basis is primitive (the parent
  `orbit_e_isPrimitive` restated for the basis object).
* `isPrimitive_of_mem_basis` — the **converse in every dimension**: *any* member of
  *any* `ℤ`-basis of `ℤⁿ` is primitive.  Uses the dual functional `b.coord i`, which
  provides an integer dual vector `w` with `w · (b i) = 1`.  No dimension hypothesis.
* `exists_basis_apply_eq_of_isPrimitive` — the **capstone (`n ≥ 2`)**: for any
  prescribed slot `i`, a primitive vector `v` is the `i`-th member of some `ℤ`-basis of
  `ℤⁿ`.  This is unimodular completion with the completing basis produced explicitly.
* `isPrimitive_iff_mem_basis` — the resulting **characterization (`n ≥ 2`)**: a vector
  is primitive iff it is a member of some `ℤ`-basis of `ℤⁿ`.
-/
import Mathlib
import Proofs.BezoutIdentityOQ01OQ02OQ02

namespace BezoutPrimitive

open Matrix Module

variable {n : ℕ}

local notation:1024 "↑ₘ" A:1024 =>
  ((A : Matrix.SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)

/-! ### The column basis of a unimodular matrix -/

/-- The `ℤ`-basis of `ℤⁿ` whose `k`-th member is the `k`-th **column** of a unimodular
matrix `A ∈ SLₙ(ℤ)`.  It is the image of the standard basis `Pi.basisFun` under the
linear equivalence `SpecialLinearGroup.toLin' A`; being an isomorphism carries a basis to
a basis, and its action on `eₖ` extracts the `k`-th column of `A`. -/
noncomputable def slColumnBasis (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    Basis (Fin n) ℤ (Fin n → ℤ) :=
  (Pi.basisFun ℤ (Fin n)).map (Matrix.SpecialLinearGroup.toLin' A)

/-- The `k`-th member of `slColumnBasis A` is the `k`-th column `↑ₘA *ᵥ eₖ` of `A`. -/
@[simp]
theorem slColumnBasis_apply (A : Matrix.SpecialLinearGroup (Fin n) ℤ) (k : Fin n) :
    slColumnBasis A k = ↑ₘA *ᵥ Pi.single k (1 : ℤ) := by
  rw [slColumnBasis, Basis.map_apply, Pi.basisFun_apply,
    Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]

/-- Every member of a column basis of a unimodular matrix is primitive.  This is the
parent `orbit_e_isPrimitive` (any column of an `SLₙ(ℤ)` matrix is primitive), transported
onto the `Basis` object. -/
theorem slColumnBasis_isPrimitive (A : Matrix.SpecialLinearGroup (Fin n) ℤ) (k : Fin n) :
    IsPrimitive (slColumnBasis A k) := by
  rw [slColumnBasis_apply]
  exact orbit_e_isPrimitive A k

/-! ### The converse: members of any `ℤ`-basis are primitive -/

/-- **Members of a `ℤ`-basis are primitive (all `n`).**  If `b` is any `ℤ`-basis of `ℤⁿ`
then each `b i` is a primitive vector.  The dual coordinate functional `b.coord i` is a
`ℤ`-linear map `ℤⁿ → ℤ` sending `b i` to `1`; representing it by its values on the
standard basis gives an explicit integer dual vector `w` with `w · (b i) = 1`, which is
exactly primitivity.  No dimension hypothesis is needed — this even resolves the `n = 1`
case, where `(−1)` is a one-element basis of `ℤ¹` and is indeed primitive. -/
theorem isPrimitive_of_mem_basis (b : Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    IsPrimitive (b i) := by
  classical
  -- The functional `b.coord i` equals dotting with `w j = b.coord i (eⱼ)`.
  have key : ∀ x : Fin n → ℤ,
      (b.coord i) x = ∑ j, x j * (b.coord i) (Pi.single j (1 : ℤ)) := by
    intro x
    conv_lhs => rw [← (Pi.basisFun ℤ (Fin n)).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.basisFun_repr, Pi.basisFun_apply, map_smul, smul_eq_mul]
  refine ⟨fun j => (b.coord i) (Pi.single j (1 : ℤ)), ?_⟩
  have hcoord : (b.coord i) (b i) = 1 := by
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  calc (fun j => (b.coord i) (Pi.single j (1 : ℤ))) ⬝ᵥ b i
      = ∑ j, (b i) j * (b.coord i) (Pi.single j (1 : ℤ)) := by
        simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = (b.coord i) (b i) := (key (b i)).symm
    _ = 1 := hcoord

/-! ### Unimodular completion for `n ≥ 2` -/

/-- **Unimodular completion (`n ≥ 2`), prescribed slot.**  Given a primitive vector `v`
and any index `i`, there is a `ℤ`-basis of `ℤⁿ` whose `i`-th member is exactly `v`.  The
completing basis is produced explicitly: transitivity (`exists_sl_mulVec_basis_of_isPrimitive`)
gives `U ∈ SLₙ(ℤ)` with `↑ₘU *ᵥ v = eᵢ`, and then `v` is the `i`-th column of `U⁻¹`, i.e.
the `i`-th member of `slColumnBasis U⁻¹`.

Taking `i` to be the first coordinate places `v` as the leading basis vector, matching the
parent `bezoutSL` construction which carries a coprime pair onto `e₁`. -/
theorem exists_basis_apply_eq_of_isPrimitive (hn : 1 < n) {v : Fin n → ℤ}
    (hv : IsPrimitive v) (i : Fin n) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ), b i = v := by
  obtain ⟨U, hU⟩ := exists_sl_mulVec_basis_of_isPrimitive hn hv i
  refine ⟨slColumnBasis U⁻¹, ?_⟩
  rw [slColumnBasis_apply, ← hU, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

/-- **A primitive vector extends to a `ℤ`-basis (`n ≥ 2`).**  Existence form of unimodular
completion: every primitive vector is a member of some `ℤ`-basis of `ℤⁿ`. -/
theorem exists_basis_mem_of_isPrimitive (hn : 1 < n) {v : Fin n → ℤ}
    (hv : IsPrimitive v) :
    ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n), b i = v := by
  obtain ⟨b, hb⟩ := exists_basis_apply_eq_of_isPrimitive hn hv ⟨0, by omega⟩
  exact ⟨b, ⟨0, by omega⟩, hb⟩

/-- **Primitive ⇔ member of a `ℤ`-basis (`n ≥ 2`).**  Combining unimodular completion
(forward) with `isPrimitive_of_mem_basis` (backward) pins down primitivity as *exactly*
the property of extending to a `ℤ`-basis of `ℤⁿ`: for `n ≥ 2` the primitive vectors are
precisely the vectors that occur as a member of some basis. -/
theorem isPrimitive_iff_mem_basis (hn : 1 < n) (v : Fin n → ℤ) :
    IsPrimitive v ↔ ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n), b i = v := by
  refine ⟨exists_basis_mem_of_isPrimitive hn, ?_⟩
  rintro ⟨b, i, rfl⟩
  exact isPrimitive_of_mem_basis b i

/-! ### Removing the dimension hypothesis: the characterization holds for **all** `n`

The `1 < n` hypothesis on the *forward* direction above comes only from the transitivity
theorem `exists_sl_mulVec_basis_of_isPrimitive`, which is genuinely false at `n = 1`
(the group `SL₁(ℤ)` is trivial, so `(1)` and `(−1)` lie in distinct orbits — see the
parent file's `not_forall_isPrimitive_sl_equiv_fin_one`).  But the *basis* characterization
is about **unimodular** completion (transition determinant `±1`, i.e. `GLₙ(ℤ)`), not the
`SL` orbit: at `n = 1` a primitive vector is `(±1)`, and `{(−1)}` is perfectly well a
`ℤ`-basis of `ℤ¹` even though `(−1)` is not an `SL₁` image of `(1)`.  Supplying that single
missing case (`Basis.unitsSMul` scales the standard basis by the unit `v 0 = ±1`) upgrades
the characterization to an **all-`n`** statement. -/

/-- **Unimodular completion at `n = 1`.**  A primitive vector `v : Fin 1 → ℤ` (so `v 0`
is a unit `±1`) is the sole member of a `ℤ`-basis of `ℤ¹`, namely the standard basis scaled
by the unit `v 0`.  This is the case the `SL`-based `exists_basis_apply_eq_of_isPrimitive`
cannot reach, because it needs a determinant-`+1` completion. -/
theorem exists_basis_apply_eq_of_isPrimitive_fin_one {v : Fin 1 → ℤ}
    (hv : IsPrimitive v) (i : Fin 1) :
    ∃ b : Basis (Fin 1) ℤ (Fin 1 → ℤ), b i = v := by
  obtain ⟨w, hw⟩ := hv
  have hdot : w ⬝ᵥ v = w 0 * v 0 := by simp [dotProduct]
  have hwv : w 0 * v 0 = 1 := by rw [← hdot]; exact hw
  have hvw : v 0 * w 0 = 1 := by rw [mul_comm]; exact hwv
  -- `v 0` is a unit `±1`; build it explicitly with inverse `w 0`.
  let u : ℤˣ := ⟨v 0, w 0, hvw, hwv⟩
  refine ⟨(Pi.basisFun ℤ (Fin 1)).unitsSMul (fun _ => u), ?_⟩
  have h0 : i = 0 := Subsingleton.elim _ _
  subst h0
  rw [Basis.unitsSMul_apply]
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simp only [Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, Units.smul_def,
    smul_eq_mul, mul_one]
  rfl

/-- **Unimodular completion, all `n`, prescribed slot.**  For every `n`, a primitive vector
`v` is the `i`-th member of some `ℤ`-basis of `ℤⁿ`.  For `n ≥ 2` this is the `SL`-based
`exists_basis_apply_eq_of_isPrimitive`; for `n = 1` it is the unit-scaling above; `n = 0`
has no index `i`. -/
theorem exists_basis_apply_eq_of_isPrimitive_all {v : Fin n → ℤ}
    (hv : IsPrimitive v) (i : Fin n) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ), b i = v := by
  match n, v, hv, i with
  | 0, _, _, i => exact i.elim0
  | 1, v, hv, i => exact exists_basis_apply_eq_of_isPrimitive_fin_one hv i
  | (_ + 2), v, hv, i => exact exists_basis_apply_eq_of_isPrimitive (by omega) hv i

/-- **A primitive vector extends to a `ℤ`-basis, all `n`.**  Existence form of unimodular
completion valid in every dimension.  (At `n = 0` there are no primitive vectors — the empty
dot product cannot equal `1` — so the statement is vacuously true.) -/
theorem exists_basis_mem_of_isPrimitive_all {v : Fin n → ℤ} (hv : IsPrimitive v) :
    ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n), b i = v := by
  match n, v, hv with
  | 0, v, hv =>
      obtain ⟨w, hw⟩ := hv
      simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty] at hw
      exact absurd hw zero_ne_one
  | (k + 1), v, hv =>
      obtain ⟨b, hb⟩ := exists_basis_apply_eq_of_isPrimitive_all hv (0 : Fin (k + 1))
      exact ⟨b, 0, hb⟩

/-- **Primitive ⇔ member of a `ℤ`-basis, in every dimension.**  The all-`n` upgrade of
`isPrimitive_iff_mem_basis`: with the `n = 1` case supplied, primitivity is *exactly* the
property of occurring as a member of some `ℤ`-basis of `ℤⁿ`, with no dimension hypothesis. -/
theorem isPrimitive_iff_mem_basis_all (v : Fin n → ℤ) :
    IsPrimitive v ↔ ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n), b i = v := by
  refine ⟨exists_basis_mem_of_isPrimitive_all, ?_⟩
  rintro ⟨b, i, rfl⟩
  exact isPrimitive_of_mem_basis b i


/-! ### Orientation-preserving (determinant `+1`) completion, and the sharp `n = 1` obstruction

The `n ≥ 2` completions built above are not merely `GLₙ(ℤ)` (transition determinant `±1`)
but genuinely `SLₙ(ℤ)` (determinant `+1`): the column basis of a unimodular matrix inherits
its determinant `+1`, so the completing basis is **orientation-preserving**.  This turns the
prose `SL`-versus-`GL` distinction of the parent file into a machine-checked statement.  The
distinction is sharp exactly at `n = 1`: there the primitive vector `(−1)` provably admits *no*
determinant-`+1` completion — its unique completion `{(−1)}` has determinant `−1`.  So the
orientation obstruction that keeps the `SL`-action from being transitive at `n = 1`
(`not_forall_isPrimitive_sl_equiv_fin_one`) is *precisely* the failure of orientation-preserving
completion, and it evaporates for every `n ≥ 2`. -/

/-- The determinant of the column basis of `A ∈ SLₙ(ℤ)`, read against the standard basis, is
`+1`.  Indeed `Basis.toMatrix` of `slColumnBasis A` is literally `↑ₘA` (its `(i,j)` entry is the
`i`-th coordinate of the `j`-th column of `A`), whose determinant is `1` by definition of
`SLₙ(ℤ)`. -/
@[simp]
theorem slColumnBasis_det (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    (Pi.basisFun ℤ (Fin n)).det ⇑(slColumnBasis A) = 1 := by
  rw [Basis.det_apply]
  have hmat : (Pi.basisFun ℤ (Fin n)).toMatrix ⇑(slColumnBasis A) = ↑ₘA := by
    ext i j
    rw [Basis.toMatrix_apply, Pi.basisFun_repr, slColumnBasis_apply]
    show ((↑ₘA) i) ⬝ᵥ (Pi.single j (1 : ℤ)) = ↑ₘA i j
    rw [dotProduct_single _ (1 : ℤ), mul_one]
  rw [hmat]
  exact Matrix.SpecialLinearGroup.det_coe A

/-- **Orientation-preserving unimodular completion (`n ≥ 2`, prescribed slot).**  A primitive
vector `v` is the `i`-th member of some `ℤ`-basis of `ℤⁿ` **whose determinant against the
standard basis is `+1`** — i.e. the completion can always be taken in `SLₙ(ℤ)`, not just
`GLₙ(ℤ)`.  Same construction as `exists_basis_apply_eq_of_isPrimitive`, now recording that the
completing basis `slColumnBasis U⁻¹` is orientation-preserving via `slColumnBasis_det`. -/
theorem exists_basis_apply_eq_of_isPrimitive_det_one (hn : 1 < n) {v : Fin n → ℤ}
    (hv : IsPrimitive v) (i : Fin n) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ),
      b i = v ∧ (Pi.basisFun ℤ (Fin n)).det ⇑b = 1 := by
  obtain ⟨U, hU⟩ := exists_sl_mulVec_basis_of_isPrimitive hn hv i
  refine ⟨slColumnBasis U⁻¹, ?_, slColumnBasis_det _⟩
  rw [slColumnBasis_apply, ← hU, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

/-- **Primitive ⇔ orientation-preserving completion (`n ≥ 2`).**  For `n ≥ 2` a vector is
primitive iff it occurs as a member of some `ℤ`-basis of determinant `+1`.  The extra
determinant datum costs nothing on the forward direction (the `SL`-completion already has it)
and is discarded on the backward direction (`isPrimitive_of_mem_basis` needs only membership).
So at `n ≥ 2` primitivity is *exactly* orientation-preserving completability, the same strength
as plain completability (`isPrimitive_iff_mem_basis`). -/
theorem isPrimitive_iff_orientation_completion (hn : 1 < n) (v : Fin n → ℤ) (i : Fin n) :
    IsPrimitive v ↔
      ∃ b : Basis (Fin n) ℤ (Fin n → ℤ),
        b i = v ∧ (Pi.basisFun ℤ (Fin n)).det ⇑b = 1 := by
  refine ⟨fun hv => exists_basis_apply_eq_of_isPrimitive_det_one hn hv i, ?_⟩
  rintro ⟨b, rfl, -⟩
  exact isPrimitive_of_mem_basis b i

/-- The determinant of any `ℤ`-basis of `ℤ¹`, against the standard basis, is just its single
entry `b 0 0` (the `1 × 1` determinant).  This is the computational heart of the `n = 1`
orientation obstruction. -/
theorem basis_det_fin_one (b : Basis (Fin 1) ℤ (Fin 1 → ℤ)) :
    (Pi.basisFun ℤ (Fin 1)).det ⇑b = b 0 0 := by
  rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply, Pi.basisFun_repr]

/-- **Sharp `n = 1` orientation dichotomy.**  A vector `v : Fin 1 → ℤ` admits a
determinant-`+1` completion iff `v 0 = 1`.  Forward: any completion `b` with `b 0 = v` has
determinant `b 0 0 = v 0`, forced to `1`.  Backward: when `v 0 = 1` the standard basis itself
is the (orientation-preserving) completion.  So at `n = 1` orientation-preserving completion is
*strictly* stronger than plain completion — every primitive `v` (i.e. `v 0 = ±1`) completes to
a basis, but only `v 0 = 1` completes with determinant `+1`. -/
theorem exists_det_one_completion_fin_one_iff (v : Fin 1 → ℤ) :
    (∃ b : Basis (Fin 1) ℤ (Fin 1 → ℤ),
        b 0 = v ∧ (Pi.basisFun ℤ (Fin 1)).det ⇑b = 1) ↔ v 0 = 1 := by
  constructor
  · rintro ⟨b, hb, hdet⟩
    rw [basis_det_fin_one, hb] at hdet
    exact hdet
  · intro hv0
    refine ⟨Pi.basisFun ℤ (Fin 1), ?_, Basis.det_self _⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    rw [Pi.basisFun_apply, Pi.single_eq_same]
    exact hv0.symm

/-- **The concrete orientation obstruction at `n = 1`.**  The primitive vector `(−1) : Fin 1 → ℤ`
extends to a `ℤ`-basis (namely `{(−1)}`, via `exists_basis_apply_eq_of_isPrimitive_fin_one`) but
to **no** basis of determinant `+1`.  This is the exact `n = 1` witness separating
orientation-preserving completion from plain completion, dual to the parent's
`not_forall_isPrimitive_sl_equiv_fin_one`. -/
theorem no_det_one_completion_neg_fin_one :
    ¬ ∃ b : Basis (Fin 1) ℤ (Fin 1 → ℤ),
        b 0 = (fun _ => -1) ∧ (Pi.basisFun ℤ (Fin 1)).det ⇑b = 1 := by
  rw [exists_det_one_completion_fin_one_iff]
  norm_num

/-! ### Module-theoretic form: a primitive vector spans a direct summand

The basis-membership characterization `isPrimitive_iff_mem_basis_all` is the
*coordinate* form of unimodular completion.  Its coordinate-free shadow is the
statement that the cyclic submodule `ℤ · v` is a **direct summand** of `ℤⁿ`: there
is a complementary submodule `K` with `ℤⁿ = ℤ·v ⊕ K`.  This is the classical
"primitive = saturated/pure = direct summand" theorem.  Unlike basis membership it
hands back a *canonical* complement: the kernel of the dual functional `x ↦ w · x`
supplied by primitivity (`w · v = 1`), giving the explicit internal direct sum
`ℤⁿ = ℤ·v ⊕ ker(w · –)`.  Everything stays `propext`/`Classical.choice`/`Quot.sound`-only. -/

/-- **Primitivity as a linear retraction.**  `v` is primitive iff it admits a
`ℤ`-linear functional `f : ℤⁿ → ℤ` with `f v = 1` — i.e. the inclusion
`ℤ → ℤⁿ, c ↦ c • v` has a `ℤ`-linear left inverse.  This is the coordinate-free
reading of the dot-product dual `w · v = 1`: the Bézout covector `w` becomes the
functional `x ↦ w · x`, and conversely a functional is recovered from its values on
the standard basis (`f x = ∑ⱼ xⱼ · f eⱼ`, the same evaluation used in
`isPrimitive_of_mem_basis`). -/
theorem isPrimitive_iff_exists_dual_functional (v : Fin n → ℤ) :
    IsPrimitive v ↔ ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, f v = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨{ toFun := fun x => w ⬝ᵥ x
              map_add' := fun x y => by
                simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c x => by
                simp only [RingHom.id_apply, smul_eq_mul, dotProduct, Pi.smul_apply,
                  Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring }, hw⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun j => f (Pi.single j (1 : ℤ)), ?_⟩
    have key : ∀ x : Fin n → ℤ, f x = ∑ j, x j * f (Pi.single j (1 : ℤ)) := by
      intro x
      conv_lhs => rw [← (Pi.basisFun ℤ (Fin n)).sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.basisFun_repr, Pi.basisFun_apply, map_smul, smul_eq_mul]
    calc (fun j => f (Pi.single j (1 : ℤ))) ⬝ᵥ v
        = ∑ j, v j * f (Pi.single j (1 : ℤ)) := by
          simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = f v := (key v).symm
      _ = 1 := hf

/-- **Canonical splitting from a dual functional.**  If a `ℤ`-linear functional `f`
sends `v` to `1`, then `ℤⁿ` is the internal direct sum of the line `ℤ · v` and the
hyperplane `ker f`: `IsCompl (ℤ · v) (ker f)`.  Disjointness: an element `c • v` of
the kernel has `0 = f (c • v) = c`, so it vanishes.  Codisjointness: `x` splits as
`(f x) • v + (x − (f x) • v)`, the first term on the line and the second in the
kernel (`f` of it is `f x − f x = 0`).  The idempotent `x ↦ (f x) • v` is the
projection onto the line along the kernel. -/
theorem isCompl_span_singleton_ker_of_apply_eq_one {v : Fin n → ℤ}
    {f : (Fin n → ℤ) →ₗ[ℤ] ℤ} (hf : f v = 1) :
    IsCompl (Submodule.span ℤ ({v} : Set (Fin n → ℤ))) (LinearMap.ker f) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hxk
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [LinearMap.mem_ker, map_smul, hf, smul_eq_mul, mul_one] at hxk
    rw [hxk, zero_smul]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_sup]
    refine ⟨f x • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
      x - f x • v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, hf, smul_eq_mul, mul_one, sub_self]

/-- **A primitive vector generates a direct summand (canonical complement).**  For
primitive `v` there is a dual functional `f` with `f v = 1` for which
`ℤⁿ = ℤ·v ⊕ ker f`.  This records the completing decomposition *together with* the
functional that produces it — the canonical, basis-free unimodular completion. -/
theorem IsPrimitive.isCompl_span_singleton_ker {v : Fin n → ℤ} (hv : IsPrimitive v) :
    ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ,
      f v = 1 ∧ IsCompl (Submodule.span ℤ ({v} : Set (Fin n → ℤ))) (LinearMap.ker f) := by
  obtain ⟨f, hf⟩ := (isPrimitive_iff_exists_dual_functional v).mp hv
  exact ⟨f, hf, isCompl_span_singleton_ker_of_apply_eq_one hf⟩

/-- **A primitive vector spans a direct summand (existence form).**  `ℤ·v` is a
direct summand of `ℤⁿ`: some complementary submodule `K` satisfies
`IsCompl (ℤ·v) K`.  This is the module-theoretic essence of unimodular completion,
complementary to the basis-membership form `isPrimitive_iff_mem_basis_all`. -/
theorem IsPrimitive.isCompl_span_singleton {v : Fin n → ℤ} (hv : IsPrimitive v) :
    ∃ K : Submodule ℤ (Fin n → ℤ),
      IsCompl (Submodule.span ℤ ({v} : Set (Fin n → ℤ))) K := by
  obtain ⟨f, _, hcompl⟩ := hv.isCompl_span_singleton_ker
  exact ⟨LinearMap.ker f, hcompl⟩

/-- **Converse: a complemented line has a primitive generator (`v ≠ 0`).**  If the
line `ℤ · v` is a direct summand of `ℤⁿ` and `v ≠ 0`, then `v` is primitive.  The
complementary projection `ℤⁿ ↠ ℤ·v` composed with the coordinate isomorphism
`ℤ·v ≃ ℤ` — available because `ℤⁿ` is torsion-free and `v ≠ 0` — is a functional
sending `v` to `1`, so `isPrimitive_iff_exists_dual_functional` closes it.  The
hypothesis `v ≠ 0` is essential: at `v = 0` the line is `⊥`, trivially complemented
by `⊤`, yet `0` is not primitive. -/
theorem isPrimitive_of_isCompl_span_singleton {v : Fin n → ℤ} (hv0 : v ≠ 0)
    {K : Submodule ℤ (Fin n → ℤ)}
    (h : IsCompl (Submodule.span ℤ ({v} : Set (Fin n → ℤ))) K) :
    IsPrimitive v := by
  rw [isPrimitive_iff_exists_dual_functional]
  have hv : v ∈ Submodule.span ℤ ({v} : Set (Fin n → ℤ)) :=
    Submodule.mem_span_singleton_self v
  refine ⟨(LinearEquiv.toSpanNonzeroSingleton ℤ (Fin n → ℤ) v hv0).symm.toLinearMap.comp
      ((Submodule.span ℤ ({v} : Set (Fin n → ℤ))).linearProjOfIsCompl K h), ?_⟩
  have hproj :
      (Submodule.span ℤ ({v} : Set (Fin n → ℤ))).linearProjOfIsCompl K h v = ⟨v, hv⟩ :=
    Submodule.linearProjOfIsCompl_apply_left h ⟨v, hv⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hproj, LinearEquiv.symm_apply_eq,
    LinearEquiv.toSpanNonzeroSingleton_one]

/-- **Primitive ⇔ its line is a direct summand (`v ≠ 0`).**  For a nonzero integer
vector `v`, primitivity is *exactly* the property that the cyclic submodule `ℤ · v`
splits off as a direct summand of `ℤⁿ`.  This is the coordinate-free counterpart of
the basis-membership characterization `isPrimitive_iff_mem_basis_all`, packaged as a
clean equivalence once the degenerate `v = 0` case (never primitive, always
`⊥`-complemented) is excluded by hypothesis. -/
theorem isPrimitive_iff_isCompl_span_singleton {v : Fin n → ℤ} (hv0 : v ≠ 0) :
    IsPrimitive v ↔
      ∃ K : Submodule ℤ (Fin n → ℤ),
        IsCompl (Submodule.span ℤ ({v} : Set (Fin n → ℤ))) K := by
  refine ⟨fun hv => hv.isCompl_span_singleton, ?_⟩
  rintro ⟨K, hK⟩
  exact isPrimitive_of_isCompl_span_singleton hv0 hK

/-! ### Internal form: a primitive vector spans a **saturated** (pure) line

The basis-membership and direct-summand characterizations are both *external*: each
produces an auxiliary object (a completing basis, a complementary submodule) witnessing
the completion.  The third classical face of primitivity is purely *internal* — a test on
the line `ℤ · v` alone, referencing no auxiliary datum:

> `ℤ · v` is **saturated** (pure): whenever a nonzero scalar multiple `c • x` lies on the
> line, `x` already lies on the line.

Equivalently the quotient `ℤⁿ / (ℤ·v)` is torsion-free.  This is the working textbook
*definition* of a primitive vector in lattice/number theory.  It sits below the
direct-summand form — over a PID a saturated finite-rank submodule *is* a direct summand,
but that structure theorem is not needed here: both directions are elementary.  The
forward direction is the dual functional again (`f (c • x) = c • f x` cancels `c`); the
converse (for `v ≠ 0`) feeds the gcd criterion `isPrimitive_iff_forall_isUnit_of_dvd`,
using that any common divisor `d` of the entries yields `x = v / d` with `d • x = v` on
the line, so saturation forces `d` to be a unit.  Everything stays
`propext`/`Classical.choice`/`Quot.sound`-only. -/

/-- The line `ℤ · v` is **saturated** (pure): a nonzero scalar multiple `c • x` on the
line forces `x` onto the line.  This is the internal, complement-free criterion; it says
exactly that the quotient `ℤⁿ / (ℤ·v)` has no torsion. -/
def IsSaturatedLine (v : Fin n → ℤ) : Prop :=
  ∀ (c : ℤ), c ≠ 0 → ∀ x : Fin n → ℤ,
    c • x ∈ Submodule.span ℤ ({v} : Set (Fin n → ℤ)) →
      x ∈ Submodule.span ℤ ({v} : Set (Fin n → ℤ))

/-- **A primitive vector spans a saturated line (all `n`).**  If `v` is primitive and
`c • x = k • v` with `c ≠ 0`, apply the dual functional `f` (`f v = 1`) to get
`c · f x = k`, hence `c • (f x • v) = c • x`; cancelling `c` in the torsion-free module
`ℤⁿ` gives `x = f x • v`, so `x` lies on the line.  No `v ≠ 0` hypothesis is needed. -/
theorem IsPrimitive.isSaturatedLine {v : Fin n → ℤ} (hv : IsPrimitive v) :
    IsSaturatedLine v := by
  obtain ⟨f, hf⟩ := (isPrimitive_iff_exists_dual_functional v).mp hv
  intro c hc x hx
  rw [Submodule.mem_span_singleton] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨f x, ?_⟩
  have hkf : k = c * f x := by
    have h1 := congrArg f hk
    rw [map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_one] at h1
    exact h1
  have hcx : c • (f x • v) = c • x := by
    rw [← SemigroupAction.mul_smul, ← hkf]; exact hk
  exact smul_right_injective (Fin n → ℤ) hc hcx

/-- **Converse: a saturated line has a primitive generator (`v ≠ 0`).**  If `ℤ · v` is
saturated and `v ≠ 0`, then `v` is primitive.  Via the gcd criterion it suffices to show
every common divisor `d` of the entries is a unit.  Such a `d` is nonzero (else `v = 0`),
and `x := (fun i => vᵢ / d)` satisfies `d • x = v`, so `d • x` lies on the line;
saturation hands back `x = k • v`, whence `v = d • x = (d·k) • v` and, cancelling the
nonzero `v`, `d · k = 1`. -/
theorem isPrimitive_of_isSaturatedLine {v : Fin n → ℤ} (hv0 : v ≠ 0)
    (hsat : IsSaturatedLine v) : IsPrimitive v := by
  rw [isPrimitive_iff_forall_isUnit_of_dvd]
  intro d hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    apply hv0
    funext i
    simpa using zero_dvd_iff.mp (hd i)
  set x : Fin n → ℤ := fun i => v i / d with hx
  have hdx : d • x = v := by
    funext i
    simp only [hx, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hd i)
  have hmem : d • x ∈ Submodule.span ℤ ({v} : Set (Fin n → ℤ)) := by
    rw [hdx]; exact Submodule.mem_span_singleton_self v
  have hxmem := hsat d hd0 x hmem
  rw [Submodule.mem_span_singleton] at hxmem
  obtain ⟨k, hk⟩ := hxmem
  have hdk : (d * k) • v = (1 : ℤ) • v := by
    rw [SemigroupAction.mul_smul, hk, hdx, one_smul]
  have hone : d * k = 1 := smul_left_injective ℤ hv0 hdk
  exact ⟨Units.mkOfMulEqOne d k hone, rfl⟩

/-- **Primitive ⇔ its line is saturated (`v ≠ 0`).**  For nonzero `v`, primitivity is
*exactly* saturation of the cyclic line `ℤ · v` — the internal, complement-free member of
the equivalence triad, alongside basis membership (`isPrimitive_iff_mem_basis_all`) and
the direct-summand form (`isPrimitive_iff_isCompl_span_singleton`).  As with the
direct-summand form the `v = 0` case is excluded by hypothesis: `ℤ · 0 = ⊥` is vacuously
saturated yet `0` is never primitive. -/
theorem isPrimitive_iff_isSaturatedLine {v : Fin n → ℤ} (hv0 : v ≠ 0) :
    IsPrimitive v ↔ IsSaturatedLine v :=
  ⟨fun hv => hv.isSaturatedLine, isPrimitive_of_isSaturatedLine hv0⟩

/-! ### Canonical form: the quotient `ℤⁿ / (ℤ·v)` is torsion-free

`IsSaturatedLine v` is our hand-rolled statement that `ℤ·v` is pure.  Mathlib already
has the canonical name for "the quotient module has no torsion": the typeclass
`NoZeroSMulDivisors ℤ (ℤⁿ ⧸ ℤ·v)`, whose sole field says `c • x̄ = 0 → c = 0 ∨ x̄ = 0`.
Reading `x̄ = 0` back through `Submodule.Quotient.mk_eq_zero` as `x ∈ ℤ·v` turns this
typeclass into exactly saturation, so primitivity of a nonzero `v` is *precisely* the
statement that `ℤⁿ / (ℤ·v)` is torsion-free.  This is the theorem that plugs the whole
primitivity triad into Mathlib's torsion-free API (e.g. over the PID `ℤ`, the quotient
is then finite free of rank `n − 1`).  Everything stays `propext`/`Classical.choice`/
`Quot.sound`-only. -/

/-- **Primitive ⇔ the quotient line is torsion-free (`v ≠ 0`).**  For nonzero `v`,
primitivity of `v` is exactly the statement that `ℤⁿ / (ℤ·v)` carries no nonzero
torsion, i.e. `NoZeroSMulDivisors ℤ (ℤⁿ ⧸ ℤ·v)`.  This is the canonical Mathlib
reformulation of `isPrimitive_iff_isSaturatedLine`: the quotient map sends
`c • x = 0` to `c • x ∈ ℤ·v`, and `x̄ = 0` to `x ∈ ℤ·v`, converting the typeclass field
into the saturation criterion verbatim.  As with the saturation and direct-summand
forms, the degenerate `v = 0` case is excluded: `ℤⁿ / ⊥ ≅ ℤⁿ` is torsion-free yet `0`
is never primitive. -/
theorem isPrimitive_iff_noZeroSMulDivisors_quotient {v : Fin n → ℤ} (hv0 : v ≠ 0) :
    IsPrimitive v ↔
      NoZeroSMulDivisors ℤ
        ((Fin n → ℤ) ⧸ Submodule.span ℤ ({v} : Set (Fin n → ℤ))) := by
  set N : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ ({v} : Set (Fin n → ℤ)) with hN
  rw [isPrimitive_iff_isSaturatedLine hv0]
  constructor
  · intro hsat
    constructor
    intro c y h
    rcases eq_or_ne c 0 with hc | hc
    · exact Or.inl hc
    · refine Or.inr ?_
      obtain ⟨x, rfl⟩ := N.mkQ_surjective y
      have hcx : c • x ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul,
          Submodule.mkQ_apply]
        exact h
      have hx := hsat c hc x hcx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
  · intro hnz c hc x hx
    have h0 : c • (N.mkQ x) = 0 := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
    rcases hnz.eq_zero_or_eq_zero_of_smul_eq_zero h0 with hc0 | hx0
    · exact absurd hc0 hc
    · rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx0

/-! ### Rank form: the quotient `ℤⁿ / (ℤ·v)` is free of rank `n − 1`

The torsion-free characterization `isPrimitive_iff_noZeroSMulDivisors_quotient` plugs the
whole primitivity triad into Mathlib's structure theory of finitely generated modules over
the PID `ℤ`.  Two consequences complete the unimodular-completion story numerically:

* **Rank.** For *any* nonzero `v`, `finrank ℤ (ℤⁿ / ℤ·v) = n − 1`.  This needs no
  primitivity: the line `ℤ·v` is free of rank `1` (`v ≠ 0`), and rank-nullity over the
  domain `ℤ` (`Submodule.finrank_quotient_add_finrank`, available since `ℤ` is an
  `IsDomain`, hence `HasRankNullity`) makes rank additive across the short exact sequence
  `0 → ℤ·v → ℤⁿ → ℤⁿ/ℤ·v → 0`.
* **Freeness.** For *primitive* `v` the quotient is moreover **free**: it is finitely
  generated and — by the torsion-free criterion — has `NoZeroSMulDivisors ℤ`, so
  `Module.free_of_finite_type_torsion_free'` (the PID structure theorem) applies.  This is
  exactly where primitivity is used; for a *non*-primitive nonzero `v` the quotient still
  has `finrank = n − 1` but carries torsion and is not free.

Combining them, `ℤⁿ / (ℤ·v) ≃ₗ ℤ^(n-1)` for primitive `v` — the coordinate-free rank
statement of unimodular completion, dual to the explicit completing basis
`isPrimitive_iff_mem_basis_all`.  Everything stays `propext`/`Classical.choice`/
`Quot.sound`-only. -/

/-- **Rank of the quotient line (`v ≠ 0`).**  For any nonzero `v`, the quotient
`ℤⁿ / (ℤ·v)` has `finrank` equal to `n − 1`.  The line `ℤ·v` is free of rank `1` (via
`LinearEquiv.toSpanNonzeroSingleton`), and rank-nullity over the domain `ℤ`
(`Submodule.finrank_quotient_add_finrank`) makes rank additive, so
`finrank (ℤⁿ/ℤ·v) + 1 = n`.  No primitivity is required — `finrank` is insensitive to the
torsion that a non-primitive `v` would introduce. -/
theorem finrank_quotient_span_singleton {v : Fin n → ℤ} (hv0 : v ≠ 0) :
    finrank ℤ ((Fin n → ℤ) ⧸ Submodule.span ℤ ({v} : Set (Fin n → ℤ))) = n - 1 := by
  have hrankN : finrank ℤ (Submodule.span ℤ ({v} : Set (Fin n → ℤ))) = 1 := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.toSpanNonzeroSingleton ℤ (Fin n → ℤ) v hv0),
      finrank_self]
  have hadd := Submodule.finrank_quotient_add_finrank
      (R := ℤ) (M := Fin n → ℤ) (Submodule.span ℤ ({v} : Set (Fin n → ℤ)))
  rw [hrankN, Module.finrank_fin_fun] at hadd
  omega

/-- **A primitive vector's quotient is free.**  For primitive `v`, `ℤⁿ / (ℤ·v)` is a free
`ℤ`-module.  It is finitely generated (a quotient of the finite free `ℤⁿ`) and torsion-free
(`isPrimitive_iff_noZeroSMulDivisors_quotient`), so the PID structure theorem
`Module.free_of_finite_type_torsion_free'` — fired here as an instance — makes it free.
This is the single place primitivity is essential: a non-primitive nonzero `v` gives a
quotient with torsion, which is not free. -/
theorem IsPrimitive.free_quotient {v : Fin n → ℤ} (hv : IsPrimitive v) :
    Module.Free ℤ ((Fin n → ℤ) ⧸ Submodule.span ℤ ({v} : Set (Fin n → ℤ))) := by
  have hnz : NoZeroSMulDivisors ℤ
      ((Fin n → ℤ) ⧸ Submodule.span ℤ ({v} : Set (Fin n → ℤ))) :=
    (isPrimitive_iff_noZeroSMulDivisors_quotient hv.ne_zero).mp hv
  infer_instance

/-- **Unimodular completion, rank form.**  For primitive `v`, the quotient `ℤⁿ / (ℤ·v)` is
`ℤ`-linearly isomorphic to `ℤ^(n-1)`.  Combining freeness (`IsPrimitive.free_quotient`) with
the rank count (`finrank_quotient_span_singleton`), the quotient is a free `ℤ`-module of
`finrank n − 1`, hence admits a basis indexed by `Fin (n-1)` (`Module.finBasisOfFinrankEq`)
whose coordinate isomorphism `Basis.equivFun` is the required equivalence.  This is the
coordinate-free numerical face of unimodular completion: a primitive vector is precisely one
whose quotient line is a clean rank-`(n-1)` free complement. -/
theorem IsPrimitive.quotientEquiv_fin {v : Fin n → ℤ} (hv : IsPrimitive v) :
    Nonempty (((Fin n → ℤ) ⧸ Submodule.span ℤ ({v} : Set (Fin n → ℤ)))
      ≃ₗ[ℤ] (Fin (n - 1) → ℤ)) := by
  have hfree := hv.free_quotient
  have hrank : finrank ℤ ((Fin n → ℤ) ⧸ Submodule.span ℤ ({v} : Set (Fin n → ℤ))) = n - 1 :=
    finrank_quotient_span_singleton hv.ne_zero
  exact ⟨(Module.finBasisOfFinrankEq ℤ _ hrank).equivFun⟩

/-! ### Sharp boundary: the exact torsion of `ℤⁿ / (ℤ·v)` for a **non-primitive** `v`

`isPrimitive_iff_noZeroSMulDivisors_quotient` says `ℤⁿ / (ℤ·v)` is torsion-free
*exactly* when `v` is primitive.  This section makes the failing (non-primitive) case
quantitative.  For an arbitrary nonzero `v` write `d := gcd(v₁,…,vₙ)` for its **content**
and `p := (vᵢ / d)ᵢ` for its **primitive part**.  Then:

* `p` is primitive (`isPrimitive_primitivePart`) and `v = d • p`
  (`content_smul_primitivePart`);
* the class `[p]` in the quotient has *exact order* `d`:
  `c • p ∈ ℤ·v  ↔  d ∣ c` (`smul_primitivePart_mem_span_iff_content_dvd`);
* consequently `p` already lies on the line `ℤ·v` iff `v` is primitive
  (`primitivePart_mem_span_iff_isPrimitive`), and for non-primitive `v` the class
  `[p]` is the explicit nonzero `d`-torsion element (`exists_torsion_of_not_isPrimitive`)
  whose existence `isPrimitive_iff_noZeroSMulDivisors_quotient` only asserted.

So the torsion of `ℤⁿ / (ℤ·v)` is a cyclic `ℤ/d` generated by the primitive part,
degenerating to `0` precisely at `d = 1` (primitive `v`) — the sharp boundary of the
torsion-free characterization.  Everything stays `propext`/`Classical.choice`/
`Quot.sound`-only. -/

/-- **The primitive part of a nonzero vector is primitive.**  Dividing out the content
`d = gcd(v₁,…,vₙ)` yields `p = (vᵢ/d)ᵢ` with `gcd(p) = 1`.  Directly via the gcd
criterion `isPrimitive_iff_forall_isUnit_of_dvd`: a common divisor `e` of the `p`-entries
makes `d·e` a common divisor of the `v`-entries, hence `d·e ∣ gcd(v) = d`; cancelling the
nonzero `d` forces `e` to be a unit. -/
theorem isPrimitive_primitivePart {v : Fin n → ℤ} (hv0 : v ≠ 0) :
    IsPrimitive (fun i => v i / Finset.univ.gcd v) := by
  set d := Finset.univ.gcd v with hd
  have hd0 : d ≠ 0 := fun h => hv0 (funext fun i =>
    (Finset.gcd_eq_zero_iff.mp h) i (Finset.mem_univ i))
  have hdvd : ∀ i, d ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  rw [isPrimitive_iff_forall_isUnit_of_dvd]
  intro e he
  have hde : ∀ i, d * e ∣ v i := by
    intro i
    obtain ⟨k, hk⟩ := he i
    refine ⟨k, ?_⟩
    have hvi : d * (v i / d) = v i := Int.mul_ediv_cancel' (hdvd i)
    rw [← hvi, hk]; ring
  have hdd : d * e ∣ d := by
    have hh := Finset.dvd_gcd (s := (Finset.univ : Finset (Fin n))) (f := v) (a := d * e)
      (fun i _ => hde i)
    rwa [← hd] at hh
  obtain ⟨k, hk⟩ := hdd
  have hek : e * k = 1 := by
    have hmul : d * (e * k) = d * 1 := by rw [mul_one, ← mul_assoc]; exact hk.symm
    exact mul_left_cancel₀ hd0 hmul
  exact ⟨Units.mkOfMulEqOne e k hek, rfl⟩

/-- **A vector is its content times its primitive part.**  `d • p = v` with
`d = gcd(v₁,…,vₙ)` and `p = (vᵢ/d)ᵢ`, entrywise from `d ∣ vᵢ` (`Int.mul_ediv_cancel'`).
Holds unconditionally, including the degenerate `v = 0` (`d = 0`, `0 • p = 0`). -/
theorem content_smul_primitivePart {v : Fin n → ℤ} :
    (Finset.univ.gcd v : ℤ) • (fun i => v i / Finset.univ.gcd v) = v := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))

/-- **The primitive part has exact order the content in the quotient.**  For nonzero `v`
with content `d`, a scalar multiple `c • p` of the primitive part lands on the line `ℤ·v`
iff `d ∣ c`.  Forward: `c • p = k • v = (k·d) • p` and, cancelling the nonzero `p`
(`smul_left_injective`, valid since `p` is primitive hence nonzero), `c = k·d`.  Backward:
`d ∣ c` gives `c • p = m • (d • p) = m • v`.  This says exactly that `[p]` is a torsion
element of `ℤⁿ/(ℤ·v)` of additive order `d`. -/
theorem smul_primitivePart_mem_span_iff_content_dvd {v : Fin n → ℤ} (hv0 : v ≠ 0)
    (c : ℤ) :
    c • (fun i => v i / Finset.univ.gcd v)
        ∈ Submodule.span ℤ ({v} : Set (Fin n → ℤ))
      ↔ Finset.univ.gcd v ∣ c := by
  set d := Finset.univ.gcd v with hd
  set p : Fin n → ℤ := fun i => v i / d with hp
  have hprim : IsPrimitive p := isPrimitive_primitivePart hv0
  have hp0 : p ≠ 0 := hprim.ne_zero
  have hvdp : v = d • p := (content_smul_primitivePart).symm
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    rw [hvdp, smul_smul] at hk
    have hc : k * d = c := smul_left_injective ℤ hp0 hk
    exact ⟨k, by rw [← hc]; ring⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [hvdp, smul_smul, mul_comm]

/-- **The primitive part lies on the line iff `v` is primitive.**  Specialising the
order statement at `c = 1`: `p ∈ ℤ·v ↔ d ∣ 1 ↔ gcd(v)` is a unit `↔ v` primitive.  For
primitive `v` (`d = 1`) the primitive part *is* `v` and trivially on the line; for
non-primitive `v` it is a genuinely new lattice point of the quotient. -/
theorem primitivePart_mem_span_iff_isPrimitive {v : Fin n → ℤ} (hv0 : v ≠ 0) :
    (fun i => v i / Finset.univ.gcd v) ∈ Submodule.span ℤ ({v} : Set (Fin n → ℤ))
      ↔ IsPrimitive v := by
  have h := smul_primitivePart_mem_span_iff_content_dvd hv0 1
  rw [one_smul] at h
  rw [h, isPrimitive_iff_forall_isUnit_of_dvd]
  constructor
  · intro hg1 e he
    exact isUnit_of_dvd_one
      ((Finset.dvd_gcd (s := (Finset.univ : Finset (Fin n))) (fun i _ => he i)).trans hg1)
  · intro hforall
    exact (hforall _ (fun i => Finset.gcd_dvd (Finset.mem_univ i))).dvd

/-- **Explicit torsion witness for a non-primitive vector.**  If nonzero `v` is *not*
primitive then the class of its primitive part `[p] ∈ ℤⁿ/(ℤ·v)` is a **nonzero** element
**killed by the content** `d`: `d • [p] = 0` yet `[p] ≠ 0`.  This is the concrete torsion
element whose mere existence is what `isPrimitive_iff_noZeroSMulDivisors_quotient` records
as the failure of `NoZeroSMulDivisors`; here it is produced by name.  `d • [p] = 0` because
`d • p = v ∈ ℤ·v`; `[p] ≠ 0` because `p ∉ ℤ·v` exactly when `v` is non-primitive. -/
theorem exists_torsion_of_not_isPrimitive {v : Fin n → ℤ} (hv0 : v ≠ 0)
    (hnp : ¬ IsPrimitive v) :
    (Finset.univ.gcd v) •
        ((Submodule.span ℤ ({v} : Set (Fin n → ℤ))).mkQ
          (fun i => v i / Finset.univ.gcd v)) = 0
      ∧ (Submodule.span ℤ ({v} : Set (Fin n → ℤ))).mkQ (fun i => v i / Finset.univ.gcd v)
          ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      content_smul_primitivePart]
    exact Submodule.mem_span_singleton_self v
  · rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero,
      primitivePart_mem_span_iff_isPrimitive hv0]
    exact hnp

/-! ### Capstone: the complete isomorphism type `ℤⁿ / (ℤ·v) ≃ ℤ/d × ℤ^(n-1)`

The rank form (`IsPrimitive.quotientEquiv_fin`) computed the quotient for **primitive**
`v` and the torsion boundary (`exists_torsion_of_not_isPrimitive`) exhibited the failing
torsion for **non-primitive** `v`.  This section unifies them into the full invariant-factor
decomposition of the quotient by an **arbitrary** nonzero `v`.  Writing `v = d • p` with
`d = gcd(v)` its content and `p` its primitive part:

`ℤⁿ / (ℤ·v)  ≃ₗ  (ℤ / dℤ) × ℤ^(n-1).`

This is the Smith-normal-form answer for a rank-`1` sublattice: a single invariant factor
`d` (the content) times a free rank-`(n-1)` part.  It specialises to both earlier results —
`d = 1` (primitive) kills the `ℤ/dℤ` factor and recovers `ℤ^(n-1)`, while the torsion of the
quotient is exactly the cyclic `ℤ/dℤ` factor.

**Construction.**  Let `f : ℤⁿ → ℤ` be the dual functional with `f p = 1` (primitivity),
so `ℤⁿ = ℤ·p ⊕ ker f` (`isCompl_span_singleton_ker_of_apply_eq_one`).  The explicit map
`φ : ℤⁿ → (ℤ/dℤ) × ker f`, `x ↦ ([f x], x − (f x)·p)`, is `ℤ`-linear, **surjective**
(lift the two coordinates independently along the splitting), and has **kernel exactly
`ℤ·v`**: `x ∈ ker φ ⟺ x = (f x)·p ∧ d ∣ f x ⟺ x ∈ ℤ·(d·p) = ℤ·v`.  The first isomorphism
theorem (`LinearMap.quotKerEquivOfSurjective`) then gives `ℤⁿ/(ℤ·v) ≃ (ℤ/dℤ) × ker f`, and
`ker f ≃ ℤⁿ/(ℤ·p) ≃ ℤ^(n-1)` via the complement equivalence and the primitive rank form.
Everything stays `propext`/`Classical.choice`/`Quot.sound`-only. -/

/-- **Structure theorem for the quotient by a scaled primitive line.**  For a nonzero
scalar `d` and a primitive `p`, the quotient of `ℤⁿ` by the line `ℤ·(d·p)` is `ℤ`-linearly
isomorphic to `(ℤ / dℤ) × ℤ^(n-1)`.  The torsion factor `ℤ/dℤ` records the index `d` of
`ℤ·(d·p)` inside the saturation `ℤ·p`, and the free factor `ℤ^(n-1)` is the primitive
quotient `ℤⁿ/(ℤ·p)`.  Proof by the explicit first-isomorphism map `x ↦ ([f x], x−(f x)·p)`
for the Bézout dual functional `f` (`f p = 1`); its kernel is exactly `ℤ·(d·p)` and it is
surjective, and `ker f ≃ ℤ^(n-1)` by the complement/rank form. -/
theorem quotient_smul_primitive_equiv_prod {d : ℤ} (hd0 : d ≠ 0) {p : Fin n → ℤ}
    (hprim : IsPrimitive p) :
    Nonempty (((Fin n → ℤ) ⧸ Submodule.span ℤ ({d • p} : Set (Fin n → ℤ)))
      ≃ₗ[ℤ] (ℤ ⧸ Submodule.span ℤ ({d} : Set ℤ)) × (Fin (n - 1) → ℤ)) := by
  classical
  obtain ⟨f, hf⟩ := (isPrimitive_iff_exists_dual_functional p).mp hprim
  have hcompl : IsCompl (Submodule.span ℤ ({p} : Set (Fin n → ℤ))) (LinearMap.ker f) :=
    isCompl_span_singleton_ker_of_apply_eq_one hf
  have hfdp : f (d • p) = d := by rw [map_smul, hf, smul_eq_mul, mul_one]
  set Sd : Submodule ℤ ℤ := Submodule.span ℤ ({d} : Set ℤ) with hSd
  set φ₁ : (Fin n → ℤ) →ₗ[ℤ] ℤ ⧸ Sd := Sd.mkQ.comp f with hφ₁
  set g : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.id - LinearMap.smulRight f p with hg
  have hgapp : ∀ x, g x = x - f x • p := fun x => by
    rw [hg]; simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
  have hgker : ∀ x, g x ∈ LinearMap.ker f := fun x => by
    rw [LinearMap.mem_ker, hgapp, map_sub, map_smul, hf, smul_eq_mul, mul_one, sub_self]
  set φ₂ : (Fin n → ℤ) →ₗ[ℤ] LinearMap.ker f := LinearMap.codRestrict _ g hgker with hφ₂
  have hφ₂app : ∀ x, ((φ₂ x : Fin n → ℤ)) = x - f x • p := fun x => by
    rw [hφ₂, LinearMap.codRestrict_apply]; exact hgapp x
  set φ : (Fin n → ℤ) →ₗ[ℤ] (ℤ ⧸ Sd) × (LinearMap.ker f) := LinearMap.prod φ₁ φ₂ with hφ
  have hφ₁x : ∀ x, φ₁ x = Sd.mkQ (f x) := fun x => by rw [hφ₁]; rfl
  have hφx : ∀ x, φ x = (φ₁ x, φ₂ x) := fun x => by rw [hφ]; rfl
  -- kernel of φ is exactly the line ℤ·(d·p)
  have hker : LinearMap.ker φ = Submodule.span ℤ ({d • p} : Set (Fin n → ℤ)) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, hφx, Prod.mk_eq_zero] at hx
      obtain ⟨h1, h2⟩ := hx
      rw [hφ₁x, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        hSd, Submodule.mem_span_singleton] at h1
      obtain ⟨a, ha⟩ := h1
      have hxeq : x = f x • p := by
        have hv : (φ₂ x : Fin n → ℤ) = 0 := by rw [h2]; rfl
        rw [hφ₂app, sub_eq_zero] at hv; exact hv
      rw [Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      rw [smul_smul, hxeq, ← smul_eq_mul, ha]
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        hφx, Prod.mk_eq_zero]
      refine ⟨?_, ?_⟩
      · rw [hφ₁x, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          hSd, Submodule.mem_span_singleton, hfdp]
        exact ⟨1, one_smul _ _⟩
      · apply Subtype.ext
        rw [hφ₂app, hfdp, sub_self, ZeroMemClass.coe_zero]
  -- φ is surjective: lift the two coordinates along the splitting
  have hsurj : Function.Surjective φ := by
    rintro ⟨a₀, y⟩
    obtain ⟨a, ha⟩ := Sd.mkQ_surjective a₀
    have hfy : f (y : Fin n → ℤ) = 0 := by have := y.2; rwa [LinearMap.mem_ker] at this
    have hfx : f (a • p + (y : Fin n → ℤ)) = a := by
      rw [map_add, map_smul, hf, smul_eq_mul, mul_one, hfy, add_zero]
    refine ⟨a • p + (y : Fin n → ℤ), ?_⟩
    rw [hφx, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hφ₁x, hfx]; exact ha
    · apply Subtype.ext
      rw [hφ₂app, hfx, add_sub_cancel_left]
  -- assemble the isomorphism
  obtain ⟨eF⟩ := hprim.quotientEquiv_fin
  have eKquot := Submodule.quotientEquivOfIsCompl
    (Submodule.span ℤ ({p} : Set (Fin n → ℤ))) (LinearMap.ker f) hcompl
  have eK : (LinearMap.ker f) ≃ₗ[ℤ] (Fin (n - 1) → ℤ) := eKquot.symm.trans eF
  have e₁ := LinearMap.quotKerEquivOfSurjective φ hsurj
  have e₀ := Submodule.quotEquivOfEq _ _ hker.symm
  exact ⟨(e₀.trans e₁).trans (LinearEquiv.prodCongr (LinearEquiv.refl ℤ (ℤ ⧸ Sd)) eK)⟩

/-- **Complete isomorphism type of the quotient by an arbitrary nonzero vector.**  For any
nonzero `v` with content `d = gcd(v₁,…,vₙ)`,

`ℤⁿ / (ℤ·v)  ≃ₗ  (ℤ / dℤ) × ℤ^(n-1).`

This is the invariant-factor / Smith-normal-form decomposition of the quotient by a rank-`1`
sublattice: one torsion factor `ℤ/dℤ` (the content, i.e. the index of `ℤ·v` in its
saturation) and a free rank-`(n-1)` part.  It subsumes both faces of the primitivity story:
at `d = 1` (`v` primitive) the torsion factor vanishes and this is the rank form
`IsPrimitive.quotientEquiv_fin`; for `d > 1` the torsion factor `ℤ/dℤ` is exactly the cyclic
torsion produced by `exists_torsion_of_not_isPrimitive`.  Obtained from
`quotient_smul_primitive_equiv_prod` at `v = d • p` (`content_smul_primitivePart`,
`isPrimitive_primitivePart`). -/
theorem quotientEquiv_prod_of_ne_zero {v : Fin n → ℤ} (hv0 : v ≠ 0) :
    Nonempty (((Fin n → ℤ) ⧸ Submodule.span ℤ ({v} : Set (Fin n → ℤ)))
      ≃ₗ[ℤ] (ℤ ⧸ Submodule.span ℤ ({(Finset.univ.gcd v : ℤ)} : Set ℤ))
        × (Fin (n - 1) → ℤ)) := by
  have hd0 : (Finset.univ.gcd v : ℤ) ≠ 0 := fun h =>
    hv0 (funext fun i => (Finset.gcd_eq_zero_iff.mp h) i (Finset.mem_univ i))
  have hvdp : Finset.univ.gcd v • (fun i => v i / Finset.univ.gcd v) = v :=
    content_smul_primitivePart
  obtain ⟨e⟩ := quotient_smul_primitive_equiv_prod hd0 (isPrimitive_primitivePart hv0)
  exact ⟨(Submodule.quotEquivOfEq
    (Submodule.span ℤ ({v} : Set (Fin n → ℤ)))
    (Submodule.span ℤ ({Finset.univ.gcd v • (fun i => v i / Finset.univ.gcd v)}
      : Set (Fin n → ℤ)))
    (by rw [hvdp])).trans e⟩

end BezoutPrimitive
