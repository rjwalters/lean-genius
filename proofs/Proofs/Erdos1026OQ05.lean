import Mathlib

/-
# erdos-1026-oq-05: Lower bound on monotonic decompositions of a sequence

Erdős Problem #1026 concerns monotonic subsequences: by Erdős–Szekeres, every sequence of
`k² + 1` distinct reals contains a monotonic subsequence of length `k + 1`, and the
optimization variant studies the maximum *sum* carried by such a subsequence.

**OQ-05** asks to extend the picture from single monotonic subsequences to *decompositions*
of the whole sequence into monotonic pieces (the object underlying Hanani's 1957 theorem,
`MonotonicDecomposition` in `Erdos1026Problem.lean`). The parent file states the
`MonotonicDecomposition` structure but proves *nothing* about how many parts such a
decomposition must use — Hanani's `(√2 + o(1))√n` bound lives only in a comment.

This file proves, axiom-free, the elementary but genuine **lower bound** direction
(the Mirsky/Dilworth half): *every* monotonic decomposition of a sequence into pieces that
are each increasing or decreasing must use enough parts to cover the sequence, namely

    n ≤ numParts · max (LIS seq) (LDS seq)         (`monotonicDecomposition_numParts_lower_bound`)

where `LIS`/`LDS` are the longest increasing / decreasing subsequence lengths. The proof is
a clean counting argument: the parts' index maps assemble into a surjection from their
disjoint union onto `Fin n`, so `n` is at most the sum of the part lengths; and each part,
being monotonic, has length at most `LIS seq` (if increasing) or `LDS seq` (if decreasing),
hence at most `max (LIS seq) (LDS seq)`.

Two consequences are recorded:
* the contrapositive `monotonicDecomposition_numParts_ge` — you cannot cover a length-`n`
  sequence with `numParts` monotonic pieces once `numParts · max(LIS, LDS) < n`; and
* the fact that a decomposition always exists (`singletonDecomposition`), so the bound is
  about a nonempty class of objects and brackets `numParts` from below (the trivial
  singleton decomposition gives the matching crude upper bound `numParts ≤ n`).

For the extremal Erdős–Szekeres sequences, where the longest monotone run has length only
`≈ √n`, the bound forces `numParts ≳ √n` monotone pieces — the lower-bound side of Hanani's
theorem. The matching **upper** bound (that `O(√n)` pieces always *suffice*) is the hard
constructive direction and is left open, stated but not axiomatized.

The framework is self-contained: it re-states the minimal `Subsequence` / `LIS` / `LDS` /
`MonotonicDecomposition` interface of `Erdos1026Problem.lean` rather than importing it, since
that file depends on `Archive.Wiedijk100Theorems`. No axioms, no sorries.
-/

open Finset

namespace Erdos1026OQ05

/-- A sequence of `n` real numbers (mirrors `Erdos1026.RealSeq`). -/
def RealSeq (n : ℕ) := Fin n → ℝ

/-- A subsequence, given by a strictly increasing index map (mirrors
`Erdos1026.Subsequence`). -/
structure Subsequence (n m : ℕ) where
  indices : Fin m → Fin n
  strictMono : StrictMono indices

variable {n m : ℕ}

/-- A subsequence is (exactly) increasing: its values strictly increase. -/
def IsIncreasing (seq : RealSeq n) (sub : Subsequence n m) : Prop :=
  StrictMono (seq ∘ sub.indices)

/-- A subsequence is (exactly) decreasing: its values strictly decrease. -/
def IsDecreasing (seq : RealSeq n) (sub : Subsequence n m) : Prop :=
  ∀ i j : Fin m, i < j → seq (sub.indices j) < seq (sub.indices i)

/-- A subsequence is monotonic if it is increasing or decreasing. -/
def IsMonotonic (seq : RealSeq n) (sub : Subsequence n m) : Prop :=
  IsIncreasing seq sub ∨ IsDecreasing seq sub

/-- A subsequence has length at most that of its parent sequence. -/
lemma subsequence_length_le (sub : Subsequence n m) : m ≤ n := by
  have := Fintype.card_le_of_injective sub.indices sub.strictMono.injective
  simpa using this

/-- The longest increasing subsequence length. -/
noncomputable def LIS (seq : RealSeq n) : ℕ :=
  sSup {m | ∃ sub : Subsequence n m, IsIncreasing seq sub}

/-- The longest decreasing subsequence length. -/
noncomputable def LDS (seq : RealSeq n) : ℕ :=
  sSup {m | ∃ sub : Subsequence n m, IsDecreasing seq sub}

/-- The set of achievable increasing subsequence lengths is bounded above by `n`. -/
lemma lis_bddAbove (seq : RealSeq n) :
    BddAbove {m | ∃ sub : Subsequence n m, IsIncreasing seq sub} :=
  ⟨n, fun _ ⟨sub, _⟩ => subsequence_length_le sub⟩

/-- The set of achievable decreasing subsequence lengths is bounded above by `n`. -/
lemma lds_bddAbove (seq : RealSeq n) :
    BddAbove {m | ∃ sub : Subsequence n m, IsDecreasing seq sub} :=
  ⟨n, fun _ ⟨sub, _⟩ => subsequence_length_le sub⟩

/-- An increasing subsequence has length at most `LIS`. -/
lemma len_le_LIS_of_increasing {seq : RealSeq n} {sub : Subsequence n m}
    (h : IsIncreasing seq sub) : m ≤ LIS seq :=
  le_csSup (lis_bddAbove seq) ⟨sub, h⟩

/-- A decreasing subsequence has length at most `LDS`. -/
lemma len_le_LDS_of_decreasing {seq : RealSeq n} {sub : Subsequence n m}
    (h : IsDecreasing seq sub) : m ≤ LDS seq :=
  le_csSup (lds_bddAbove seq) ⟨sub, h⟩

/-- A monotonic subsequence has length at most `max (LIS seq) (LDS seq)`. -/
lemma len_le_max_of_monotonic {seq : RealSeq n} {sub : Subsequence n m}
    (h : IsMonotonic seq sub) : m ≤ max (LIS seq) (LDS seq) := by
  rcases h with hInc | hDec
  · exact (len_le_LIS_of_increasing hInc).trans (le_max_left _ _)
  · exact (len_le_LDS_of_decreasing hDec).trans (le_max_right _ _)

/-- A decomposition of a sequence into monotonic subsequences whose images cover every
index (mirrors `Erdos1026.MonotonicDecomposition`). -/
structure MonotonicDecomposition (n : ℕ) (seq : RealSeq n) where
  numParts : ℕ
  parts : Fin numParts → Σ m, Subsequence n m
  monotonic : ∀ i, IsMonotonic seq (parts i).2
  disjoint : ∀ i j k₁ k₂, i ≠ j →
    (parts i).2.indices k₁ ≠ (parts j).2.indices k₂
  covering : ∀ k : Fin n, ∃ i m hm, (parts i).2.indices ⟨m, hm⟩ = k

/-- **OQ-05 lower bound.** Every monotonic decomposition of a length-`n` sequence uses
enough parts that `numParts · max(LIS, LDS) ≥ n`. Equivalently, you cannot cover the
sequence with fewer than `n / max(LIS, LDS)` monotone pieces.

Proof: the parts' index maps assemble into a surjection `g` from the disjoint union
`Σ i, Fin (length of part i)` onto `Fin n` (this is exactly the covering condition), so
`n = |Fin n| ≤ Σ i, (length of part i)`. Each part is monotonic, hence has length at most
`max (LIS seq) (LDS seq)`, and summing the constant bound over the `numParts` parts gives the
claim. -/
theorem monotonicDecomposition_numParts_lower_bound
    (seq : RealSeq n) (D : MonotonicDecomposition n seq) :
    n ≤ D.numParts * max (LIS seq) (LDS seq) := by
  classical
  -- The parts' index maps, packaged as one map out of the disjoint union of the parts.
  let g : (Σ i : Fin D.numParts, Fin (D.parts i).1) → Fin n :=
    fun p => (D.parts p.1).2.indices p.2
  -- Covering says this map is surjective.
  have hsurj : Function.Surjective g := by
    intro k
    obtain ⟨i, m, hm, hk⟩ := D.covering k
    exact ⟨⟨i, ⟨m, hm⟩⟩, hk⟩
  -- Hence `n = |Fin n| ≤ |Σ i, Fin (part i length)| = Σ i, (part i length)`.
  have hcard : Fintype.card (Fin n)
      ≤ Fintype.card (Σ i : Fin D.numParts, Fin (D.parts i).1) :=
    Fintype.card_le_of_surjective g hsurj
  rw [Fintype.card_fin, Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin] at hcard
  refine hcard.trans ?_
  -- Each part is monotonic, so its length is at most `max (LIS seq) (LDS seq)`.
  calc ∑ i, (D.parts i).1
      ≤ ∑ _i : Fin D.numParts, max (LIS seq) (LDS seq) :=
        Finset.sum_le_sum (fun i _ => len_le_max_of_monotonic (D.monotonic i))
    _ = D.numParts * max (LIS seq) (LDS seq) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Division form: any monotonic decomposition uses at least `n / max(LIS, LDS)` parts.
(For `max = 0` the sequence is empty and the bound `0 ≤ numParts` is trivial.) -/
theorem monotonicDecomposition_numParts_ge
    (seq : RealSeq n) (D : MonotonicDecomposition n seq) :
    n / max (LIS seq) (LDS seq) ≤ D.numParts := by
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm]
  exact monotonicDecomposition_numParts_lower_bound seq D

/-- Any function out of `Fin 1` is (vacuously) strictly monotone: there are no `a < b`. -/
lemma fin_one_strictMono {α : Type*} [Preorder α] (f : Fin 1 → α) : StrictMono f := by
  intro a b hab
  exact absurd hab (by simp [Fin.lt_def])

/-- Every sequence admits a monotonic decomposition: split it into `n` singleton parts.
A single element is (vacuously) increasing, so each part is monotonic; the parts obviously
cover and are pairwise disjoint. This shows `MonotonicDecomposition` is a nonempty class and
gives the crude upper bound `numParts = n`, which together with
`monotonicDecomposition_numParts_lower_bound` brackets the optimal number of parts in
`[n / max(LIS, LDS), n]`. -/
def singletonDecomposition (seq : RealSeq n) : MonotonicDecomposition n seq where
  numParts := n
  parts := fun i => ⟨1, ⟨fun _ => i, fin_one_strictMono _⟩⟩
  monotonic := fun _ => Or.inl (fin_one_strictMono _)
  disjoint := fun _ _ _ _ hij => hij
  covering := fun k => ⟨k, 0, Nat.one_pos, rfl⟩

/-- The **minimum number of monotone parts** needed to decompose `seq` — the covering
number underlying Hanani's theorem (a Dilworth/Mirsky-type invariant, and the actual object
OQ-05 asks about). It is well-defined because `singletonDecomposition` always supplies a
decomposition, so the set of achievable part-counts is nonempty. -/
noncomputable def minMonotonicParts (seq : RealSeq n) : ℕ :=
  sInf {p | ∃ D : MonotonicDecomposition n seq, D.numParts = p}

/-- The minimum number of monotone parts is at most `n`, witnessed by the singleton
decomposition. -/
theorem minMonotonicParts_le (seq : RealSeq n) : minMonotonicParts seq ≤ n := by
  unfold minMonotonicParts
  apply Nat.sInf_le
  exact ⟨singletonDecomposition seq, rfl⟩

/-- The minimum number of monotone parts is at least `n / max (LIS, LDS)`: the elementary
(Mirsky/Dilworth) lower bound holds for *every* decomposition, hence for the optimal one. -/
theorem minMonotonicParts_ge (seq : RealSeq n) :
    n / max (LIS seq) (LDS seq) ≤ minMonotonicParts seq := by
  unfold minMonotonicParts
  apply le_csInf
  · exact ⟨n, singletonDecomposition seq, rfl⟩
  · rintro p ⟨D, rfl⟩
    exact monotonicDecomposition_numParts_ge seq D

/-- **The optimal number of monotone parts is bracketed** in `[n / max(LIS, LDS), n]`.
The lower bound is the elementary (Mirsky/Dilworth) half of Hanani's theorem; the matching
`O(√n)` *upper* bound for the extremal Erdős–Szekeres sequences is the hard constructive
direction, still open (stated, not axiomatized). -/
theorem minMonotonicParts_bracket (seq : RealSeq n) :
    n / max (LIS seq) (LDS seq) ≤ minMonotonicParts seq ∧ minMonotonicParts seq ≤ n :=
  ⟨minMonotonicParts_ge seq, minMonotonicParts_le seq⟩

/-! ## Sharpness of the elementary bracket

The bracket `n / max(LIS, LDS) ≤ minMonotonicParts ≤ n` above is *sharp at both extremes*,
showing the elementary (Mirsky/Dilworth) bounds already pin down the answer at the boundary
and cannot be improved there without the hard constructive input:

* **Upper end — the constant sequence.** With the strict notion of increasing/decreasing
  used here, no monotone piece can contain two *equal* values, so a constant sequence forces
  every piece to be a singleton and `minMonotonicParts = n`. Here `max(LIS, LDS) = 1`, so the
  lower bound `n / 1 = n` meets the upper bound `n`: the whole bracket collapses to `{n}`
  (`minMonotonicParts_constSeq`).

* **Lower end — a strictly monotone sequence.** A strictly monotone sequence is a single
  monotone piece (the identity index map), so `minMonotonicParts = 1`, matching the lower
  bound `n / max(LIS, LDS) = n / n = 1` (`minMonotonicParts_of_strictMono`).
-/

/-- The constant sequence of length `n` with value `c`. -/
def constSeq (n : ℕ) (c : ℝ) : RealSeq n := fun _ => c

/-- A monotone (strictly increasing or decreasing) subsequence of a *constant* sequence has
length at most `1`: two distinct positions would carry two equal values, contradicting strict
monotonicity in either direction. -/
lemma length_le_one_of_monotonic_const {c : ℝ} {sub : Subsequence n m}
    (h : IsMonotonic (constSeq n c) sub) : m ≤ 1 := by
  by_contra hm
  push_neg at hm            -- `1 < m`
  have h0 : (0 : ℕ) < m := by omega
  have h1 : (1 : ℕ) < m := by omega
  have hlt : (⟨0, h0⟩ : Fin m) < ⟨1, h1⟩ := Fin.mk_lt_mk.mpr (by omega)
  rcases h with hInc | hDec
  · have := hInc hlt
    simp [constSeq, Function.comp] at this
  · have := hDec ⟨0, h0⟩ ⟨1, h1⟩ hlt
    simp [constSeq] at this

/-- The length-`1` subsequence pointing at the first index (available when `n ≥ 1`). -/
def firstSingleton (hn : 0 < n) : Subsequence n 1 where
  indices := fun _ => ⟨0, hn⟩
  strictMono := fin_one_strictMono _

lemma isIncreasing_firstSingleton (seq : RealSeq n) (hn : 0 < n) :
    IsIncreasing seq (firstSingleton hn) := fin_one_strictMono _

lemma isDecreasing_firstSingleton (seq : RealSeq n) (hn : 0 < n) :
    IsDecreasing seq (firstSingleton hn) := by
  intro i j hij
  have hij' : i = j := Subsingleton.elim i j
  rw [hij'] at hij
  exact absurd hij (lt_irrefl j)

/-- For a constant sequence the longest increasing subsequence has length exactly `1`
(when `n ≥ 1`): a single element is vacuously increasing, but no two equal values are. -/
lemma LIS_constSeq (hn : 0 < n) (c : ℝ) : LIS (constSeq n c) = 1 := by
  apply le_antisymm
  · apply csSup_le ⟨1, firstSingleton hn, isIncreasing_firstSingleton _ hn⟩
    rintro b ⟨sub, hInc⟩
    exact length_le_one_of_monotonic_const (Or.inl hInc)
  · exact le_csSup (lis_bddAbove _) ⟨firstSingleton hn, isIncreasing_firstSingleton _ hn⟩

/-- For a constant sequence the longest decreasing subsequence has length exactly `1`
(when `n ≥ 1`). -/
lemma LDS_constSeq (hn : 0 < n) (c : ℝ) : LDS (constSeq n c) = 1 := by
  apply le_antisymm
  · apply csSup_le ⟨1, firstSingleton hn, isDecreasing_firstSingleton _ hn⟩
    rintro b ⟨sub, hDec⟩
    exact length_le_one_of_monotonic_const (Or.inr hDec)
  · exact le_csSup (lds_bddAbove _) ⟨firstSingleton hn, isDecreasing_firstSingleton _ hn⟩

/-- `max(LIS, LDS) = 1` for a constant sequence. -/
lemma max_LIS_LDS_constSeq (hn : 0 < n) (c : ℝ) :
    max (LIS (constSeq n c)) (LDS (constSeq n c)) = 1 := by
  rw [LIS_constSeq hn, LDS_constSeq hn, max_self]

/-- **Upper-end sharpness.** A constant sequence needs exactly `n` monotone pieces, so the
bracket collapses: `n / max(LIS, LDS) = n = n`. This shows the crude singleton upper bound
`minMonotonicParts ≤ n` is attained, and is the reason the strict interpretation of
"monotone piece" matters. -/
theorem minMonotonicParts_constSeq (hn : 0 < n) (c : ℝ) :
    minMonotonicParts (constSeq n c) = n := by
  refine le_antisymm (minMonotonicParts_le _) ?_
  have h := minMonotonicParts_ge (constSeq n c)
  rwa [max_LIS_LDS_constSeq hn, Nat.div_one] at h

/-- The whole sequence viewed as one subsequence, via the identity index map. -/
def wholeSubsequence (n : ℕ) : Subsequence n n where
  indices := id
  strictMono := strictMono_id

/-- A strictly monotone sequence is a single monotone piece: the identity subsequence is
increasing and covers every index. -/
def wholeDecomposition {seq : RealSeq n} (h : StrictMono seq) :
    MonotonicDecomposition n seq where
  numParts := 1
  parts := fun _ => ⟨n, wholeSubsequence n⟩
  monotonic := fun _ => Or.inl (by
    simpa [IsIncreasing, wholeSubsequence] using h)
  disjoint := fun i j _ _ hij => absurd (Subsingleton.elim i j) hij
  covering := fun k => ⟨0, k.val, k.isLt, by simp [wholeSubsequence]⟩

/-- Any decomposition of a nonempty sequence uses at least one part (a part is needed to
cover any given index). -/
lemma numParts_pos {seq : RealSeq n} (hn : 0 < n) (D : MonotonicDecomposition n seq) :
    0 < D.numParts := by
  obtain ⟨i, _, _, _⟩ := D.covering ⟨0, hn⟩
  exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt

/-- **Lower-end sharpness.** A strictly monotone sequence needs exactly one monotone piece,
matching the lower bound `n / max(LIS, LDS) = n / n = 1`. -/
theorem minMonotonicParts_of_strictMono {seq : RealSeq n} (hn : 0 < n)
    (h : StrictMono seq) : minMonotonicParts seq = 1 := by
  refine le_antisymm ?_ ?_
  · unfold minMonotonicParts
    exact Nat.sInf_le ⟨wholeDecomposition h, rfl⟩
  · unfold minMonotonicParts
    apply le_csInf ⟨n, singletonDecomposition seq, rfl⟩
    rintro p ⟨D, rfl⟩
    exact numParts_pos hn D

end Erdos1026OQ05
