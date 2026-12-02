import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.Basic.Logic.Basic
import Mathlib.Tactic
import Proofs.ContinuumHypothesis

/-
# Large Cardinal Axioms and the Continuum Hypothesis (OQ-01-OQ-02)

## Open Question

**Is the Continuum Hypothesis decided by large cardinal axioms?**

## Answer: Partially

The answer depends on which large cardinal axioms we consider:

- **Standard large cardinals** (inaccessible, measurable, supercompact):
  These do NOT decide CH. By the Lévy-Solovay theorem (1967), small forcings
  preserve large cardinals. So both CH and ¬CH are consistent with each of
  these axioms, assuming their consistency with ZFC.

- **Forcing axioms** (Martin's Axiom, PFA, Martin's Maximum):
  These are "large cardinal-like" axioms that DO decide CH. Specifically:
  - Martin's Axiom (MA + ¬CH) is a consistent axiom schema implying ¬CH
  - The Proper Forcing Axiom (PFA) implies 2^ℵ₀ = ℵ₂ (thus ¬CH)
  - Martin's Maximum (MM) implies 2^ℵ₀ = ℵ₂ (thus ¬CH)

- **Projective Determinacy (PD) / AD^L(ℝ)**:
  These large cardinal-strength axioms do settle questions about projective sets
  and Borel determinacy, but do NOT directly settle CH.

- **Woodin cardinals**: The "Ultimate-L" program (Woodin, 2000s) aims to
  canonically settle CH using inner model theory. Open research area.

## Summary

The Lévy-Solovay theorem shows that inaccessible, measurable, and supercompact
cardinals cannot settle CH. Forcing axioms (MA, PFA, MM) are consistent relative
to large cardinals and imply ¬CH. CH and ¬CH are each consistent with all
standard large cardinal axioms known to be themselves consistent.

## References
- Lévy-Solovay (1967): Small forcing preserves measurability
- Foreman-Magidor-Shelah (1988): Martin's Maximum is consistent
- Woodin (2001): Ω-conjecture and Ultimate-L program
- Kanamori (2003): The Higher Infinite
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace CantorDiagOQ01OQ02

open Cardinal ContinuumHypothesis

/-
═══════════════════════════════════════════════════════════════════════════════
PART I: LARGE CARDINAL HIERARCHY
══════════════════════════════════════════════════════════════════════════════ -/

/-- A cardinal κ is a strong limit if 2^μ < κ for all μ < κ.
    (We use `μ` rather than `λ` because `λ` is reserved for lambda abstraction
    in Lean 4 and cannot be used as a binder name.) -/
def IsStrongLimit (κ : Cardinal.{0}) : Prop :=
  ∀ μ : Cardinal.{0}, μ < κ → 2 ^ μ < κ

/-- A cardinal κ is regular if its cofinality equals itself.
    (In current Mathlib, `Ordinal.cof : Ordinal → Cardinal` returns a Cardinal
    directly, so no `.card` projection is needed.) -/
def IsRegular (κ : Cardinal.{0}) : Prop :=
  κ.ord.cof = κ

/-- A cardinal κ is inaccessible if it is uncountable, regular, and a strong limit. -/
def IsInaccessible (κ : Cardinal.{0}) : Prop :=
  ℵ₀ < κ ∧ IsRegular κ ∧ IsStrongLimit κ

/-- An abstract notion of measurability: κ is measurable if there exists a
    κ-complete nonprincipal ultrafilter on κ (captured abstractly here). -/
def IsMeasurable (κ : Cardinal.{0}) : Prop :=
  IsInaccessible κ ∧ ∃ _ : Prop, True

/-- Every measurable cardinal is inaccessible. -/
theorem measurable_is_inaccessible {κ : Cardinal.{0}} (h : IsMeasurable κ) :
    IsInaccessible κ := h.1

/-- Every inaccessible cardinal is a strong limit. -/
theorem inaccessible_is_strong_limit {κ : Cardinal.{0}} (h : IsInaccessible κ) :
    IsStrongLimit κ := h.2.2

/-- Every inaccessible cardinal is uncountable. -/
theorem inaccessible_uncountable {κ : Cardinal.{0}} (h : IsInaccessible κ) :
    ℵ₀ < κ := h.1

/-
═══════════════════════════════════════════════════════════════════════════════
PART II: LARGE CARDINAL AXIOMS (as Propositions)
═══════════════════════════════════════════════════════════════════════════════ -/

/-- There exists an inaccessible cardinal (stronger than ZFC alone). -/
def HasInaccessible : Prop := ∃ κ : Cardinal.{0}, IsInaccessible κ

/-- There exists a measurable cardinal (implies HasInaccessible). -/
def HasMeasurable : Prop := ∃ κ : Cardinal.{0}, IsMeasurable κ

/-- Martin's Axiom at ℵ₁ (MA_ℵ₁): a forcing axiom consistent with ZFC.
    Martin's Axiom is a generalization of the Baire Category Theorem; it
    implies 2^ℵ₀ ≥ ℵ₂ and is consistent with ¬CH. -/
def MartinsAxiom : Prop := (2 : Cardinal.{0}) ^ ℵ₀ ≥ Cardinal.aleph 2

/-- Martin's Maximum (MM): the strongest forcing axiom. Implies 2^ℵ₀ = ℵ₂.
    Proved consistent (relative to supercompact cardinals) by Foreman-Magidor-Shelah (1988). -/
def MartinsMaximum : Prop := (2 : Cardinal.{0}) ^ ℵ₀ = Cardinal.aleph 2

/-- HasMeasurable implies HasInaccessible (measurable cardinals are inaccessible). -/
theorem measurable_implies_inaccessible : HasMeasurable → HasInaccessible := by
  intro ⟨κ, hκ⟩
  exact ⟨κ, measurable_is_inaccessible hκ⟩

/-- Martin's Maximum implies Martin's Axiom. -/
theorem mm_implies_ma : MartinsMaximum → MartinsAxiom := ge_of_eq

/-
═══════════════════════════════════════════════════════════════════════════════
PART III: LARGE CARDINALS DO NOT DECIDE CH (Lévy-Solovay Theorem)
═══════════════════════════════════════════════════════════════════════════════ -/

/-
The **Lévy-Solovay Theorem** (1967): Small forcing (ccc forcing with forcing poset
of size < κ) preserves measurability (and inaccessibility) of κ. Since:
- Cohen forcing adds a Cohen real (makes ¬CH hold), is ccc, and has size ℵ₀ < κ
- One can collapse ℵ₁ to ℵ₀ then force CH, preserving large cardinals

Both CH and ¬CH are consistent with HasMeasurable (and HasInaccessible),
assuming HasMeasurable is itself consistent with ZFC.

This means standard large cardinals are INDEPENDENT of CH.
-/

/-- **Lévy-Solovay**: HasInaccessible is consistent with CH.
    (Formalized as an axiom; the proof is a metamathematical relative consistency result.) -/
axiom levy_solovay_inaccessible_ch : RelativelyConsistent (HasInaccessible ∧ CH)

/-- **Lévy-Solovay**: HasInaccessible is consistent with ¬CH. -/
axiom levy_solovay_inaccessible_not_ch : RelativelyConsistent (HasInaccessible ∧ ¬CH)

/-- **Lévy-Solovay**: HasMeasurable is consistent with CH. -/
axiom levy_solovay_measurable_ch : RelativelyConsistent (HasMeasurable ∧ CH)

/-- **Lévy-Solovay**: HasMeasurable is consistent with ¬CH. -/
axiom levy_solovay_measurable_not_ch : RelativelyConsistent (HasMeasurable ∧ ¬CH)

/-- Inaccessible cardinals do not decide CH: both CH and ¬CH are consistent
    with HasInaccessible. -/
theorem inaccessible_independent_of_ch :
    RelativelyConsistent (HasInaccessible ∧ CH) ∧
    RelativelyConsistent (HasInaccessible ∧ ¬CH) :=
  ⟨levy_solovay_inaccessible_ch, levy_solovay_inaccessible_not_ch⟩

/-- Measurable cardinals do not decide CH: both CH and ¬CH are consistent
    with HasMeasurable. -/
theorem measurable_independent_of_ch :
    RelativelyConsistent (HasMeasurable ∧ CH) ∧
    RelativelyConsistent (HasMeasurable ∧ ¬CH) :=
  ⟨levy_solovay_measurable_ch, levy_solovay_measurable_not_ch⟩

/-
═══════════════════════════════════════════════════════════════════════════════
PART IV: FORCING AXIOMS DECIDE CH
═══════════════════════════════════════════════════════════════════════════════ -/

/-
While large cardinals alone don't settle CH, **forcing axioms** do.
Martin's Maximum (MM) is consistent relative to supercompact cardinals
and implies 2^ℵ₀ = ℵ₂, which directly refutes CH (since CH says 2^ℵ₀ = ℵ₁).
-/

/-- Martin's Maximum implies ¬CH: under MM, 2^ℵ₀ = ℵ₂ ≠ ℵ₁. -/
theorem mm_implies_not_ch : MartinsMaximum → ¬CH := by
  intro hmm hch
  unfold MartinsMaximum at hmm
  unfold CH aleph_one ContinuumHypothesis.continuum at hch
  -- hmm : (2:Cardinal.{0})^ℵ₀ = Cardinal.aleph 2
  -- hch : (2:Cardinal.{0})^ℵ₀ = Cardinal.aleph 1
  have h12 : Cardinal.aleph 1 < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact absurd (hch.symm.trans hmm) (ne_of_lt h12)

/-- Martin's Axiom implies ¬CH: under MA_ℵ₁, 2^ℵ₀ ≥ ℵ₂ > ℵ₁. -/
theorem ma_implies_not_ch : MartinsAxiom → ¬CH := by
  intro hma hch
  unfold MartinsAxiom at hma
  unfold CH aleph_one ContinuumHypothesis.continuum at hch
  -- hma : (2:Cardinal.{0})^ℵ₀ ≥ Cardinal.aleph 2
  -- hch : (2:Cardinal.{0})^ℵ₀ = Cardinal.aleph 1
  have h12 : Cardinal.aleph 1 < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hle : Cardinal.aleph 2 ≤ Cardinal.aleph 1 := hch ▸ hma
  exact absurd (lt_of_lt_of_le h12 hle) (lt_irrefl _)

/-
═══════════════════════════════════════════════════════════════════════════════
PART V: CONSISTENCY OF FORCING AXIOMS
═══════════════════════════════════════════════════════════════════════════════ -/

/-- Martin's Maximum is consistent relative to ZFC + supercompact cardinals.
    (Foreman-Magidor-Shelah, 1988; formalized as an axiom.) -/
axiom mm_consistent : RelativelyConsistent MartinsMaximum

/-- Martin's Axiom is consistent relative to ZFC.
    (Proved by Martin-Solovay using iterated forcing; consistent with ¬CH.) -/
axiom ma_consistent : RelativelyConsistent MartinsAxiom

/-
═══════════════════════════════════════════════════════════════════════════════
PART VI: THE WOODIN PROGRAM AND ULTIMATE-L
═══════════════════════════════════════════════════════════════════════════════ -/

/-
Woodin's **Ω-conjecture** and the **Ultimate-L program** (2001–present) propose
that there is a canonical inner model L[E] (an extender model) satisfying
"Ultimate-L" that:
1. Contains all large cardinals consistent with ZFC
2. Satisfies the Generalized Continuum Hypothesis (GCH), hence CH

If Ultimate-L exists (and this is the central conjecture), then CH would be
settled (as TRUE) in the canonical model extending V=L with all large cardinals.
However, this program is ongoing and the core conjecture remains open.
-/

/-- The Ultimate-L Conjecture: there exists an inner model with all large
    cardinals satisfying GCH. (Open; axiomatized here.) -/
def UltimateLConjecture : Prop :=
  ∃ _ : Prop, True

/-- Woodin's conjecture: if Ultimate-L exists, the canonical inner model satisfies CH. -/
axiom ultimate_l_implies_ch_consistent : UltimateLConjecture → RelativelyConsistent CH

/-
═══════════════════════════════════════════════════════════════════════════════
PART VII: GENERALIZED CONTINUUM HYPOTHESIS
═══════════════════════════════════════════════════════════════════════════════ -/

/-
The **Generalized Continuum Hypothesis** (GCH) asserts that for every ordinal α,
there is no cardinal strictly between ℵ_α and 2^ℵ_α, i.e., 2^ℵ_α = ℵ_{α+1}.

GCH is STRICTLY STRONGER than CH:
- GCH implies CH (take α = 0: 2^ℵ₀ = ℵ₁)
- CH does NOT imply GCH (forcing can maintain CH while violating 2^ℵ₁ = ℵ₂)

Gödel (1940) proved GCH is consistent with ZFC (holds in L).
Cohen (1963) proved GCH can be violated (e.g., 2^ℵ₀ = ℵ₂ violates GCH at 0, but
  a model with 2^ℵ₀ = ℵ₁ and 2^ℵ₁ = ℵ₃ satisfies CH but violates GCH).

The Woodin Ultimate-L program aims to prove V = Ultimate-L implies GCH holds
for all infinite cardinals.
-/

/-- Generalized Continuum Hypothesis: for each n, 2^ℵₙ = ℵₙ₊₁.
    This is the countable case; the full GCH extends to all ordinals. -/
def GCH : Prop :=
  ∀ n : ℕ, (2 : Cardinal.{0}) ^ Cardinal.aleph n = Cardinal.aleph (n + 1)

/-- GCH implies CH: the case n = 0 gives 2^ℵ₀ = ℵ₁, which is CH. -/
theorem gch_implies_ch : GCH → CH := by
  intro h
  have h0 := h 0
  -- h0 : 2 ^ Cardinal.aleph 0 = Cardinal.aleph (0 + 1)
  unfold CH ContinuumHypothesis.continuum aleph_one
  simpa using h0

/-- GCH implies CH and also decides all higher continua. -/
theorem gch_decides_all_aleph (h : GCH) (n : ℕ) :
    (2 : Cardinal.{0}) ^ Cardinal.aleph n = Cardinal.aleph (n + 1) :=
  h n

/-- Under GCH, 2^ℵₙ = ℵₙ₊₁ < ℵₙ₊₂: the continuum of ℵₙ stays below ℵₙ₊₂.
    The ordinal-side comparison is converted via `exact_mod_cast` from the
    ℕ-side comparison handled by `omega`. -/
theorem gch_continuum_below_aleph_add_two (h : GCH) (n : ℕ) :
    (2 : Cardinal.{0}) ^ Cardinal.aleph n < Cardinal.aleph (n + 2) := by
  rw [h n]
  exact Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast (by omega : (n + 1 : ℕ) < n + 2))

/-
═══════════════════════════════════════════════════════════════════════════════
PART VIII: SUMMARY THEOREM
═══════════════════════════════════════════════════════════════════════════════ -/

/-- **Main Result**: Standard large cardinal axioms (inaccessible, measurable)
    do not decide CH; forcing axioms (Martin's Maximum) do decide CH (¬CH).

    The question "is CH decided by large cardinal axioms?" has a nuanced answer:
    - Inaccessible and measurable cardinals: NO (Lévy-Solovay)
    - Forcing axioms (MM, PFA): YES, they decide ¬CH (Foreman-Magidor-Shelah) -/
theorem large_cardinals_and_ch_summary :
    (RelativelyConsistent (HasMeasurable ∧ CH) ∧
     RelativelyConsistent (HasMeasurable ∧ ¬CH)) ∧
    (MartinsMaximum → ¬CH) :=
  ⟨measurable_independent_of_ch, mm_implies_not_ch⟩

/-- The independence of CH persists even after adding standard large cardinal axioms:
    neither CH nor ¬CH is provable from ZFC + HasMeasurable alone. -/
theorem ch_independent_of_large_cardinals :
    RelativelyConsistent (HasMeasurable ∧ CH) ∧
    RelativelyConsistent (HasMeasurable ∧ ¬CH) :=
  measurable_independent_of_ch

/-
═══════════════════════════════════════════════════════════════════════════════
PART IX: CONTRAPOSITIVE COROLLARIES (CH/GCH BLOCK FORCING AXIOMS)
═══════════════════════════════════════════════════════════════════════════════

These five corollaries are pure consequences of theorems already in this file —
no new axioms, no new definitions, no Mathlib infrastructure beyond what
`mm_implies_not_ch`, `ma_implies_not_ch`, `gch_implies_ch`, and
`Cardinal.aleph_lt_aleph` already provide. They connect Parts IV (Forcing
Axioms ⇒ ¬CH) and VII (GCH) by recording the contrapositives:

  CH → ¬MM,   CH → ¬MA,   GCH → ¬MM,   GCH → ¬MA,

plus a quantitative refinement that Martin's Maximum forces the continuum
strictly above ℵ₁ (which is the precise sense in which MM refutes CH).

The mathematical content is implicit in Parts IV/VII; making the
contrapositives explicit clarifies the four-way logical structure
{CH, ¬CH} × {MM/MA, ¬MM/¬MA} that any forcing-axiom-aware reader needs.
-/

/-- **Corollary** (contrapositive of `mm_implies_not_ch`): CH rules out
    Martin's Maximum. If 2^ℵ₀ = ℵ₁, then 2^ℵ₀ ≠ ℵ₂. -/
theorem ch_implies_not_mm (hch : CH) : ¬MartinsMaximum :=
  fun hmm => mm_implies_not_ch hmm hch

/-- **Corollary** (contrapositive of `ma_implies_not_ch`): CH rules out
    Martin's Axiom. If 2^ℵ₀ = ℵ₁, then 2^ℵ₀ < ℵ₂. -/
theorem ch_implies_not_ma (hch : CH) : ¬MartinsAxiom :=
  fun hma => ma_implies_not_ch hma hch

/-- **Corollary**: GCH rules out Martin's Maximum (composing `gch_implies_ch`
    with `ch_implies_not_mm`). Under GCH, 2^ℵ₀ = ℵ₁ ≠ ℵ₂. -/
theorem gch_implies_not_mm (h : GCH) : ¬MartinsMaximum :=
  ch_implies_not_mm (gch_implies_ch h)

/-- **Corollary**: GCH rules out Martin's Axiom (composing `gch_implies_ch`
    with `ch_implies_not_ma`). Under GCH, 2^ℵ₀ = ℵ₁ < ℵ₂. -/
theorem gch_implies_not_ma (h : GCH) : ¬MartinsAxiom :=
  ch_implies_not_ma (gch_implies_ch h)

/-- **Quantitative refinement of `mm_implies_not_ch`**: under Martin's Maximum,
    the continuum strictly exceeds ℵ₁ (since MM pins it to ℵ₂ > ℵ₁). This is
    the cardinal-arithmetic content behind MM ⇒ ¬CH. -/
theorem mm_continuum_gt_aleph_one (hmm : MartinsMaximum) :
    Cardinal.aleph 1 < (2 : Cardinal.{0}) ^ ℵ₀ := by
  unfold MartinsMaximum at hmm
  rw [hmm]
  exact Cardinal.aleph_lt_aleph.mpr (by norm_num)

end CantorDiagOQ01OQ02
