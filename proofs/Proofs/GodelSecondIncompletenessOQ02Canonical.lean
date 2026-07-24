import Proofs.GodelSecondIncompletenessOQ02GLSyntax
import Proofs.GodelSecondIncompletenessOQ02GLFour
import Proofs.GodelSecondIncompletenessOQ02Kalmar
import Proofs.GodelSecondIncompletenessOQ02Kripke
import Proofs.GodelSecondIncompletenessOQ02Lindenbaum
import Proofs.GodelSecondIncompletenessOQ02LobSeed

/-!
# GL canonical finite model — S22c: Segerberg completeness (`GL ⊢ φ ↔ Valid φ`)

S22c of `godel-second-incompleteness-oq02-oq-02` (Solovay's arithmetical
completeness for GL). This file assembles the canonical model from the two
preparatory layers — S22a `Lindenbaum.lean` (maximal consistent subsets of
a finite closure) and S22b `LobSeed.lean` (boxed-context necessitation and
the Löb-trick seed lemma) — and proves **Segerberg's completeness theorem**
for GL over transitive converse-wellfounded frames, converse to the S20
`Kripke.lean` soundness theorem. Headline:

* `GL_iff_valid : GL_proves φ ↔ Valid φ` — the S8 Hilbert system proves
  exactly the formulas valid on all GL frames.

## Construction

* **Carrier** (`negClosure φ`): the subformula closure of `φ` together
  with `⊥` and the negations of all subformulas. The negations must be in
  the carrier because the Löb seed `{¬ψ, □ψ} ∪ boxContent w` has to live
  inside it (`¬ψ ∉ subf φ` in general).
* **Worlds** (`CanWorld φ`): maximal consistent subsets of `negClosure φ`
  (the S22a `MaximalIn`), packaged as a subtype.
* **Accessibility** (`CanR`): `w R v` iff `v` absorbs `boxContent w`
  (Boolos' `w⁺` — both `χ` and `□χ` for each `□χ ∈ w`) **and** `v` owns a
  box not in `w`. The `□χ` copies make `R` transitive; the new-box clause
  makes the boxed stock strictly grow along `R`, so `R`'s converse is
  well-founded via the counting measure `boxStock` (`bcount`) — the frame
  is a genuine S20 `GLFrame`, no infinite structure anywhere.
* **Truth lemma** (`truth_lemma`): membership = forcing, for subformulas
  of `φ`. The implication case is S22a's `impl_mem_iff`; the box case
  builds the refuting successor from the S22b seed via S22a `lindenbaum`.
* **Completeness** (`completeness`, `GL_iff_valid`): if `GL ⊬ φ` the root
  world containing `¬φ` refutes `φ` in the canonical frame; combined with
  S20 `valid_of_GL_proves` this closes the equivalence.

## Design notes

* Mathlib-free like the whole S8 stack; Lean-core only (`omega`,
  `decide`-bridges, `InvImage.wf`, `Subrelation.wf`, `Nat.lt_wfRel`).
  0 sorries, 0 `axiom` declarations (classical: `Classical.propDecidable`
  via S22a's `extend`, `Classical.byContradiction`).
* The counting measure `bcount` is hand-rolled (10 lines) instead of
  `List.countP` to stay independent of core lemma-name drift.

## References

- Boolos, G. (1993). *The Logic of Provability*. Cambridge University
  Press, Ch. 5.
- Segerberg, K. (1971). *An Essay in Classical Modal Logic*. Uppsala.
-/

namespace GodelSecondCanonical

open GodelSecondGLSyntax GodelSecondGLFour GodelSecondKalmar
open GodelSecondGLKripke GodelSecondLindenbaum GodelSecondLobSeed

local infixr:55 " ⟶ " => GLFormula.impl
local prefix:75 "□" => GLFormula.box
local notation "⊥ₘ" => GLFormula.falsum

-- ============================================================
-- PART 1: a drift-proof counting measure
-- ============================================================

/-- Number of elements of `L` satisfying the boolean predicate `P`
(hand-rolled `countP`, kept local to avoid core lemma-name drift). -/
def bcount (P : GLFormula → Bool) : List GLFormula → Nat
  | [] => 0
  | x :: L => bcount P L + (if P x = true then 1 else 0)

theorem bcount_le {P Q : GLFormula → Bool} :
    ∀ L : List GLFormula, (∀ x ∈ L, P x = true → Q x = true) →
    bcount P L ≤ bcount Q L := by
  intro L
  induction L with
  | nil => intro _; exact Nat.le_refl 0
  | cons y L ih =>
    intro h
    have ht : bcount P L ≤ bcount Q L :=
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases hy : P y = true
    · have hqy : Q y = true := h y (List.mem_cons.mpr (Or.inl rfl)) hy
      simp only [bcount, if_pos hy, if_pos hqy]
      omega
    · simp only [bcount, if_neg hy]
      by_cases hqy : Q y = true
      · simp only [if_pos hqy]; omega
      · simp only [if_neg hqy]; omega

theorem bcount_lt {P Q : GLFormula → Bool} :
    ∀ L : List GLFormula, (∀ x ∈ L, P x = true → Q x = true) →
    ∀ x₀, x₀ ∈ L → Q x₀ = true → ¬ P x₀ = true →
    bcount P L < bcount Q L := by
  intro L
  induction L with
  | nil => intro _ x₀ hx₀; exact absurd hx₀ (by simp)
  | cons y L ih =>
    intro h x₀ hx₀ hq hnp
    have hmono : bcount P L ≤ bcount Q L :=
      bcount_le L fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hx₀ with rfl | hx₀L
    · simp only [bcount, if_neg hnp, if_pos hq]
      omega
    · have hlt : bcount P L < bcount Q L :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) x₀ hx₀L hq hnp
      by_cases hy : P y = true
      · simp only [bcount, if_pos hy,
          if_pos (h y (List.mem_cons.mpr (Or.inl rfl)) hy)]
        omega
      · simp only [bcount, if_neg hy]
        by_cases hqy : Q y = true
        · simp only [if_pos hqy]; omega
        · simp only [if_neg hqy]; omega

theorem bcount_le_length {P : GLFormula → Bool} :
    ∀ L : List GLFormula, bcount P L ≤ L.length := by
  intro L
  induction L with
  | nil => exact Nat.le_refl 0
  | cons y L ih =>
    by_cases hy : P y = true
    · simp only [bcount, if_pos hy, List.length_cons]; omega
    · simp only [bcount, if_neg hy, List.length_cons]; omega

-- ============================================================
-- PART 2: the negation-closed carrier
-- ============================================================

/-- The canonical carrier: `⊥`, all subformulas of `φ`, and the negations
of all subformulas. Worlds are maximal consistent subsets of this list.
The negations are needed so that the Löb seed `{¬ψ, □ψ} ∪ boxContent w`
lives inside the carrier. -/
def negClosure (φ : GLFormula) : List GLFormula :=
  ⊥ₘ :: (subf φ ++ (subf φ).map (fun ψ => ψ ⟶ ⊥ₘ))

theorem mem_negClosure_of_subf {φ ψ : GLFormula} (h : ψ ∈ subf φ) :
    ψ ∈ negClosure φ :=
  List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h))

theorem neg_mem_negClosure {φ ψ : GLFormula} (h : ψ ∈ subf φ) :
    (ψ ⟶ ⊥ₘ) ∈ negClosure φ :=
  List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨ψ, h, rfl⟩)))

/-- A box in the carrier can only come from the subformula part: it is
neither `⊥` nor a negation (an implication). -/
theorem box_mem_subf_of_mem_negClosure {φ χ : GLFormula}
    (h : □χ ∈ negClosure φ) : □χ ∈ subf φ := by
  rcases List.mem_cons.mp h with hbot | h'
  · simp at hbot
  · rcases List.mem_append.mp h' with hsub | hneg
    · exact hsub
    · rcases List.mem_map.mp hneg with ⟨σ, _, heq⟩
      simp at heq

-- ============================================================
-- PART 3: worlds, accessibility, and the canonical frame
-- ============================================================

/-- Canonical worlds: maximal consistent subsets of the carrier. -/
abbrev CanWorld (φ : GLFormula) : Type :=
  {Δ : List GLFormula // MaximalIn (negClosure φ) Δ}

/-- Canonical accessibility: `v` absorbs the boxed content of `w`
(both `χ` and `□χ` for every `□χ ∈ w`) and owns a strictly new box. -/
def CanR (φ : GLFormula) (w v : CanWorld φ) : Prop :=
  (∀ x ∈ boxContent w.val, x ∈ v.val) ∧ ∃ χ, □χ ∈ v.val ∧ □χ ∉ w.val

/-- Boxed-content membership helpers (both components of `w⁺`). -/
theorem mem_boxContent_of_box_mem {Δ : List GLFormula} {χ : GLFormula}
    (h : □χ ∈ Δ) : χ ∈ boxContent Δ :=
  List.mem_append.mpr (Or.inl (mem_boxes_of_box_mem h))

theorem box_mem_boxContent {Δ : List GLFormula} {χ : GLFormula}
    (h : □χ ∈ Δ) : □χ ∈ boxContent Δ :=
  List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨χ, mem_boxes_of_box_mem h, rfl⟩))

/-- Transitivity of the canonical relation: absorption composes through
the `□χ` copies, and the new-box witness of the second step survives
(it cannot be in the first world, else absorption would place it in the
middle world). -/
theorem canR_trans {φ : GLFormula} :
    ∀ {x y z : CanWorld φ}, CanR φ x y → CanR φ y z → CanR φ x z := by
  intro x y z hxy hyz
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with htb | htm
    · -- t ∈ boxes x: □t ∈ x, so □t ∈ y by absorption, so t ∈ y⁺ ⊆ z
      have hbx : □t ∈ x.val := box_mem_of_mem_boxes htb
      have hby : □t ∈ y.val := hxy.1 _ (box_mem_boxContent hbx)
      exact hyz.1 _ (mem_boxContent_of_box_mem hby)
    · rcases List.mem_map.mp htm with ⟨χ, hχ, rfl⟩
      have hbx : □χ ∈ x.val := box_mem_of_mem_boxes hχ
      have hby : □χ ∈ y.val := hxy.1 _ (box_mem_boxContent hbx)
      exact hyz.1 _ (box_mem_boxContent hby)
  · obtain ⟨χ, hχz, hχy⟩ := hyz.2
    exact ⟨χ, hχz, fun hχx => hχy (hxy.1 _ (box_mem_boxContent hχx))⟩

/-- The boxed stock of a world: how many boxes of the carrier it owns. -/
def boxStock (φ : GLFormula) (Δ : List GLFormula) : Nat :=
  bcount (fun χ => decide (□χ ∈ Δ)) (boxes (negClosure φ))

/-- The boxed stock strictly grows along `CanR`: absorption gives
monotonicity, the new-box witness gives strictness (it is in the carrier
because the successor world is). -/
theorem canR_stock_lt {φ : GLFormula} {w v : CanWorld φ} (h : CanR φ w v) :
    boxStock φ w.val < boxStock φ v.val := by
  obtain ⟨χ₀, hχ₀v, hχ₀w⟩ := h.2
  apply bcount_lt
  · intro χ _ hp
    exact decide_eq_true (h.1 _ (box_mem_boxContent (of_decide_eq_true hp)))
  · exact mem_boxes_of_box_mem (v.2.subset _ hχ₀v)
  · exact decide_eq_true hχ₀v
  · intro hp; exact hχ₀w (of_decide_eq_true hp)

/-- **The canonical frame** — a genuine S20 `GLFrame`: transitive by
`canR_trans`, converse-wellfounded via the strictly increasing boxed
stock (bounded by the carrier, so the complement measure decreases). -/
def canonicalFrame (φ : GLFormula) : GLFrame where
  World := CanWorld φ
  R := CanR φ
  trans := canR_trans
  cwf :=
    Subrelation.wf
      (fun {x y} (h : CanR φ y x) =>
        show (boxes (negClosure φ)).length - boxStock φ x.val <
             (boxes (negClosure φ)).length - boxStock φ y.val by
          have h1 : boxStock φ y.val < boxStock φ x.val := canR_stock_lt h
          have h2 : boxStock φ x.val ≤ (boxes (negClosure φ)).length :=
            bcount_le_length _
          omega)
      (InvImage.wf (fun w : CanWorld φ =>
        (boxes (negClosure φ)).length - boxStock φ w.val) Nat.lt_wfRel.wf)

/-- The canonical valuation: an atom is true at a world iff it is a
member. -/
def canV (φ : GLFormula) : PropAtom → CanWorld φ → Prop :=
  fun p w => GLFormula.atom p ∈ w.val

-- ============================================================
-- PART 4: subformula membership helpers
-- ============================================================

theorem left_mem_subf_impl (p q : GLFormula) : p ∈ subf (p ⟶ q) :=
  List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (self_mem_subf p)))

theorem right_mem_subf_impl (p q : GLFormula) : q ∈ subf (p ⟶ q) :=
  List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (self_mem_subf q)))

theorem mem_subf_box (p : GLFormula) : p ∈ subf (□p) :=
  List.mem_cons_of_mem _ (self_mem_subf p)

-- ============================================================
-- PART 5: the truth lemma
-- ============================================================

/-- **Truth lemma**: for subformulas of `φ`, membership in a canonical
world coincides with Kripke forcing at that world. Implication case:
S22a `impl_mem_iff`. Box case (⇐, contrapositive): the S22b Löb seed
`{¬ψ, □ψ} ∪ boxContent w` is consistent and lives in the carrier, so
S22a `lindenbaum` extends it to a genuine `R`-successor refuting `ψ`. -/
theorem truth_lemma {φ : GLFormula} : ∀ ψ : GLFormula, ψ ∈ subf φ →
    ∀ w : CanWorld φ,
      (ψ ∈ w.val ↔ Forces (canonicalFrame φ) (canV φ) w ψ) := by
  intro ψ
  induction ψ with
  | atom p => intro _ w; exact Iff.rfl
  | falsum =>
    intro _ w
    exact ⟨fun h => w.2.falsum_not_mem h, fun h => h.elim⟩
  | impl p q ihp ihq =>
    intro hψ w
    have hp : p ∈ subf φ := subf_closed φ _ hψ p (left_mem_subf_impl p q)
    have hq : q ∈ subf φ := subf_closed φ _ hψ q (right_mem_subf_impl p q)
    have hiff := w.2.impl_mem_iff (mem_negClosure_of_subf hψ)
      (mem_negClosure_of_subf hp) (mem_negClosure_of_subf hq)
    constructor
    · intro h hfp
      exact (ihq hq w).mp (hiff.mp h ((ihp hp w).mpr hfp))
    · intro h
      exact hiff.mpr fun hpw => (ihq hq w).mpr (h ((ihp hp w).mp hpw))
  | box χ ih =>
    intro hbox w
    have hχφ : χ ∈ subf φ := subf_closed φ _ hbox χ (mem_subf_box χ)
    constructor
    · -- □χ ∈ w forces □χ: every successor absorbs the χ-copy of w⁺.
      intro hmem u hru
      exact (ih hχφ u).mp (hru.1 χ (mem_boxContent_of_box_mem hmem))
    · -- Contrapositive: □χ ∉ w yields a successor refuting χ.
      intro hforces
      refine Classical.byContradiction fun hnmem => ?_
      have hseedcons : Consistent ((χ ⟶ ⊥ₘ) :: □χ :: boxContent w.val) :=
        lob_seed_consistent_of_maximal w.2 (mem_negClosure_of_subf hbox) hnmem
      have hseedsub : ∀ x ∈ (χ ⟶ ⊥ₘ) :: □χ :: boxContent w.val,
          x ∈ negClosure φ := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact neg_mem_negClosure hχφ
        rcases List.mem_cons.mp hx' with rfl | hx''
        · exact mem_negClosure_of_subf hbox
        rcases List.mem_append.mp hx'' with hxb | hxm
        · -- χ'-copy of w⁺: □χ' ∈ w ⊆ carrier, so χ' ∈ subf φ
          have hbx : □x ∈ w.val := box_mem_of_mem_boxes hxb
          have h2 : □x ∈ subf φ :=
            box_mem_subf_of_mem_negClosure (w.2.subset _ hbx)
          exact mem_negClosure_of_subf (subf_closed φ _ h2 x (mem_subf_box x))
        · rcases List.mem_map.mp hxm with ⟨σ, hσ, rfl⟩
          exact w.2.subset _ (box_mem_of_mem_boxes hσ)
      obtain ⟨Δv, hmaxv, hsubv⟩ := lindenbaum hseedsub hseedcons
      have hrv : CanR φ w ⟨Δv, hmaxv⟩ :=
        ⟨fun x hx => hsubv x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
         ⟨χ, hsubv _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl))),
          hnmem⟩⟩
      have hχnv : χ ∉ Δv :=
        hmaxv.not_mem_of_neg_deriv (.hyp (hsubv _ (List.mem_cons.mpr (Or.inl rfl))))
      exact hχnv ((ih hχφ ⟨Δv, hmaxv⟩).mpr (hforces ⟨Δv, hmaxv⟩ hrv))

-- ============================================================
-- PART 6: completeness
-- ============================================================

/-- **Segerberg completeness (refutation form)**: a GL-unprovable formula
fails somewhere in its canonical frame — hence is not `Valid`. -/
theorem completeness {φ : GLFormula} (h : ¬ GL_proves φ) : ¬ Valid φ := by
  have hφsub : φ ∈ subf φ := self_mem_subf φ
  have hseed : ∀ x ∈ [φ ⟶ ⊥ₘ], x ∈ negClosure φ := by
    intro x hx
    have hx' : x = (φ ⟶ ⊥ₘ) := by simpa using hx
    rw [hx']
    exact neg_mem_negClosure hφsub
  obtain ⟨Δ, hmax, hsub⟩ := lindenbaum hseed (consistent_singleton_neg h)
  intro hval
  have hw : Forces (canonicalFrame φ) (canV φ) ⟨Δ, hmax⟩ φ :=
    hval (canonicalFrame φ) (canV φ) ⟨Δ, hmax⟩
  have hmem : φ ∈ Δ := (truth_lemma φ hφsub ⟨Δ, hmax⟩).mpr hw
  exact hmax.consistent (PDeriv.mp (.hyp (hsub _ (by simp))) (.hyp hmem))

/-- **The headline: GL proves exactly the frame-valid formulas.**
Soundness is S20 `valid_of_GL_proves`; completeness is the canonical
finite model above. -/
theorem GL_iff_valid (φ : GLFormula) : GL_proves φ ↔ Valid φ :=
  ⟨valid_of_GL_proves, fun hv =>
    Classical.byContradiction fun hn => completeness hn hv⟩

#check @truth_lemma
#check @completeness
#check @GL_iff_valid

end GodelSecondCanonical

#print axioms GodelSecondCanonical.GL_iff_valid
