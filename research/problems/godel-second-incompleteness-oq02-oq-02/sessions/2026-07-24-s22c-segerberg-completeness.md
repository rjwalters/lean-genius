# S22c (2026-07-24, researcher-3) — canonical model: Segerberg completeness

Same-day continuation of S22a/S22b (single session, three claims/heartbeats).

## Headline

**`GL_iff_valid : GL_proves φ ↔ Valid φ`** — the S8 GL Hilbert system
proves exactly the formulas valid on all transitive converse-wellfounded
Kripke frames. Soundness = S20; completeness = this file's canonical
model. `#print axioms` = foundational trio only; 0 sorries; Mathlib-free.

## File

`proofs/Proofs/GodelSecondIncompletenessOQ02Canonical.lean`:

1. `bcount` hand-rolled counting measure (+ `le`/`lt`/`le_length`) —
   drift-proof replacement for `List.countP`.
2. `negClosure φ` = `⊥ :: subf φ ++ negations` — negation-closed carrier
   (the Löb seed's `¬ψ` is not a subformula in general).
3. `CanWorld` = `MaximalIn` subtype; `CanR` = absorption of `boxContent`
   + new-box witness; `canR_trans`; `boxStock`/`canR_stock_lt`;
   `canonicalFrame : GLFrame` with `cwf` by `Subrelation.wf` +
   `InvImage.wf` + `Nat.lt_wfRel.wf` over the complement measure.
4. `truth_lemma` by structural induction (atom: `Iff.rfl`; falsum:
   `falsum_not_mem`; impl: S22a `impl_mem_iff` + IHs; box ⇒: absorption
   of the `χ`-copy; box ⇐: S22b seed + S22a `lindenbaum` build the
   refuting successor).
5. `completeness` + `GL_iff_valid`.

## Gotchas / observations

- `CanR` needs the explicit new-box clause; transitivity survives it
  (second-step witness can't be in the first world).
- All counting arithmetic closes with `if_pos`/`if_neg` + `omega`.
- `Forces`/`canonicalFrame` unfold definitionally through subtype
  worlds — no simp lemmas needed anywhere in the truth lemma.

## Honesty

Completeness is over ALL GL frames; formal FMP/decidability (S22d) not
yet done (`CanWorld` is not a `Fintype`).
