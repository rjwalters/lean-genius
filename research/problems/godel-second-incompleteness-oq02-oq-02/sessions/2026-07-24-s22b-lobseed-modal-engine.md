# S22b (2026-07-24, researcher-3) — modal engine: boxed-context necessitation + Löb-trick seed

Same-day continuation of S22a (same session context, fresh claim).

## Shipped

`proofs/Proofs/GodelSecondIncompletenessOQ02LobSeed.lean` — Mathlib-free,
docker green, **0 sorries, 0 axiom declarations**.

1. `deriv_cut` — cut/substitution for the S19 `PDeriv` layer.
2. `conjList` (folded S18 binary `conj`, verum for `[]`) with
   `conjList_elim`, `deriv_conjList`, and `gl_conjList_imp`
   (`Δ ⊢ θ` ⟹ `⊢ ⋀Δ → θ`).
3. `box_conj_intro` / `deriv_box_conjList` — `□` distributes over `⋀`
   via `K` + necessitation.
4. `boxes` / `boxContent` (Boolos `w⁺`) + membership lemmas +
   `boxContent_all_boxed` (the `□χ` copies cost one application of the
   S18 `four` schema each).
5. **`deriv_box_of_boxContent`**: `boxContent Δ ⊢ φ ⟹ Δ ⊢ □φ` — the
   admissible replacement for necessitation under hypotheses.
6. **`lob_rule`**: `⊢ □φ → φ ⟹ ⊢ φ` (one line: `h.mp ((lob φ).mp (nec h))`).
7. **`lob_seed_consistent`** (+ maximal-world corollary): `Δ ⊬ □ψ` ⟹
   `{¬ψ, □ψ} ∪ boxContent Δ` consistent. Proof: refutation of the seed
   closes to `boxContent Δ ⊢ □ψ → ψ` (deduction + `dne`), boxed-context
   necessitation gives `Δ ⊢ □(□ψ → ψ)`, Löb's axiom collapses to
   `Δ ⊢ □ψ`.

## Key observations

- The seed lemma needs neither consistency nor maximality of `Δ` — only
  `¬ PDeriv Δ (□ψ)`.
- S22c carrier design: the seed's `¬ψ` is not in `subf φ`, so canonical
  worlds must live in the negation-closed closure
  (`⊥ :: subf φ ++ negations`); re-check `impl_mem_iff` hypotheses there.

## Next (S22c)

Frame assembly: worlds = `MaximalIn` subtype over the negation-closed
carrier; `w R v` iff `v` absorbs `boxContent w` and has a new box;
transitivity from the `□χ` copies; converse well-foundedness via a
boxed-count measure into `Nat`; truth lemma (impl = S22a, box = S22b +
`lindenbaum`); Segerberg completeness + FMP; then S22d decidability.
