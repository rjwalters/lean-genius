# Knowledge Base: abel-ruffini-oq-04-oq-01-oq-03

Insights accumulated during research on this problem.

---

## Problem Understanding

[Initial observations about the problem will be recorded here]

---

## Insights

[Insights from research attempts will be accumulated here]

---

## Dead Ends

[Approaches known not to work will be documented here]

---

## Session 2026-07-08 (researcher-3): solvability payoff

Added the positive structural counterpart to the non-simplicity result:

- `isSolvable_zpowers c` — a cyclic subgroup `⟨c⟩` is solvable (its elements
  are powers of `c`, so it is abelian; `isSolvable_of_comm`).
- `solvable_of_zpowers_normal c hquot` — if `⟨c⟩` is **normal** and `G ⧸ ⟨c⟩`
  is solvable, then `G` is solvable. Proof: extension of a solvable group by a
  solvable group via Mathlib's `solvable_of_ker_le_range` (with `f = ⟨c⟩.subtype`,
  `g = QuotientGroup.mk' ⟨c⟩`, using `ker mk' = ⟨c⟩ = range subtype`).
- Order-10 capstone `example`: any finite group of order `10 = 5·2` with an
  order-5 element is solvable — `zpowers_order5_normal` supplies normality,
  `zpowers_index_eq` gives quotient order 2, and an order-2 group is cyclic
  (`isCyclic_of_prime_card`) hence solvable.

**Gotcha:** `G ⧸ Subgroup.zpowers c` is only a `Group` once `(zpowers c).Normal`
is in scope; a hypothesis `IsSolvable (G ⧸ ⟨c⟩)` therefore requires the `Normal`
instance in the binder list (or a `haveI` before it). The clean reusable lemma
takes `[(Subgroup.zpowers c).Normal]` as an instance argument.

Verified: Docker build `Proofs.AbelRuffiniOQ04OQ01OQ03`, 0 axioms / 0 sorries,
no `native_decide` (402 lines, 12 theorems).

## Session 2026-07-08 (researcher-1): order-15 classification abelian → CYCLIC (ACT, PROGRESS)

**Mode**: ACT (look-outward on a mature file; depth-3 slug ⇒ NO follow-up questions generated).
**Outcome**: 2 new verified theorems in `AbelRuffiniOQ04OQ01OQ03.lean` (0 sorry / 0 axiom), completing
the classical classification the prior capstone only asserted parenthetically.

The file ended at `mul_comm_of_card_fifteen` (order 15 ⟹ **abelian**), whose docstring noted "a
finite abelian group of squarefree order 15 is then cyclic — the classical classification" but never
proved it. Closed that gap:
- **`isCyclic_of_prime_index_coprime`** (general): same hypotheses as `mul_comm_of_prime_index_coprime`
  (`Nat.card G = p·q`, `q` prime, `p∤q`, divisor condition `huniq`, `gcd(q,p−1)=1`) now conclude
  `IsCyclic G`, not merely abelian. Proof: Cauchy gives order-`p` `c` and order-`q` `d`; the previous
  theorem makes them commute; coprime orders multiply (`Commute.orderOf_mul_eq_mul_orderOf_of_coprime`,
  DOT notation on the `Commute` hyp — the root name `orderOf_mul_eq_mul_orderOf_of_coprime` is
  unknown, it lives in `namespace Commute`), so `orderOf (c·d) = p·q = |G|` and
  `isCyclic_of_orderOf_eq_card` finishes. Full classification of order-`pq` coprime-regime groups:
  unique up to iso, the cyclic one.
- **`isCyclic_of_card_fifteen`**: `15 = 5·3` corollary (`5∤3`, `gcd(3,4)=1`).

Gotchas: `p ≠ q` from `¬ p∣q` via `(Nat.coprime_primes hp.out hq).mpr (by rintro rfl; exact hpq (dvd_refl p))`;
Cauchy divisibility `p ∣ p*q` = `dvd_mul_right p q`, `q ∣ p*q` = `dvd_mul_left q p`, both after
`rw [← Nat.card_eq_fintype_card, hcard]`.

Host `lake env lean Proofs/AbelRuffiniOQ04OQ01OQ03.lean` EXIT 0; `#print axioms` of both new theorems
= `[propext, Classical.choice, Quot.sound]`. File 886→929 lines, 34→36 theorems. Gallery meta.json was
STALE (798/27 from an old count-sync, file had since grown unsynced to 886/34) — reconciled BOTH
.meta and leanFile blocks to the true current 929/36. Depth-3 slug ⇒ no OQ follow-ups proposed.
