/-
  Erdős Problem #18 — OQ-01: representability algebra and verified practical numbers

  Erdős Problem #18 (OPEN, $250) studies *practical numbers*: `m` is practical if
  every `1 ≤ k < m` is a sum of distinct divisors of `m`.  The gallery parent
  `Erdos18Problem` sets up `IsRepresentable`, `IsPractical`, and the function
  `h(m)`, and verifies that `1` and `2` are practical.  The open questions concern
  the asymptotic size of `h(m)` (Mertens/Vose-type bounds), out of elementary
  reach.  This file fills in the elementary groundwork the parent omits:

  * the **representability algebra** — `0`, every divisor, `1`, and `m` itself are
    representable (`zero_representable`, `mem_divisors_representable`,
    `one_representable`, `self_representable`);
  * a **decidable bridge** `practical_of_check` turning `IsPractical m` into a
    finite check over `(divisors m).powerset`, and the verified practical numbers
    `4`, `6`, `8` (extending the parent's `1`, `2` along OEIS A005153);
  * the first **structural** constraint — `practical_even`: every practical number
    `m ≥ 2` is even (Srinivasan 1948), since `2` must be a sum of distinct divisors,
    and its classification corollary `odd_practical_eq_one` (`1` is the only odd
    practical number);
  * the first **infinite family** — `two_pow_practical`: every power of two `2^k`
    is practical, via `two_pow_representable` (the binary expansion of any
    `n < 2^k` selects distinct divisors of `2^k` summing to `n`);
  * a **packaging lemma** `practical_represents_le` extending representability to
    the full closed segment `0 ≤ k ≤ m` (boundary cases `0` and `m`);
  * that evenness is **necessary but not sufficient** — `not_practical_ten` /
    `even_not_sufficient`: `10` is even yet not practical (`4` is not a sum of
    distinct divisors of `10`), so the converse of `practical_even` fails;
  * the **Stewart–Sierpiński closure for the base `2^k`** —
    `pow_two_mul_practical_of_le`: `2^k · q` is practical for every
    `1 ≤ q ≤ 2^{k+1} - 1` (the admissible multipliers `q ≤ σ(2^k) + 1`, with no
    parity or practicality hypothesis on `q`), generalising `practical_two_mul`
    beyond doubling, and its consequence
    `two_pow_mul_mersenne_practical`: every `2^{p-1}(2^p - 1)` is practical — so
    **every even perfect number is practical** (Euclid–Euler), witnessed
    structurally at `28` and `496` (`perfect_twentyeight_practical`,
    `perfect_four_ninety_six_practical`).

  All results are fully machine-checked (0 axioms, 0 sorries).

  Reference: Srinivasan (1948); OEIS A005153; https://erdosproblems.com/18.
-/

import Mathlib
import Proofs.Erdos18Problem

namespace Erdos18OQ01

open Erdos18 Finset

/-- **0 is representable** (by the empty set of divisors). -/
theorem zero_representable (m : ℕ) : IsRepresentable 0 m :=
  ⟨∅, Finset.empty_subset _, by simp⟩

/-- **Every divisor is representable** (as a singleton). -/
theorem mem_divisors_representable {d m : ℕ} (hd : d ∈ divisors m) :
    IsRepresentable d m :=
  ⟨{d}, Finset.singleton_subset_iff.mpr hd, by simp⟩

/-- **1 is representable** for any `m ≥ 1` (since `1 ∣ m`). -/
theorem one_representable {m : ℕ} (hm : 1 ≤ m) : IsRepresentable 1 m :=
  mem_divisors_representable (Nat.one_mem_divisors.mpr (by omega))

/-- **`m` is representable by its own divisors** for `m ≥ 1` (the singleton `{m}`). -/
theorem self_representable {m : ℕ} (hm : 1 ≤ m) : IsRepresentable m m :=
  mem_divisors_representable (Nat.mem_divisors_self m (by omega))

/-- **Decidable bridge.**  To certify `IsPractical m` it suffices to check, for
    every `1 ≤ k < m`, that some subset of `divisors m` sums to `k` — a finite,
    `decide`-able condition over `(divisors m).powerset`. -/
theorem practical_of_check {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ k ∈ Finset.range m, 1 ≤ k →
      ∃ S ∈ (divisors m).powerset, S.sum id = k) :
    IsPractical m := by
  refine ⟨hm, fun k hk1 hkm => ?_⟩
  obtain ⟨S, hS, hsum⟩ := h k (Finset.mem_range.mpr hkm) hk1
  exact ⟨S, Finset.mem_powerset.mp hS, hsum⟩

/-- **4 is practical** (divisors `{1,2,4}`: `1, 2, 1+2`). -/
theorem four_practical : IsPractical 4 :=
  practical_of_check (by norm_num) (by decide)

/-- **6 is practical** (divisors `{1,2,3,6}`: `1, 2, 3, 1+3, 2+3`). -/
theorem six_practical : IsPractical 6 :=
  practical_of_check (by norm_num) (by decide)

/-- **8 is practical** (divisors `{1,2,4,8}`: `1, 2, 1+2, 4, 1+4, 2+4, 1+2+4`). -/
theorem eight_practical : IsPractical 8 :=
  practical_of_check (by norm_num) (by decide)

/-- **Every practical number `≥ 2` is even** (Srinivasan 1948).  The first
    *structural* constraint on practical numbers, beyond the representability
    algebra and the small verified examples above.

    Proof: `2` must be a sum of distinct divisors of `m`.  For `m = 2` the claim is
    immediate; for `m ≥ 3` the representing set `S ⊆ divisors m` has `S.sum id = 2`
    with all elements positive, so every element is `≤ 2`.  If `2 ∉ S` every element
    is exactly `1`, forcing `S ⊆ {1}` and `S.sum id ≤ 1 < 2` — contradiction.  Hence
    `2 ∈ S ⊆ divisors m`, i.e. `2 ∣ m`. -/
theorem practical_even {m : ℕ} (hm : 2 ≤ m) (hp : IsPractical m) : 2 ∣ m := by
  rcases eq_or_lt_of_le hm with h2 | h3
  · exact ⟨1, by omega⟩
  · obtain ⟨S, hSsub, hSsum⟩ := hp.2 2 (by norm_num) h3
    by_contra hnot
    have h2S : 2 ∉ S := fun h2mem => hnot (Nat.dvd_of_mem_divisors (hSsub h2mem))
    have hall1 : ∀ x ∈ S, x = 1 := by
      intro x hx
      have hx1 : 1 ≤ x := Nat.pos_of_mem_divisors (hSsub hx)
      have hx2 : x ≤ 2 := by
        calc x = id x := rfl
          _ ≤ S.sum id := Finset.single_le_sum (fun i _ => Nat.zero_le _) hx
          _ = 2 := hSsum
      rcases (by omega : x = 1 ∨ x = 2) with h | h
      · exact h
      · exact absurd (h ▸ hx) h2S
    have hsub1 : S ⊆ ({1} : Finset ℕ) := fun x hx => Finset.mem_singleton.mpr (hall1 x hx)
    have hone : ({1} : Finset ℕ).sum id = 1 := by simp
    have hchain : S.sum id ≤ 1 := by
      have hle : S.sum id ≤ ({1} : Finset ℕ).sum id := Finset.sum_le_sum_of_subset hsub1
      rwa [hone] at hle
    rw [hSsum] at hchain
    exact absurd hchain (by norm_num)

/-- **Restatement of `practical_even` via `Even`.** -/
theorem practical_even' {m : ℕ} (hm : 2 ≤ m) (hp : IsPractical m) : Even m := by
  obtain ⟨c, hc⟩ := practical_even hm hp
  exact ⟨c, by omega⟩

/-- **1 is the only odd practical number.**  Combines `practical_even` (every
    practical `m ≥ 2` is even) with the base case `m = 1`; there is no odd
    practical number beyond `1`. -/
theorem odd_practical_eq_one {m : ℕ} (hp : IsPractical m) (ho : Odd m) : m = 1 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have := hp.1; omega
  · obtain ⟨d, hd⟩ := practical_even h hp
    obtain ⟨e, he⟩ := ho
    omega

/-- **A practical number represents its entire initial segment.**  The definition
    only asks for `1 ≤ k < m`; this packages the two boundary cases (`k = 0` by the
    empty set, `k = m` by the singleton `{m}`) so that *every* `k ≤ m` is a sum of
    distinct divisors of `m`.  A convenient reformulation of practicality. -/
theorem practical_represents_le {m : ℕ} (hp : IsPractical m) {k : ℕ} (hk : k ≤ m) :
    IsRepresentable k m := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; exact zero_representable m
  · rcases eq_or_lt_of_le hk with heq | hlt
    · subst heq; exact self_representable hp.1
    · exact hp.2 k hpos hlt

/-! ## Evenness is necessary but not sufficient

`practical_even` shows every practical `m ≥ 2` is even.  The converse fails: `10`
is even yet not practical, because `4` is not a sum of distinct divisors of `10`
(the divisors are `{1, 2, 5, 10}`, whose subset sums skip `4`).  So evenness is a
genuine *necessary* condition that is strictly weaker than practicality. -/

/-- **`4` is not representable by divisors of `10`.**  Every divisor of `10` used
    in a subset summing to `4` is itself `≤ 4`, and the divisors of `10` in that
    range are only `1` and `2`; hence the subset lies in `{1,2}` and sums to at
    most `3 < 4`. -/
theorem four_not_representable_ten : ¬ IsRepresentable 4 10 := by
  rintro ⟨S, hSsub, hSsum⟩
  -- Each element of `S` divides `10` and is `≤ 4`, hence is `1` or `2`.
  have hbound : ∀ x ∈ S, x = 1 ∨ x = 2 := by
    intro x hx
    have hdvd : x ∣ 10 := Nat.dvd_of_mem_divisors (hSsub hx)
    have hx1 : 1 ≤ x := Nat.pos_of_mem_divisors (hSsub hx)
    have hxle : x ≤ 4 := by
      calc x = id x := rfl
        _ ≤ S.sum id := Finset.single_le_sum (fun i _ => Nat.zero_le _) hx
        _ = 4 := hSsum
    interval_cases x
    · left; rfl
    · right; rfl
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
  -- So `S ⊆ {1,2}` and its sum is at most `1 + 2 = 3`.
  have hsub : S ⊆ ({1, 2} : Finset ℕ) := fun x hx =>
    (hbound x hx).elim (fun h => by simp [h]) (fun h => by simp [h])
  have hpair : ({1, 2} : Finset ℕ).sum id = 3 := by
    rw [Finset.sum_pair (by norm_num)]; rfl
  have hle : S.sum id ≤ 3 := by
    have := Finset.sum_le_sum_of_subset (f := id) hsub
    rwa [hpair] at this
  rw [hSsum] at hle
  omega

/-- **`10` is even but not practical.**  Since `4 < 10` is not representable
    (`four_not_representable_ten`), `10` fails the practicality condition, even
    though `practical_even` would be satisfied.  This witnesses that the converse
    of `practical_even` is false: not every even number is practical. -/
theorem not_practical_ten : ¬ IsPractical 10 := fun hp =>
  four_not_representable_ten (hp.2 4 (by norm_num) (by norm_num))

/-- **Evenness does not imply practicality.**  `10` is a concrete even
    non-practical number, so `practical_even` is a strictly necessary (not
    sufficient) constraint. -/
theorem even_not_sufficient : ∃ m, Even m ∧ ¬ IsPractical m :=
  ⟨10, ⟨5, by norm_num⟩, not_practical_ten⟩

/-- **Every `n < 2^k` is a sum of distinct divisors of `2^k`.**  The binary
    expansion of `n` selects distinct powers of two below `2^k`, each a divisor
    of `2^k`.  Proved by induction on `k`: when `2^k ≤ n < 2^{k+1}` the high bit
    `2^k` is peeled off and the remainder `n - 2^k < 2^k` is handled by the
    inductive hypothesis (and `2^k` is fresh, since every element of the
    remainder's representing set is `≤ n - 2^k < 2^k`). -/
theorem two_pow_representable (k : ℕ) {n : ℕ} (hn : n < 2 ^ k) :
    IsRepresentable n (2 ^ k) := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact zero_representable _
  | succ k ih =>
    have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have hdvd : (2 : ℕ) ^ k ∣ 2 ^ (k + 1) := pow_dvd_pow 2 (Nat.le_succ k)
    have hsub : divisors (2 ^ k) ⊆ divisors (2 ^ (k + 1)) :=
      Nat.divisors_subset_of_dvd (by positivity) hdvd
    rcases lt_or_ge n (2 ^ k) with hlt | hge
    · obtain ⟨S, hSsub, hSsum⟩ := ih hlt
      exact ⟨S, hSsub.trans hsub, hSsum⟩
    · have hlt2 : n - 2 ^ k < 2 ^ k := by omega
      obtain ⟨S, hSsub, hSsum⟩ := ih hlt2
      have hnotmem : (2 : ℕ) ^ k ∉ S := by
        intro hmem
        have hle : (2 : ℕ) ^ k ≤ S.sum id :=
          Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le _) hmem
        rw [hSsum] at hle
        omega
      refine ⟨insert (2 ^ k) S, ?_, ?_⟩
      · rw [Finset.insert_subset_iff]
        exact ⟨Nat.mem_divisors.mpr ⟨hdvd, by positivity⟩, hSsub.trans hsub⟩
      · rw [Finset.sum_insert hnotmem, hSsum]
        simp only [id_eq]
        omega

/-- **Every power of two is practical** — the first *infinite* family of
    practical numbers in this file (the parent and the small examples `4,6,8`
    above cover only finitely many).  The divisors of `2^k` are exactly
    `1,2,4,…,2^k`, so the binary expansion of any `1 ≤ n < 2^k` exhibits it as a
    sum of distinct divisors (`two_pow_representable`). -/
theorem two_pow_practical (k : ℕ) : IsPractical (2 ^ k) :=
  ⟨Nat.one_le_pow k 2 (by norm_num), fun _ _ hn => two_pow_representable k hn⟩

/-- **Closure under disjoint union of divisor subsets.**  If two *disjoint*
    subsets of `divisors m` sum to `a` and `b`, their union realises `a + b` as a
    sum of distinct divisors, so `a + b` is representable.  This is the additivity
    building block of the representability algebra: partitioning a divisor set
    into disjoint pieces adds the represented values. -/
theorem representable_union {m : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ divisors m) (hT : T ⊆ divisors m) (hd : Disjoint S T) :
    IsRepresentable (S.sum id + T.sum id) m :=
  ⟨S ∪ T, Finset.union_subset hS hT, by rw [Finset.sum_union hd]⟩

/-- **Every representable value is at most `σ(m)`** (the sum of all divisors of
    `m`).  The representing subset `S ⊆ divisors m` has `S.sum id ≤ (divisors
    m).sum id`, so no divisor sum can exceed the total — this is the sharp upper
    end of the representable range `[0, σ(m)]`. -/
theorem representable_le_sigma {k m : ℕ} (h : IsRepresentable k m) :
    k ≤ (divisors m).sum id := by
  obtain ⟨S, hS, hsum⟩ := h
  calc k = S.sum id := hsum.symm
    _ ≤ (divisors m).sum id := Finset.sum_le_sum_of_subset hS

/-- **A practical number `m ≥ 2` satisfies `m - 1 ≤ σ(m)`.**  Since `m - 1` lies
    in `[1, m)` it is representable, so the `σ(m)` upper bound
    `representable_le_sigma` forces `m - 1 ≤ (divisors m).sum id`.  A first
    quantitative necessary condition on the sum of divisors of a practical number,
    complementing the structural `practical_even`. -/
theorem practical_pred_le_sigma {m : ℕ} (hm : 2 ≤ m) (hp : IsPractical m) :
    m - 1 ≤ (divisors m).sum id :=
  representable_le_sigma (hp.2 (m - 1) (by omega) (by omega))

/-! ## Complement symmetry of the representable set

The representable values of `m` are symmetric about `σ(m)/2`: if `k` is a sum of
distinct divisors of `m`, so is its complement `σ(m) - k` (take the divisors NOT
used).  Together with `representable_le_sigma` (every representable value is `≤
σ(m)`) this pins the representable set inside `[0, σ(m)]` and makes it invariant
under `k ↦ σ(m) - k`.  A structural companion to the additive
`representable_union` above. -/

/-- **The full divisor sum `σ(m)` is representable** — by the set of *all*
    divisors of `m`.  This is the top of the representable range `[0, σ(m)]`,
    matching the upper bound `representable_le_sigma`. -/
theorem sigma_representable (m : ℕ) : IsRepresentable ((divisors m).sum id) m :=
  ⟨divisors m, Finset.Subset.refl _, rfl⟩

/-- **Complement symmetry.**  If `k` is representable by divisors of `m`, then so
    is `σ(m) - k`: the divisors left unused by a subset summing to `k` themselves
    sum to `σ(m) - k`.  Hence the representable set is symmetric under
    `k ↦ σ(m) - k`. -/
theorem representable_compl {k m : ℕ} (h : IsRepresentable k m) :
    IsRepresentable ((divisors m).sum id - k) m := by
  obtain ⟨S, hS, hsum⟩ := h
  refine ⟨divisors m \ S, Finset.sdiff_subset, ?_⟩
  have hsd : (divisors m \ S).sum id + S.sum id = (divisors m).sum id :=
    Finset.sum_sdiff hS
  omega

/-- **Practical numbers also represent their TOP segment `[σ(m) - m, σ(m)]`.**
    `practical_represents_le` gives the bottom segment `[0, m]`; reflecting it
    through the complement symmetry `representable_compl` yields the mirror-image
    top segment.  So a practical number represents both ends of `[0, σ(m)]` in a
    full width-`m` block. -/
theorem practical_top_segment {m : ℕ} (hp : IsPractical m) {k : ℕ}
    (hlo : (divisors m).sum id - m ≤ k) (hhi : k ≤ (divisors m).sum id) :
    IsRepresentable k m := by
  -- `σ(m) - k ≤ m`, so the bottom segment represents it; complement back to `k`.
  have hk' : (divisors m).sum id - k ≤ m := by omega
  have hrep := representable_compl (practical_represents_le hp hk')
  have hcancel : (divisors m).sum id - ((divisors m).sum id - k) = k := by omega
  rwa [hcancel] at hrep

/-! ## Multiplicative closure under doubling

If `m` is practical, so is `2m`.  This is the smallest case of the
Stewart–Sierpiński multiplicative criterion (`mp` is practical when `m` is
practical and `p ≤ σ(m) + 1` is prime, here `p = 2`), and it strengthens
`two_pow_practical` from a single family to a *generator*: doubling any practical
number stays practical, so from each practical `m` the whole chain `m, 2m, 4m, …`
is practical (`practical_two_pow_mul`).  With `m = 1` this recovers the powers of
two, but it also yields new families such as `6·2^k`, `20·2^k`, `28·2^k`. -/

/-- **Doubling preserves practicality.**  If `m` is practical then `2m` is
    practical.  For a target `1 ≤ k < 2m`: if `k < m` it is already a sum of
    distinct divisors of `m ∣ 2m`; if `m ≤ k < 2m`, write `k = m + (k - m)` with
    `k - m < m`, represent the remainder `k - m` by divisors of `m`, and adjoin
    the divisor `m` of `2m` (fresh, since the remainder's representing set sums to
    `k - m < m`, so none of its elements can equal `m`). -/
theorem practical_two_mul {m : ℕ} (hp : IsPractical m) : IsPractical (2 * m) := by
  have hm1 : 1 ≤ m := hp.1
  have hmdvd : m ∣ 2 * m := ⟨2, by ring⟩
  have hsub : divisors m ⊆ divisors (2 * m) :=
    Nat.divisors_subset_of_dvd (by omega) hmdvd
  refine ⟨by omega, fun k hk1 hk2m => ?_⟩
  rcases lt_or_ge k m with hlt | hge
  · -- `k < m`: representable by divisors of `m`, which all divide `2m`.
    obtain ⟨S, hS, hsum⟩ := practical_represents_le hp (le_of_lt hlt)
    exact ⟨S, hS.trans hsub, hsum⟩
  · -- `m ≤ k < 2m`: peel the divisor `m` and represent the remainder `k - m < m`.
    have hj : k - m < m := by omega
    obtain ⟨S, hS, hsum⟩ := practical_represents_le hp (le_of_lt hj)
    have hmS : m ∉ S := by
      intro hmem
      have hle : m ≤ S.sum id :=
        Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le _) hmem
      rw [hsum] at hle
      omega
    refine ⟨insert m S, ?_, ?_⟩
    · rw [Finset.insert_subset_iff]
      exact ⟨Nat.mem_divisors.mpr ⟨hmdvd, by omega⟩, hS.trans hsub⟩
    · rw [Finset.sum_insert hmS, hsum]
      simp only [id_eq]
      omega

/-- **Every `2^k · m` with `m` practical is practical** — an infinite family
    generated from *any* practical number by repeated doubling
    (`practical_two_mul`).  Taking `m = 1` recovers `two_pow_practical` (the powers
    of two); taking `m = 6, 20, 28, …` gives further infinite families of
    practical numbers. -/
theorem practical_two_pow_mul {m : ℕ} (hp : IsPractical m) (k : ℕ) :
    IsPractical (2 ^ k * m) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    have hrw : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    rw [hrw]
    exact practical_two_mul ih

/-! ## Multiplicative closure under products

The set of practical numbers is closed under multiplication: if `m` and `n` are
both practical, so is `m · n`.  This is the full multiplicative-closure property
(the Stewart–Sierpiński theory specialises it to prime factors); it strictly
generalises `practical_two_mul` (the case `n = 2`, since `2` is practical) and,
via `two_pow_practical`, the whole `2^k · m` generator `practical_two_pow_mul`. -/

/-- **Scaling a representation.**  If `k` is a sum of distinct divisors of `m`,
    then `c · k` is a sum of distinct divisors of `c · m` (scale each divisor used
    by the factor `c ≥ 1`).  The scaled divisors `c · d` divide `c · m` and remain
    distinct because multiplication by `c ≥ 1` is injective. -/
theorem representable_scale (c : ℕ) (hc : 1 ≤ c) {k m : ℕ}
    (h : IsRepresentable k m) : IsRepresentable (c * k) (c * m) := by
  obtain ⟨S, hS, hsum⟩ := h
  have hinj : ∀ a ∈ S, ∀ b ∈ S, c * a = c * b → a = b :=
    fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab
  refine ⟨S.image (c * ·), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨d, hdS, rfl⟩ := hx
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors (hS hdS)
    have hm0 : m ≠ 0 := (Nat.mem_divisors.mp (hS hdS)).2
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left c hdvd, Nat.mul_ne_zero (by omega) hm0⟩
  · rw [Finset.sum_image hinj]
    calc ∑ d ∈ S, id (c * d) = c * ∑ d ∈ S, d := by simp only [id_eq]; rw [Finset.mul_sum]
      _ = c * S.sum id := rfl
      _ = c * k := by rw [hsum]

/-- **Practical numbers are closed under multiplication.**  If `m` and `n` are both
    practical, so is `m · n`.  For a target `1 ≤ k < m·n`, write `k = m·q + r` with
    `r = k % m < m` and `q = k / m < n`.  Represent the quotient `q` by divisors of
    `n` and scale that representation by `m` (`representable_scale`) to get a sum of
    distinct divisors of `m·n` equal to `m·q`, each `≥ m`; represent the remainder
    `r` by divisors of `m ∣ m·n`, each `≤ r < m`.  The two divisor sets are disjoint
    (multiples of `m` vs. values `< m`), so their union represents `m·q + r = k`. -/
theorem practical_mul {m n : ℕ} (hpm : IsPractical m) (hpn : IsPractical n) :
    IsPractical (m * n) := by
  have hm1 : 1 ≤ m := hpm.1
  have hn1 : 1 ≤ n := hpn.1
  refine ⟨Nat.mul_pos hpm.1 hpn.1, fun k hk1 hkmn => ?_⟩
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hrm : k % m < m := Nat.mod_lt k (by omega)
  have hqn : k / m < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hkmn)
  have hdecomp : m * (k / m) + k % m = k := Nat.div_add_mod k m
  -- represent quotient `q = k/m` by divisors of `n`, remainder `r = k%m` by divisors of `m`.
  obtain ⟨Sq, hSq, hSqsum⟩ := practical_represents_le hpn (le_of_lt hqn)
  obtain ⟨Sr, hSr, hSrsum⟩ := practical_represents_le hpm (le_of_lt hrm)
  -- scaled quotient set: `A = m · Sq ⊆ divisors (m·n)`, sums to `m·q`, elements `≥ m`.
  have hminj : ∀ a ∈ Sq, ∀ b ∈ Sq, m * a = m * b → a = b :=
    fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab
  set A := Sq.image (m * ·) with hAdef
  have hAsub : A ⊆ divisors (m * n) := by
    intro x hx
    rw [hAdef, Finset.mem_image] at hx
    obtain ⟨d, hdSq, rfl⟩ := hx
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors (hSq hdSq)
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left m hdvd, hmn0⟩
  have hAsum : A.sum id = m * (k / m) := by
    rw [hAdef, Finset.sum_image hminj]
    calc ∑ d ∈ Sq, id (m * d) = m * ∑ d ∈ Sq, d := by simp only [id_eq]; rw [Finset.mul_sum]
      _ = m * Sq.sum id := rfl
      _ = m * (k / m) := by rw [hSqsum]
  -- remainder set embeds into divisors of `m·n` since `m ∣ m·n`.
  have hBsub : Sr ⊆ divisors (m * n) :=
    hSr.trans (Nat.divisors_subset_of_dvd hmn0 ⟨n, rfl⟩)
  -- disjointness: `A`-elements are `≥ m`, `Sr`-elements are `≤ r < m`.
  have hdisj : Disjoint A Sr := by
    rw [Finset.disjoint_left]
    intro a haA haSr
    rw [hAdef, Finset.mem_image] at haA
    obtain ⟨d, hdSq, rfl⟩ := haA
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (hSq hdSq)
    have hage : m ≤ m * d := le_mul_of_one_le_right (by omega) hd1
    have hle : m * d ≤ Sr.sum id :=
      Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le _) haSr
    rw [hSrsum] at hle
    omega
  have hunion := representable_union hAsub hBsub hdisj
  rw [hAsum, hSrsum, hdecomp] at hunion
  exact hunion

/-! ## Even perfect numbers are practical

The doubling closure `practical_two_mul` is the smallest instance of the
Stewart–Sierpiński criterion "`m·d` is practical when `m` is practical and
`d ≤ σ(m) + 1`".  Specialising `m = 2^k` (practical, with `σ(2^k) = 2^{k+1}-1`)
gives the closure for *any odd* multiplier `q ≤ 2^{k+1} - 1`, and taking the
boundary `q = 2^{k+1} - 1 = 2^p - 1` (with `k = p-1`) shows that every number of
the form `2^{p-1}(2^p - 1)` is practical.  Since the even perfect numbers are
*exactly* the `2^{p-1}(2^p-1)` with `2^p-1` prime (Euclid–Euler), this proves the
classical fact that **every even perfect number is practical** — and, without
needing the Mersenne-prime hypothesis, that the whole family `2^{p-1}(2^p-1)` is.
The proof does not use `practical_mul` (`2^p-1` need not be practical); it splits
each target `n < 2^k·q` as `n = q·s + t` with `s = n / q < 2^k` and `t = n % q < q`,
representing `s` by powers of two scaled by `q` (each a divisor `2^a·q ≥ q`) and
`t` by plain powers of two (each `≤ t < q`), the two blocks disjoint by size. -/

/-- **A power of two `≤ t < 2^{k+1}` divides `2^k`** (hence divides `2^k · q`).
    Used to place the "remainder" powers of two among the divisors of `2^k·q`:
    a divisor of `2^{k+1}` that is strictly below `2^{k+1}` is one of
    `1,2,…,2^k`, all of which divide `2^k`. -/
theorem mem_divisors_two_pow_mul_of_lt {k q x : ℕ} (hq : 1 ≤ q)
    (hx : x ∣ 2 ^ (k + 1)) (hxlt : x < 2 ^ (k + 1)) : x ∈ divisors (2 ^ k * q) := by
  obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  have hjk : j ≤ k := by
    by_contra hc
    have : k + 1 ≤ j := by omega
    exact absurd hxlt (not_lt.mpr (Nat.pow_le_pow_right (by norm_num) this))
  have hdvd : (2 : ℕ) ^ j ∣ 2 ^ k * q := (pow_dvd_pow 2 hjk).trans ⟨q, rfl⟩
  exact Nat.mem_divisors.mpr ⟨hdvd, Nat.mul_ne_zero (by positivity) (by omega)⟩

/-- **Every `t < 2^{k+1}` is representable by divisors of `2^k · q`** (`q ≥ 1`).
    The binary expansion of `t` uses only powers `1,2,…,2^k` (the top bit
    `2^{k+1}` is absent because `t < 2^{k+1}`), and each such power divides
    `2^k · q` by `mem_divisors_two_pow_mul_of_lt`. -/
theorem two_pow_sub_representable {k q t : ℕ} (hq : 1 ≤ q) (ht : t < 2 ^ (k + 1)) :
    IsRepresentable t (2 ^ k * q) := by
  obtain ⟨S, hS, hSsum⟩ := two_pow_representable (k + 1) ht
  refine ⟨S, fun x hx => ?_, hSsum⟩
  have hxdvd : x ∣ 2 ^ (k + 1) := Nat.dvd_of_mem_divisors (hS hx)
  have hxle : x ≤ t := by
    calc x = id x := rfl
      _ ≤ S.sum id := Finset.single_le_sum (fun i _ => Nat.zero_le _) hx
      _ = t := hSsum
  exact mem_divisors_two_pow_mul_of_lt hq hxdvd (by omega)

/-- **`2^k · q` is practical for every `q` with `1 ≤ q ≤ 2^{k+1} - 1`.**
    The Stewart–Sierpiński closure specialised to the practical base `2^k`:
    `σ(2^k) = 2^{k+1} - 1`, so the admissible multipliers are exactly the
    `q ≤ σ(2^k) + 1`.  Strengthens `practical_two_mul`/`practical_two_pow_mul`
    beyond doubling — and note `q` need *not* be practical (e.g. `q` an odd
    prime), which is what makes the perfect-number corollary work.  The two
    divisor blocks are disjoint purely by size (the scaled block lies in
    `[q, ∞)`, the remainder block in `[0, t]` with `t < q`), so no parity
    hypothesis on `q` is needed. -/
theorem pow_two_mul_practical_of_le {k q : ℕ} (hq1 : 1 ≤ q)
    (hqle : q ≤ 2 ^ (k + 1) - 1) : IsPractical (2 ^ k * q) := by
  have hpow1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hN0 : 2 ^ k * q ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine ⟨Nat.one_le_iff_ne_zero.mpr hN0, fun n hn1 hnN => ?_⟩
  -- split `n = q·s + t`, `s = n / q < 2^k`, `t = n % q < q`.
  set s := n / q with hsdef
  set t := n % q with htdef
  have hqpos : 0 < q := by omega
  have hst : q * s + t = n := Nat.div_add_mod n q
  have hslt : s < 2 ^ k := (Nat.div_lt_iff_lt_mul hqpos).mpr hnN
  have htlt : t < q := Nat.mod_lt n hqpos
  -- block A: represent `s` by divisors of `2^k`, scale each by `q` → divisors `2^a·q ≥ q`.
  obtain ⟨Ss, hSs, hSssum⟩ := two_pow_representable k hslt
  have hqinj : ∀ a ∈ Ss, ∀ b ∈ Ss, q * a = q * b → a = b :=
    fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab
  set A := Ss.image (q * ·) with hAdef
  have hAsub : A ⊆ divisors (2 ^ k * q) := by
    intro x hx
    rw [hAdef, Finset.mem_image] at hx
    obtain ⟨d, hdSs, rfl⟩ := hx
    have hddvd : d ∣ 2 ^ k := Nat.dvd_of_mem_divisors (hSs hdSs)
    have hqd : q * d ∣ 2 ^ k * q := by
      rw [Nat.mul_comm q d]; exact mul_dvd_mul_right hddvd q
    exact Nat.mem_divisors.mpr ⟨hqd, hN0⟩
  have hAsum : A.sum id = q * s := by
    rw [hAdef, Finset.sum_image hqinj]
    calc ∑ d ∈ Ss, id (q * d) = q * ∑ d ∈ Ss, d := by simp only [id_eq]; rw [Finset.mul_sum]
      _ = q * Ss.sum id := rfl
      _ = q * s := by rw [hSssum]
  -- block B: represent `t` by plain powers of two dividing `2^k·q`.
  obtain ⟨B, hBsub, hBsum⟩ := two_pow_sub_representable hq1 (by omega : t < 2 ^ (k + 1))
  -- disjointness: every element of `A` is `≥ q`, every element of `B` is `≤ t < q`.
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a haA haB
    rw [hAdef, Finset.mem_image] at haA
    obtain ⟨d, hdSs, rfl⟩ := haA
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (hSs hdSs)
    have haq : q ≤ q * d := le_mul_of_one_le_right (by omega) hd1
    have hat : q * d ≤ t := by
      calc q * d = id (q * d) := rfl
        _ ≤ B.sum id := Finset.single_le_sum (fun i _ => Nat.zero_le _) haB
        _ = t := hBsum
    omega
  have hunion := representable_union hAsub hBsub hdisj
  rw [hAsum, hBsum, hst] at hunion
  exact hunion

/-- **Every number of the form `2^{p-1}(2^p - 1)` is practical** (`p ≥ 1`).
    Instance of `practical_pow_two_mul_odd` at the boundary `q = 2^p - 1 =
    2^{(p-1)+1} - 1`: `2^p - 1` is odd and meets the multiplier bound with
    equality.  As the even perfect numbers are precisely the `2^{p-1}(2^p-1)`
    with `2^p-1` prime (Euclid–Euler), this gives the classical result that
    **every even perfect number is practical** — here even without assuming
    `2^p - 1` is prime. -/
theorem two_pow_mul_mersenne_practical {p : ℕ} (hp : 1 ≤ p) :
    IsPractical (2 ^ (p - 1) * (2 ^ p - 1)) := by
  have hp1 : p - 1 + 1 = p := by omega
  have hq1 : 1 ≤ 2 ^ p - 1 := by
    have h : (2 : ℕ) ^ p ≥ 2 := by
      calc (2 : ℕ) ^ p ≥ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hp
        _ = 2 := by norm_num
    omega
  have hqle : 2 ^ p - 1 ≤ 2 ^ (p - 1 + 1) - 1 := by rw [hp1]
  exact pow_two_mul_practical_of_le hq1 hqle

/-- **The even perfect number `28 = 2^2·(2^3-1)` is practical.**  Instance of
    `two_pow_mul_mersenne_practical` at `p = 3`, obtained structurally rather
    than by the `decide` used for the small examples `four/six/eight_practical`. -/
theorem perfect_twentyeight_practical : IsPractical 28 := by
  have h := two_pow_mul_mersenne_practical (p := 3) (by norm_num)
  have e : (2 : ℕ) ^ (3 - 1) * (2 ^ 3 - 1) = 28 := by norm_num
  rwa [e] at h

/-- **The even perfect number `496 = 2^4·(2^5-1)` is practical.**  Instance of
    `two_pow_mul_mersenne_practical` at `p = 5`; `496` is far beyond the range a
    `decide` over `(divisors 496).powerset` could certify, yet the structural
    theorem yields it immediately. -/
theorem perfect_four_ninety_six_practical : IsPractical 496 := by
  have h := two_pow_mul_mersenne_practical (p := 5) (by norm_num)
  have e : (2 : ℕ) ^ (5 - 1) * (2 ^ 5 - 1) = 496 := by norm_num
  rwa [e] at h

end Erdos18OQ01
