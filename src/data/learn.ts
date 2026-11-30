/**
 * Content for the /learn page.
 *
 * Everything the Learn page says lives here so it can be edited without
 * touching JSX. Conventions:
 *
 *   - Text fields may wrap code in single backticks (`like this`); the page
 *     renders those spans in a monospace style. No other markup is parsed.
 *   - `slug` is a directory name under src/data/proofs/ and becomes the link
 *     /proof/<slug>.
 *   - Every Lean excerpt is copied verbatim from `file`, starting at
 *     `startLine`. `pnpm test:learn-data` re-checks slugs, statuses and
 *     excerpts against the repository, so run it after editing this file or
 *     any Lean file quoted here. It pins exact line numbers, so it is run by
 *     hand and is not part of `make test`.
 */

export type LearnStatus = 'verified' | 'axiomatized'

/** A verbatim excerpt from a Lean file in proofs/. */
export interface LeanExcerpt {
  /** Gallery entry the excerpt belongs to (links to /proof/<slug>). */
  slug: string
  /** Title of that entry, used as link text. */
  entryTitle: string
  /** Path relative to the repository root. */
  file: string
  /** 1-based line number of the first excerpt line, as shown on the proof page. */
  startLine: number
  /** The lines themselves, joined with "\n". */
  code: string
}

export interface PrimerStep {
  id: string
  heading: string
  /** Paragraphs. */
  body: string[]
  excerpt: LeanExcerpt
}

export interface TrackEntry {
  slug: string
  title: string
  youWillLearn: string
  /** Must equal meta.status in src/data/proofs/<slug>/meta.json. */
  status: LearnStatus
  /** Something you should know before trusting or relying on the entry. */
  caveat?: string
}

export interface Track {
  id: string
  title: string
  blurb: string
  entries: TrackEntry[]
}

export interface Tactic {
  name: string
  plain: string
  /** What a mathematician would write on paper at this point. */
  analogy: string
  example: LeanExcerpt
}

export interface TrustParagraph {
  heading: string
  body: string
}

export interface ExternalResource {
  name: string
  url: string
  what: string
}

export interface LearnSection {
  id: string
  title: string
}

// ---------------------------------------------------------------------------
// Page sections (drives the table of contents and the anchor ids)
// ---------------------------------------------------------------------------

export const LEARN_SECTIONS: LearnSection[] = [
  { id: 'reading', title: 'How to read a Lean proof' },
  { id: 'start-here', title: 'Start here' },
  { id: 'tactics', title: 'Tactic glossary' },
  { id: 'verified', title: "What does 'verified' mean?" },
  { id: 'keep-learning', title: 'Keep learning' },
]

// ---------------------------------------------------------------------------
// Welcome
// ---------------------------------------------------------------------------

export const WELCOME = {
  lead:
    'This page is for you if you know some mathematics, roughly strong high school to undergraduate, and little or no Lean. It shows you how to read a formal proof, then points you to entries in the gallery that are good places to start.',
  paragraphs: [
    'Lean is a programming language in which you can state a theorem and write its proof so precisely that a computer can check every step. The proofs on this site are written in Lean and checked by it; each entry\'s status says how far that check goes. What that check does and does not guarantee is worth understanding, and there is a section on it below.',
    'The proofs and annotations on this site were produced with AI assistance and machine-checked by Lean. Lean checks the proofs; nothing checks the annotations in the same way, and they can contain mistakes. Where we know an entry has a rough edge, the note beside it on this page says so.',
  ],
}

// ---------------------------------------------------------------------------
// How to read a Lean proof
// ---------------------------------------------------------------------------

const INFINITUDE = {
  slug: 'infinitude-primes',
  entryTitle: 'Infinitude of Prime Numbers',
  file: 'proofs/Proofs/InfinitudePrimes.lean',
}
const SQRT2_AXIOMS = {
  slug: 'sqrt2-from-axioms',
  entryTitle: 'Square Root of 2 is Irrational (From Axioms)',
  file: 'proofs/Proofs/Sqrt2IrrationalFromAxioms.lean',
}
const SQRT2_MATHLIB = {
  slug: 'sqrt2-irrational',
  entryTitle: 'Irrationality of Square Roots',
  file: 'proofs/Proofs/Sqrt2Irrational.lean',
}
const ONE_PLUS_ONE = {
  slug: 'russell-1-plus-1',
  entryTitle: "Russell's 1+1=2",
  file: 'proofs/Proofs/OnePlusOne.lean',
}
const PYTHAGORAS = {
  slug: 'pythagorean-theorem',
  entryTitle: 'Pythagorean Theorem',
  file: 'proofs/Proofs/PythagoreanTheorem.lean',
}

export const PRIMER_INTRO =
  'Seven steps, each with a real excerpt from a proof on this site. Line numbers match what you see on the proof page, so you can open the entry and find the same lines.'

export const PRIMER_STEPS: PrimerStep[] = [
  {
    id: 'imports',
    heading: 'The top of the file: imports and a namespace',
    body: [
      'Every Lean file starts by saying which libraries it builds on. `import Mathlib.Data.Nat.Prime.Basic` pulls in the definition of prime numbers from Mathlib, the community library of already-proved mathematics. `import Mathlib.Tactic` pulls in the proof commands (tactics) used later. Nothing below these lines can use a fact that was not imported or proved in the file.',
      'A little further down, on line 40, `namespace InfinitudePrimes` opens a named scope, closed by `end InfinitudePrimes` on the last line. It keeps this file\'s theorem names from colliding with Mathlib\'s. Text between `/-` and `-/` is a comment for humans; Lean ignores it.',
    ],
    excerpt: {
      ...INFINITUDE,
      startLine: 1,
      code: 'import Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.Data.Nat.Factorial.Basic\nimport Mathlib.Tactic',
    },
  },
  {
    id: 'definition',
    heading: 'A definition',
    body: [
      '`def` introduces a new name. Read it left to right: `Even` takes a natural number `n` (the `(n : Nat)` means "n has type Nat") and produces a `Prop`, a statement that may be true or false. After `:=` comes the meaning: there exists a natural number k such that n = 2 * k. The `/-- ... -/` line above it is a docstring.',
      'This file defines its own `Even` instead of using Mathlib\'s, which is why it sits inside a namespace.',
    ],
    excerpt: {
      ...SQRT2_AXIOMS,
      startLine: 53,
      code: '/-- A number is even if it equals 2 * k for some k -/\ndef Even (n : Nat) : Prop := ∃ k : Nat, n = 2 * k',
    },
  },
  {
    id: 'statement',
    heading: 'A theorem statement, read as a sentence',
    body: [
      '`theorem` is followed by a name, then the statement, then `:=` and the proof. The statement is everything between the theorem\'s name and the `:=`. Bracketed items before the main colon are the givens, and what follows that colon is the claim. Ignore the proof at first and read only the statement. This one has no givens, so the claim is the whole of it: for every natural number n, there exists a natural number p such that p is prime and p > n. That is Euclid\'s theorem that the primes are unbounded.',
      'Symbols to learn first: ∀ for all, ∃ there exists, ∧ and, ∨ or, ¬ not, → implies, ↔ if and only if, ∣ divides.',
    ],
    excerpt: {
      ...INFINITUDE,
      startLine: 79,
      code: 'theorem unbounded_primes : ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p > n := by',
    },
  },
  {
    id: 'hypotheses',
    heading: 'Givens before the main colon, claim after it',
    body: [
      'The same rule, now with givens. The statement runs from the name `succ_even_is_odd` to the `:=`. The colons inside the brackets belong to the givens; the main colon is the one outside every bracket. Before it, `{n : Nat}` in curly braces is an implicit argument: Lean works out which n is meant from context. `(h : Even n)` is a hypothesis: h is a proof that n is even. After the main colon comes the claim, `Odd (n + 1)`, which Lean calls the goal. So this line says: given a proof h that n is even, n + 1 is odd.',
      'While a proof runs, Lean keeps exactly this picture: a list of named hypotheses, and a goal written after the symbol ⊢. On a proof page, click a line to see its annotation in the side panel.',
    ],
    excerpt: {
      ...SQRT2_AXIOMS,
      startLine: 72,
      code: '/-- Successor of an even number is odd -/\ntheorem succ_even_is_odd {n : Nat} (h : Even n) : Odd (n + 1) := by',
    },
  },
  {
    id: 'tactic-block',
    heading: 'What `by` means: a tactic block',
    body: [
      '`by` switches Lean into tactic mode. The indented lines after it are instructions, and each one transforms the current goal until nothing is left to prove. Read them as the steps of a written proof.',
      'Here: h says n is odd, so take k with n = 2k + 1 (`obtain`). Claim that the witness for n·n being odd is 2k² + 2k (`use`). Substitute n = 2k + 1 into the goal (`rw [hk]`). What remains is an algebraic identity, which `ring` checks. The glossary further down covers the tactics you will meet most often.',
    ],
    excerpt: {
      ...SQRT2_AXIOMS,
      startLine: 110,
      code: 'theorem odd_sq_odd {n : Nat} (h : Odd n) : Odd (n * n) := by\n  obtain ⟨k, hk⟩ := h\n  use 2 * k * k + 2 * k\n  rw [hk]\n  ring',
    },
  },
  {
    id: 'term-mode',
    heading: 'Term mode versus tactic mode',
    body: [
      'A proof does not have to use `by`. In Lean a proof is a piece of data, and you can write it down directly; this is called term mode. The angle brackets `⟨b * b, by linarith⟩` build a proof of "there exists k with a * a = 2 * k" by handing over the two things such a proof consists of: the witness `b * b`, and a proof that it works. That second part drops back into tactic mode with a small `by linarith`.',
      'The last line is also a term in disguise: `even_of_sq_even h_even` applies an earlier lemma to the fact just established, exactly like applying a function to an argument. Short proofs are often pure terms (line 64 of the same file reads `theorem zero_even : Even 0 := ⟨0, rfl⟩`); longer ones mix both styles freely.',
    ],
    excerpt: {
      ...SQRT2_AXIOMS,
      startLine: 136,
      code: 'theorem a_even_of_sq_eq_two_sq (a b : Nat) (h : a * a = 2 * b * b) : Even a := by\n  have h_even : Even (a * a) := ⟨b * b, by linarith⟩\n  exact even_of_sq_even h_even',
    },
  },
  {
    id: 'library',
    heading: 'Calling a Mathlib lemma, and what that hides',
    body: [
      'A proof can finish by naming a library theorem whose statement matches the goal. Here `exact irrational_sqrt_two` closes the goal with Mathlib\'s own proof that √2 is irrational. This is legitimate and fully checked, but the one line hides the construction of the real numbers, the definition of square root and of `Irrational`, and the argument itself.',
      'Compare the entry "Square Root of 2 is Irrational (From Axioms)", which spends about 120 lines building even and odd and the contradiction by hand, and proves a statement about natural numbers a, b with a² = 2b² rather than about the real number √2. Reading the two side by side is the quickest way to see the difference between using the library and doing the proof.',
      'Library names follow a convention: they describe the conclusion, often after a namespace. `irrational_sqrt_two` in the excerpt above says what it proves. `Nat.dvd_factorial`, which appears in the `exact` example in the glossary below, is a fact about natural numbers (`Nat`) whose conclusion is that something divides a factorial. You can look such names up in the Mathlib documentation or with Loogle; both are linked at the end of this page.',
    ],
    excerpt: {
      ...SQRT2_MATHLIB,
      startLine: 82,
      code: 'theorem irrational_sqrt_two_classic : Irrational (Real.sqrt 2) := by\n  -- Mathlib already has this theorem, we can use it directly\n  exact irrational_sqrt_two',
    },
  },
]

// ---------------------------------------------------------------------------
// Start here: tracks
// ---------------------------------------------------------------------------

export const TRACKS_INTRO =
  'Seven short tracks. The first is for a first reading of Lean; after that, take them in any order. Every entry in the gallery is open to you, and these are simply ones we think teach well. Each link opens the full annotated proof.'

export const TRACKS: Track[] = [
  {
    id: 'first-proofs',
    title: 'Your first Lean proofs',
    blurb:
      "Four files to read in order. The first imports nothing, and the second needs only Mathlib's tactics and three basic order lemmas; the last two build on Mathlib's definitions and lemmas (primes and factorials) and, in Königsberg, Mathlib's graph theory.",
    entries: [
      {
        slug: 'russell-1-plus-1',
        title: "Russell's 1+1=2",
        youWillLearn:
          'How the natural numbers and addition are built from nothing (Peano), and how Lean proves 1+1=2 by computation (`rfl`) while 0+n=n needs `induction`, with zero imports.',
        status: 'verified',
        caveat:
          'Several annotations are attached about a dozen lines above the code they describe. For example, the note on the definition of addition sits on line 47, and `add` is on lines 59-61. The text is accurate; look a little further down for the matching Lean.',
      },
      {
        slug: 'sqrt2-examples',
        title: 'Basic Lean Examples',
        youWillLearn:
          'Why a square is never negative and why implications chain, while learning to read a 48-line file tactic by tactic (`by_cases`, `push_neg`, `calc`, `intro`, `apply`, `exact`).',
        status: 'verified',
        caveat:
          'The address says "sqrt2", but the file contains nothing about the square root of 2. It is a two-theorem tactic warm-up. Start with `imp_trans`; `square_nonneg` above it is harder.',
      },
      {
        slug: 'infinitude-primes',
        title: 'Infinitude of Prime Numbers',
        youWillLearn:
          "Euclid's n!+1 argument, and how to read an existence statement (`∃ p, Nat.Prime p ∧ p > n`) proved with `use`, `constructor` and a `by_contra` step that borrows three small Mathlib lemmas.",
        status: 'verified',
      },
      {
        slug: 'konigsberg',
        title: 'Königsberg Bridges Problem',
        youWillLearn:
          "Euler's odd-degree argument for the seven bridges, and how a concrete finite object is modelled with an `inductive` type so Lean can settle facts by exhaustive checking (`decide`, `cases v <;> rfl`).",
        status: 'verified',
        caveat:
          "The final step uses Mathlib's `IsEulerian.card_odd_degree` as a black box. The file is adapted from Kyle Miller's Mathlib Archive proof, credited in its header. Some annotations are a few lines off from the code they describe.",
      },
    ],
  },
  {
    id: 'contradiction-diagonal',
    title: 'Proof by contradiction and the diagonal argument',
    blurb:
      'The two oldest tricks for proving something is impossible: assume it and derive nonsense, or build an object that disagrees with every item on a list. All four proofs are written out by hand rather than delegated to a library.',
    entries: [
      {
        slug: 'sqrt2-from-axioms',
        title: 'Square Root of 2 is Irrational (From Axioms)',
        youWillLearn:
          'The classical even/odd contradiction for a² = 2b², and how to define your own predicates (`Even`, `Odd`) and take existentials apart and rebuild them with `obtain ⟨k, hk⟩` and `use`.',
        status: 'verified',
        caveat:
          'The statement is about natural numbers (no a, b with a² = 2b² that are "not both even"), not about the real number √2, and `Coprime` is deliberately simplified to "not both even". "From axioms" means from first principles: `ring`, `omega` and `linarith` still do the arithmetic.',
      },
      {
        slug: 'cantor-diagonalization',
        title: "Cantor's Diagonalization Theorem",
        youWillLearn:
          'Why no list of infinite binary sequences can be complete, and how functions are data in Lean: the diagonal is a one-line `fun n => !(f n n)` and the contradiction comes from `congrFun`.',
        status: 'verified',
        caveat:
          '`reals_uncountable` is the binary-sequence statement again under another name. The step from binary sequences to the real numbers is explained in prose, not formalized.',
      },
      {
        slug: 'halting-problem',
        title: 'Undecidability of the Halting Problem',
        youWillLearn:
          "Turing's self-reference-plus-negation argument, and how to do case analysis on a Boolean (`cases h : H c c`) and close impossible cases with `simp`, again with zero imports.",
        status: 'verified',
        caveat:
          'Oracles are modelled as arbitrary functions `Nat → Nat → Bool` with no notion of computation, so what is proved is the diagonal argument, not a theorem of computability theory. The entry says this itself; read its scope note.',
      },
      {
        slug: 'cube-root-2-irrational',
        title: 'Irrationality of ∛2',
        youWillLearn:
          'Why ∛2 cannot be a fraction (2 is trapped between 1³ and 2³), and how a proof moves between integers and reals using casts (`exact_mod_cast`) and bounding tactics (`nlinarith`, `omega`).',
        status: 'verified',
        caveat:
          'The last step applies a Mathlib theorem (`irrational_nrt_of_notint_nrt`). The hand-written part is the lemmas showing 2 is not a perfect cube and ∛2 is not an integer.',
      },
    ],
  },
  {
    id: 'induction',
    title: 'Induction and recursion',
    blurb:
      'From the principle itself to sums that telescope. Each entry uses the same `induction n with | zero | succ` shape, so by the end you can predict the proof before reading it.',
    entries: [
      {
        slug: 'mathematical-induction',
        title: 'The Principle of Mathematical Induction',
        youWillLearn:
          "Weak induction, strong induction and well-ordering and why they are equivalent, and how Lean's `induction` tactic is the recursor `Nat.rec` that comes for free with an inductive type.",
        status: 'verified',
        caveat:
          '`exists_prime_divisor` is presented as the strong-induction example but is proved by citing Mathlib, not by an explicit strong induction.',
      },
      {
        slug: 'fibonacci-identities',
        title: 'Fibonacci Summation Identities',
        youWillLearn:
          'Three Fibonacci sum identities (for example F₀²+…+Fₙ² = Fₙ·Fₙ₊₁), and a reusable five-move induction template: `simp` for the base case, `Finset.sum_range_succ` to peel off a term, rewrite with `ih`, apply the recurrence, close with `ring` or `omega`.',
        status: 'verified',
        caveat:
          'Only 70 lines and very dense. It uses the `∑ i ∈ Finset.range n` notation without introducing it, so read it after the induction entry above.',
      },
      {
        slug: 'arithmetic-series',
        title: 'Sum of an Arithmetic Series',
        youWillLearn:
          "Gauss's 1+2+…+n formula and \"the first n odd numbers sum to n²\", and how to specialise a general theorem to a concrete number (`gauss_100`) and cope with natural-number division by 2.",
        status: 'verified',
        caveat:
          "One annotation is out of date: it says the sum 1..100 is checked with `native_decide`, but the Lean now derives it from `gauss_sum` by rewriting. The main formulas wrap Mathlib's `Finset.sum_range_id`; the hand-written induction is `sum_odd_numbers`.",
      },
      {
        slug: 'triangular-reciprocals',
        title: 'Sum of Reciprocals of Triangular Numbers',
        youWillLearn:
          'Why 1 + 1/3 + 1/6 + 1/10 + … = 2 (partial fractions and telescoping), and how an induction over finite sums is combined with an explicit ε-N argument to prove a statement about an infinite sum (`HasSum`).',
        status: 'verified',
        caveat:
          'The hardest of the track: the main proof is about 60 lines of real analysis. Five `native_decide` checks appear, but only in unnamed `example` blocks for small values; no theorem depends on them.',
      },
    ],
  },
  {
    id: 'number-theory',
    title: 'Number theory classics',
    blurb:
      "Four results every number theorist knows. The first three show how to read and use Mathlib's number theory; the last is built by hand and is a good one to finish on.",
    entries: [
      {
        slug: 'bezout-identity',
        title: "Bezout's Identity",
        youWillLearn:
          'That gcd(a,b) is always an integer combination ax+by and what follows (coprimality, modular inverses, solvable Diophantine equations), and how to prove an `↔` with `constructor` and a `calc` chain.',
        status: 'verified',
        caveat:
          'The identity itself is a one-line citation of Mathlib (`Nat.gcd_eq_gcd_ab`); the hand-written proofs are the corollaries. Three `native_decide` spot-checks sit in unnamed examples only.',
      },
      {
        slug: 'fundamental-arithmetic',
        title: 'Fundamental Theorem of Arithmetic',
        youWillLearn:
          'Existence and uniqueness of prime factorisation, and how to state "unique up to order" formally (lists, `Perm`, sorted lists) and assemble a multi-part existence proof with `refine ⟨_, _, _, ?_⟩`.',
        status: 'verified',
        caveat:
          "A guided tour of Mathlib's API, not a from-scratch proof: nearly every theorem is a one-line citation. Eight `native_decide` computations appear in unnamed examples only. `prime_iff_factors_singleton` is named \"iff\" but proves one direction.",
      },
      {
        slug: 'pythagorean-triples',
        title: 'Formula for Pythagorean Triples',
        youWillLearn:
          'Why every primitive triple is (m²−n², 2mn, m²+n²), and the difference between the easy direction you can prove yourself with `unfold` and `ring` and the hard classification that is imported from Mathlib.',
        status: 'verified',
        caveat:
          'The classification theorems are direct citations of Mathlib. A few annotations refer to line numbers that are 5-8 lines off.',
      },
      {
        slug: 'prime-gaps-unbounded',
        title: 'Prime Gaps Are Unbounded',
        youWillLearn:
          'The (G+1)!+2, …, (G+1)!+(G+1) construction of arbitrarily long prime-free runs, and how to pick "the least prime above" and "the greatest prime below" in Lean with `Nat.find` and `Nat.findGreatest`.',
        status: 'verified',
        caveat:
          'Noticeably harder than the rest of the track (a 45-line main proof). The header and first annotation read like working notes; skip to the construction.',
      },
    ],
  },
  {
    id: 'geometry',
    title: 'Geometry',
    blurb:
      "Euclid in a proof assistant. Lean's geometry lives in inner product spaces and the complex plane, so this track is as much about learning to read those statements as about the theorems themselves.",
    entries: [
      {
        slug: 'isosceles-triangle',
        title: 'Isosceles Triangle Theorem',
        youWillLearn:
          'Pons Asinorum and its converse, and how to read a Mathlib geometry statement: points in an abstract Euclidean space, `dist A B`, the angle notation `∠ A B C`, and the type-class line that sets it all up.',
        status: 'verified',
        caveat:
          'Every theorem is a one-line citation of Mathlib, so this entry teaches reading statements, not proving. Note that the converse needs the non-degeneracy hypothesis ∠BAC ≠ π.',
      },
      {
        slug: 'triangle-angle-sum',
        title: 'Sum of Angles of a Triangle',
        youWillLearn:
          'That the angles of a triangle sum to π and what follows (exterior angle theorem, right-triangle case), and how to derive corollaries from a known equation with `have := …; linarith`.',
        status: 'verified',
        caveat:
          "The main theorem is a one-line citation of Mathlib's `angle_add_angle_add_angle_eq_pi`; the hand-written content is the corollaries.",
      },
      {
        slug: 'ptolemys-complex-proof',
        title: "Ptolemy's Inequality via Complex Numbers",
        youWillLearn:
          "How one algebraic identity plus the triangle inequality gives Ptolemy's inequality for four points in the plane, and how a `calc` block lays out a chain of = and ≤ steps exactly like a handwritten derivation.",
        status: 'verified',
        caveat:
          'One annotation ("Complex.abs Formulation") describes a theorem that is no longer in the file. The docstring says equality holds exactly when the points are concyclic, but only a sufficient condition for equality is proved.',
      },
      {
        slug: 'pythagorean-theorem',
        title: 'Pythagorean Theorem',
        youWillLearn:
          'Why a² + b² = c² is really the statement ⟨v,w⟩ = 0 ⇒ ‖v+w‖² = ‖v‖² + ‖w‖², and how to prove it by rewriting norms as inner products and expanding with `rw [inner_add_left, inner_add_right]`.',
        status: 'verified',
        caveat:
          'The core proof and its annotations are sound, but some other annotations are out of date: one says the 3-4-5 checks use `native_decide` (they use `norm_num`), and one describes a `RightTriangle` structure with fields the real one does not have.',
      },
    ],
  },
  {
    id: 'by-hand-and-with-mathlib',
    title: 'The same theorem, by hand and with Mathlib',
    blurb:
      'Read each of these next to a hand-built proof from an earlier track. You will see what a library citation hides, when it is honest to lean on one, and how to tell which lines of a file carry the mathematical weight.',
    entries: [
      {
        slug: 'sqrt2-irrational',
        title: 'Irrationality of Square Roots',
        youWillLearn:
          'The same theorem as "Square Root of 2 is Irrational (From Axioms)", but now about the actual real number √2 and in one line (`exact irrational_sqrt_two`), plus the general statement for √n, which takes "n is not a perfect square" as a hypothesis; `decide` is used to check that particular numbers such as 6 are not squares.',
        status: 'verified',
        caveat:
          'Several annotations narrate the classical proof step by step and mention lemmas such as `even_of_even_sq` that are not in this file; here the main theorem is a library citation. The middle section of tactic examples is unrelated to √2.',
      },
      {
        slug: 'cantors-theorem',
        title: "Cantor's Theorem",
        youWillLearn:
          "No set surjects onto its power set, shown twice in one file: once as a one-line appeal to Mathlib's `Function.cantor_surjective`, once with the diagonal set built by hand, so you can compare the two styles directly.",
        status: 'verified',
        caveat:
          'Pair it with "Cantor\'s Diagonalization Theorem". Some of the corollaries (`powerset_strictly_larger`, `cantor_cardinal_inequality`) restate the same non-surjection statement under a different name; the true cardinal inequality is only pointed to in Mathlib.',
      },
      {
        slug: 'binomial-theorem',
        title: 'The Binomial Theorem',
        youWillLearn:
          "The expansion of (x+y)ⁿ, Pascal's rule and the 2ⁿ coefficient sum, and how to look up and adapt a Mathlib lemma (`add_pow`) whose statement is almost but not exactly the one you want (`congr`, `ext`, `ring`).",
        status: 'verified',
        caveat:
          'Almost every theorem is a one-line Mathlib citation; (x+y)² and (x+y)³ are proved by `ring` alone. Six `native_decide` computations appear in unnamed examples only.',
      },
      {
        slug: 'handshake-lemma',
        title: 'The Handshake Lemma and its Parity Corollaries',
        youWillLearn:
          'Why the degrees of a graph sum to twice the edge count and why an odd-regular graph has an even number of vertices, and how a file can state plainly which results are re-exported from Mathlib and which are new.',
        status: 'verified',
        caveat:
          'Read its "Honest scope note" first: the two headline facts are Mathlib\'s, and the new content is the corollaries and the K₃ example. Assumes some comfort with `Finset` and `SimpleGraph` notation.',
      },
    ],
  },
  {
    id: 'did-you-really-prove-it',
    title: 'Did you really prove it?',
    blurb:
      'A passing check means Lean accepted what was written, not what the title says. These entries rest on assumptions, on trusted computation, or on a statement narrower than the headline, and they are good practice at finding that out for yourself.',
    entries: [
      {
        slug: 'twin-primes-special',
        title: 'Twin Primes in Special Forms',
        youWillLearn:
          'Why twin primes above 3 have the form (6k−1, 6k+1), and how to spot the `axiom` keyword: the open Twin Prime Conjecture is assumed in one line, and exactly one theorem (`exists_twin_prime_gt`) depends on it.',
        status: 'axiomatized',
        caveat:
          'Rests on 1 axiom, which is an unsolved conjecture. Everything about the mod-6 structure is fully proved and does not use it.',
      },
      {
        slug: 'fermats-last-theorem',
        title: "Fermat's Last Theorem",
        youWillLearn:
          "The architecture of Wiles's proof (Frey curve, modularity, Ribet), and how to trace which results in a file are proved and which merely invoke an axiom.",
        status: 'axiomatized',
        caveat:
          'Rests on 2 axioms, one of which is the theorem itself. The Frey-curve and modularity sections are prose and comments, not Lean. This file does not contain a proof of the theorem.',
      },
      {
        slug: 'platonic-solids',
        title: 'The Number of Platonic Solids',
        youWillLearn:
          'Why (p−2)(q−2) < 4 leaves exactly five regular solids, and two reading lessons: `native_decide` trusts the compiler (`#print axioms` then lists an extra axiom for it), and the headline theorem only counts a hand-written list.',
        status: 'axiomatized',
        caveat:
          'Counted as 1 axiom because `number_of_platonic_solids` is closed by `native_decide`. The step from actual polyhedra to the inequality (via Euler\'s formula) is explained in comments and not formalized. The file header still says "No axioms beyond Mathlib".',
      },
      {
        slug: 'amgm-inequality',
        title: 'Arithmetic Mean - Geometric Mean Inequality',
        youWillLearn:
          'The (√a − √b)² ≥ 0 proof of AM-GM and its equality case, and why an entry can be labelled axiomatized when the file in front of you has no axioms: assumptions are counted across companion files too.',
        status: 'axiomatized',
        caveat:
          'The 5 recorded axioms are all in a companion file on matrix and operator means (`AMGMOperatorMeans.lean`). The main file shown, with the scalar inequality, has none. The general weighted form is a Mathlib citation.',
      },
      {
        slug: 'cevas-theorem',
        title: "Ceva's Theorem",
        youWillLearn:
          'The Ceva ratio condition for three cevians, and the most important reading skill of all: compare the theorem statement with the title. Here Lean proves an algebraic equivalence of two formulas, not concurrency of lines.',
        status: 'verified',
        caveat:
          'Verified with no axioms, but what is verified is (product of signed ratios = 1) ⇔ (def = (1−d)(1−e)(1−f)). There are no points, lines or concurrency in the Lean. The entry\'s description says so.',
      },
    ],
  },
]

// ---------------------------------------------------------------------------
// Tactic glossary
// ---------------------------------------------------------------------------

export const TACTICS_INTRO =
  'A tactic is one instruction inside a `by` block. These nineteen cover most of what you will meet in the entries above. Each has the sentence a mathematician would write at that point, and a real use from the gallery.'

export const TACTICS: Tactic[] = [
  {
    name: 'have',
    plain:
      'States an intermediate fact, gives it a name, and proves it on the spot. The fact is then available as a hypothesis for the rest of the proof.',
    analogy: '"First we note that n! ≥ 1."',
    example: {
      ...INFINITUDE,
      startLine: 53,
      code: '  have h : n.factorial ≥ 1 := Nat.factorial_pos n\n  omega',
    },
  },
  {
    name: 'exact',
    plain:
      'Closes the goal by supplying a proof whose statement matches the goal exactly, typically a hypothesis or a lemma applied to arguments.',
    analogy: '"This is precisely Lemma 3 applied to hk and hkn."',
    example: {
      ...INFINITUDE,
      startLine: 48,
      code: '  exact Nat.dvd_factorial hk hkn',
    },
  },
  {
    name: 'intro',
    plain:
      'When the goal is "for all x, ..." or "P implies Q", `intro` moves the x or the assumption P out of the goal and into the list of hypotheses, under the name you give. Because ¬P means "P implies False", `intro` is also how you prove a negation.',
    analogy: '"Let n be arbitrary." / "Assume P."',
    example: {
      ...SQRT2_MATHLIB,
      startLine: 105,
      code: 'theorem imp_trans (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by\n  intro hpq\n  intro hqr\n  intro hp',
    },
  },
  {
    name: 'apply',
    plain:
      'Reasons backwards. If the goal is R and you have a fact "Q implies R", `apply` replaces the goal R with the new goal Q. Any premises Lean cannot fill in by itself become new goals.',
    analogy: '"By hqr it suffices to show Q."',
    example: {
      ...SQRT2_MATHLIB,
      startLine: 109,
      code: '  apply hqr\n  apply hpq\n  exact hp',
    },
  },
  {
    name: 'rw',
    plain:
      'Rewrite. Given an equation (or an iff) `a = b`, `rw [h]` replaces occurrences of a in the goal with b. `rw [← h]` rewrites right to left, and `rw [h] at h2` rewrites inside a hypothesis instead of the goal. Afterwards it tries `rfl` to close the goal.',
    analogy: '"Substituting n = 2k + 1 ..."',
    example: {
      ...SQRT2_AXIOMS,
      startLine: 113,
      code: '  rw [hk]\n  ring',
    },
  },
  {
    name: 'simp',
    plain:
      'The simplifier. It repeatedly rewrites the goal (or, with `at h`, a hypothesis) using a large library of lemmas tagged as simplification rules, plus any you list in brackets. `simp only [...]` restricts it to the listed lemmas, which is more predictable.',
    analogy: '"Simplifying, (a + 1) − a becomes 1."',
    example: {
      ...INFINITUDE,
      startLine: 59,
      code: '  have hsub : p ∣ (a + 1) - a := Nat.dvd_sub h2 h1\n  simp only [add_tsub_cancel_left] at hsub\n  exact hsub',
    },
  },
  {
    name: 'rfl',
    plain:
      'Proves an equality whose two sides are the same once definitions are unfolded and computed: true by definition. It appears both as a tactic and as a term. It is often paired with `unfold`, which expands a named definition so you can see what is inside.',
    analogy: '"Both sides are equal by definition."',
    example: {
      ...ONE_PLUS_ONE,
      startLine: 93,
      code: 'theorem zero_add (n : ℕ) : zero + n = n := by\n  induction n with\n  | zero => rfl',
    },
  },
  {
    name: 'obtain',
    plain:
      'Takes a hypothesis apart. From "there exists k such that ..." it produces a concrete k and the fact about it; from "A and B" it produces the two parts. The pattern in angle brackets names the pieces. `rcases` and `cases` do related jobs.',
    analogy: '"Since n is even, choose k with n = 2k."',
    example: {
      ...SQRT2_AXIOMS,
      startLine: 74,
      code: '  obtain ⟨k, hk⟩ := h\n  use k\n  omega',
    },
  },
  {
    name: 'use',
    plain:
      'When the goal is "there exists x such that ...", `use t` supplies t as the witness, leaving you to prove the property for that specific t. It also tries to close what remains with `rfl`.',
    analogy: '"Take k = 2k² + 2k."',
    example: {
      ...SQRT2_AXIOMS,
      startLine: 111,
      code: '  obtain ⟨k, hk⟩ := h\n  use 2 * k * k + 2 * k',
    },
  },
  {
    name: 'cases',
    plain:
      'Case analysis. Splits on how a hypothesis or value could have been built: "A or B" gives one branch per side (`inl`, `inr`), a Boolean gives `true` and `false`, a natural number gives `zero` and `succ`. Each `|` line handles one case.',
    analogy: '"n is either even or odd. Case 1: ... Case 2: ..."',
    example: {
      ...SQRT2_AXIOMS,
      startLine: 118,
      code: '  cases even_or_odd n with\n  | inl h_even => exact h_even\n  | inr h_odd =>',
    },
  },
  {
    name: 'by_cases',
    plain:
      'Splits the proof in two on a proposition you choose: one case where it holds and one where it does not. `by_cases h : P` gives the first case the hypothesis `h : P` and the second the hypothesis `h : ¬P`, and you prove the goal in each. Unlike `cases`, it needs no existing hypothesis to split on.',
    analogy: '"Either n ≥ 0 or n < 0. In the first case ... In the second case ..."',
    example: {
      ...SQRT2_MATHLIB,
      startLine: 89,
      code: 'theorem int_sq_nonneg (n : ℤ) : 0 ≤ n^2 := by\n  -- Split into cases: n ≥ 0 or n < 0\n  by_cases h : 0 ≤ n\n  · -- Case: n ≥ 0\n    exact sq_nonneg n\n  · -- Case: n < 0\n    push_neg at h',
    },
  },
  {
    name: 'induction',
    plain:
      'Proof by induction on a natural number, or on any inductively defined object. It creates a base case `zero` and a step case `succ n ih`, where `ih` is the induction hypothesis for n.',
    analogy: '"By induction on n. Base case n = 0 ... Inductive step: assume the claim for n ..."',
    example: {
      ...SQRT2_AXIOMS,
      startLine: 86,
      code: '  induction n with\n  | zero => left; exact zero_even\n  | succ n ih =>',
    },
  },
  {
    name: 'constructor',
    plain:
      'Splits a goal that is built from parts into one goal per part: "A and B" becomes two goals A and B; "A if and only if B" becomes the two directions. The `·` bullets that follow each handle one of the new goals. For "A or B" you instead choose a side with `left` or `right`.',
    analogy: '"We prove the two claims separately."',
    example: {
      ...INFINITUDE,
      startLine: 90,
      code: '  constructor\n  · exact hp_prime\n  · -- Prove p > n by contradiction',
    },
  },
  {
    name: 'by_contra',
    plain:
      'Proof by contradiction. Adds the negation of the goal as a hypothesis with the name you give, and changes the goal to False. Commonly followed by `push_neg`, which pushes the "not" inward to a readable form (here turning ¬(p > n) into p ≤ n).',
    analogy: '"Suppose, for contradiction, that p ≤ n."',
    example: {
      ...INFINITUDE,
      startLine: 93,
      code: '    by_contra h_not_gt\n    push_neg at h_not_gt  -- h_not_gt : p ≤ n',
    },
  },
  {
    name: 'omega',
    plain:
      'A decision procedure for linear arithmetic over the integers and natural numbers: equalities, inequalities, addition, multiplication by constants. It uses the hypotheses in context automatically and either closes the goal or fails. It does not handle products of two variables.',
    analogy: '"...which is clear from the inequalities above."',
    example: {
      ...INFINITUDE,
      startLine: 84,
      code: '  have hQ : Q ≥ 2 := factorial_succ_ge_two n\n  have hQ_ne_one : Q ≠ 1 := by omega',
    },
  },
  {
    name: 'linarith',
    plain:
      'Proves a linear equality or inequality over ordered number systems (rationals, reals, integers, also naturals) by finding a linear combination of the hypotheses. Nonlinear terms such as k*k are treated as opaque unknowns. `nlinarith` is the variant that also tries multiplying hypotheses together.',
    analogy: '"Combining the two equations gives the result."',
    example: {
      ...SQRT2_AXIOMS,
      startLine: 143,
      code: '  have h1 : (2 * k) * (2 * k) = 2 * b * b := by rw [← ha]; exact h\n  linarith',
    },
  },
  {
    name: 'norm_num',
    plain:
      'Evaluates and verifies concrete numerical statements: arithmetic with explicit numbers, powers, comparisons, in any number system. It also runs the simplifier.',
    analogy: '"A direct calculation: 9 + 16 = 25."',
    example: {
      ...PYTHAGORAS,
      startLine: 126,
      code: 'theorem pythagorean_3_4_5 : (3 : ℝ)^2 + 4^2 = 5^2 := by norm_num',
    },
  },
  {
    name: 'ring',
    plain:
      'Proves identities that hold in every commutative ring (or semiring) by expanding and normalising both sides: the algebra you do by multiplying out brackets and collecting terms. It does not use hypotheses; substitute them first with `rw`.',
    analogy: '"Expanding the square."',
    example: {
      ...SQRT2_MATHLIB,
      startLine: 101,
      code: 'theorem sq_add_formula (a b : ℤ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by\n  ring',
    },
  },
  {
    name: 'calc',
    plain:
      'A chain of equalities or inequalities written out step by step, each step with its own justification after `:=`. The underscore `_` stands for the right-hand side of the previous line. Lean combines the steps by transitivity.',
    analogy: 'The displayed chain a = b = c ≤ d in a textbook, with a reason beside each sign.',
    example: {
      ...SQRT2_MATHLIB,
      startLine: 71,
      code: '  calc n^2 = (k + k)^2 := by rw [hk]\n       _ = 4 * k^2 := by ring',
    },
  },
]

// ---------------------------------------------------------------------------
// What does "verified" mean?
// ---------------------------------------------------------------------------

export const TRUST_PARAGRAPHS: TrustParagraph[] = [
  {
    heading: 'Status',
    body: 'Every entry on this site carries a status. "Verified" means the Lean file compiles with nothing left open: no `sorry`, no added axioms, no assumptions tucked into structures. "Axiomatized" means the argument is checked, but only relative to assumptions the entry states. Other statuses mark work that is not a finished proof. Badges describe the kind of entry, for example Original Proof, Mathlib (the main result comes from the library), Learning Example or Axiomatized.',
  },
  {
    heading: 'Axioms and sorry',
    body: 'An axiom is a statement Lean is told to accept without proof. Lean\'s three standard logical axioms are not counted here; anything an author adds is. A `sorry` is a hole: it tells Lean "trust me, proof to come". Lean accepts the file with a warning, and the theorem is not proved.',
  },
  {
    heading: 'Trusted computation',
    body: '`native_decide` asks Lean to settle a question by compiling and running a program, instead of having its small trusted kernel check each step. That extends trust to the compiler, so when a substantive result rests on it, this site counts it as an assumption and labels the entry axiomatized. You will also see `native_decide` in some verified entries, in unnamed `example` checks that no theorem depends on.',
  },
  {
    heading: 'The statement is your job',
    body: 'Lean checks that the proof matches the statement, not that the statement is the one you meant. A definition can be weaker than its name suggests. One of our own starting entries shows this: in "Square Root of 2 is Irrational (From Axioms)", `Coprime a b` is defined on line 129 as "not both even", which is weaker than real coprimality, and the main theorem is about natural numbers with a * a = 2 * b * b, not about the real number √2. The file says so in its comments and the proof is sound, but you only learn that by reading the definitions. Always read the definitions and the theorem statement yourself before you rely on a status.',
  },
]

// ---------------------------------------------------------------------------
// Keep learning
// ---------------------------------------------------------------------------

export const RESOURCES_INTRO =
  'This site helps you read Lean. To write it, you need to practise. These are free, and none of them are ours.'

export const EXTERNAL_RESOURCES: ExternalResource[] = [
  {
    name: 'Natural Number Game',
    url: 'https://adam.math.hhu.de/#/g/leanprover-community/nng4',
    what: 'A browser game with nothing to install. You prove basic facts about the natural numbers (addition, multiplication, induction) one tactic at a time. The usual first step if you have never written Lean.',
  },
  {
    name: 'Mathematics in Lean',
    url: 'https://leanprover-community.github.io/mathematics_in_lean/',
    what: 'A free online textbook that teaches Lean 4 and Mathlib through undergraduate mathematics (logic, sets, number theory, analysis, linear algebra), with exercises. A natural next step after the game.',
  },
  {
    name: 'Theorem Proving in Lean 4',
    url: 'https://lean-lang.org/theorem_proving_in_lean4/',
    what: "The official introduction to Lean's logic: propositions as types, quantifiers, tactics, inductive types. More foundational and less centred on Mathlib than Mathematics in Lean.",
  },
  {
    name: 'Mathlib documentation',
    url: 'https://leanprover-community.github.io/mathlib4_docs/',
    what: 'A searchable reference for every definition and theorem in Mathlib. Use it to look up a lemma name you meet in a proof, such as `Nat.dvd_factorial`, and read its exact statement.',
  },
  {
    name: 'Loogle',
    url: 'https://loogle.lean-lang.org/',
    what: 'A search engine for Mathlib lemmas, by name fragment or by the shape of the statement. It answers "is there already a lemma that says this?".',
  },
  {
    name: 'Lean 4 Web',
    url: 'https://live.lean-lang.org/',
    what: 'Lean with Mathlib in the browser, nothing to install. Paste a proof from the gallery, put the cursor on a tactic line and watch the hypotheses and goal change.',
  },
  {
    name: 'Lean community: learning resources',
    url: 'https://leanprover-community.github.io/learn.html',
    what: "The community's own list of books, courses and tutorials, kept up to date.",
  },
  {
    name: 'Lean Zulip chat',
    url: 'https://leanprover.zulipchat.com/',
    what: 'Where the Lean community answers questions, including beginners\' questions.',
  },
]
