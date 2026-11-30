/-
  Erdős Problem #30: Sidon sets — kernel search for h(32) (companion to
  Erdos30WIP01.lean).

  One `decide +kernel` evaluation of the pruned backtracking Sidon-extension
  search `searchOK` from `Erdos30WIP01`: no six elements of {1,…,31} extend
  the pinned endpoints {0, 32} to an 8-element Sidon set (47842 extension
  tests).

  The search sits in its own file so the kernel evaluation gets a Lean
  process to itself: the four searches for h(30..33) elaborated in a single
  file exceed a 44 GB memory budget (exit 137), while one search per process
  fits comfortably. `Erdos30WIP02.lean` combines the four results through
  the parametric span-dichotomy step into the table values h(30..35).
-/

import Proofs.Erdos30WIP01

namespace Erdos30

set_option maxRecDepth 100000 in
/-- Kernel search for `h(32)`: no six elements of `{1,…,31}` extend the pinned
endpoints `{0, 32}` to an 8-element Sidon set (`47842` extension tests). -/
theorem search_zero_thirtytwo_eq_false :
    searchOK {0, 32} 1 31 6 = false := by
  decide +kernel

end Erdos30
