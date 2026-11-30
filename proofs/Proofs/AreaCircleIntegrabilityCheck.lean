import Mathlib

open Real Filter Topology MeasureTheory
open scoped NNReal

noncomputable section

/-- Standalone verification of the integrability fact used to discharge the
    `hf_int` sorry in `Proofs/AreaOfCircleOQ01OQ03OQ02.lean`.  The two curve
    components are abstracted to arbitrary Lipschitz functions `x, y : ℝ → ℝ`;
    the proof term is byte-for-byte the one placed in the gallery file.  This
    file imports only `Mathlib`, so it verifies the proof logic without pulling
    the heavy `Proofs.AreaOfCircleOQ01OQ03` dependency. -/
example (x y : ℝ → ℝ) (Kx Ky : NNReal)
    (hx : LipschitzWith Kx x) (hy : LipschitzWith Ky y) :
    IntervalIntegrable (fun t => x t * deriv y t - y t * deriv x t)
      MeasureTheory.volume 0 (2 * π) := by
  have hdx_int : IntervalIntegrable (deriv x) MeasureTheory.volume 0 (2 * π) := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (stronglyMeasurable_deriv x).aestronglyMeasurable (Kx : ℝ)
      (Filter.Eventually.of_forall fun t => ?_)
    exact norm_deriv_le_of_lipschitz hx
  have hdy_int : IntervalIntegrable (deriv y) MeasureTheory.volume 0 (2 * π) := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (stronglyMeasurable_deriv y).aestronglyMeasurable (Ky : ℝ)
      (Filter.Eventually.of_forall fun t => ?_)
    exact norm_deriv_le_of_lipschitz hy
  have hxc : ContinuousOn x (Set.uIcc 0 (2 * π)) := hx.continuous.continuousOn
  have hyc : ContinuousOn y (Set.uIcc 0 (2 * π)) := hy.continuous.continuousOn
  exact (hdy_int.continuousOn_mul hxc).sub (hdx_int.continuousOn_mul hyc)

end
