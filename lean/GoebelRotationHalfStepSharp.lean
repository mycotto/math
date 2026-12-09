import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace GoebelMidpointIteration

/-- Exact excess over the half-step value, for arbitrary real parameters. -/
theorem rotation_half_step_exact_gap (a t : ℝ) :
    (1 - 2 * t * (1 - t) * (1 - a)) - (1 + a) / 2 =
      2 * (1 - a) * (t - 1 / 2) ^ 2 := by
  ring

/-- When `a ≤ 1`, the half-step value is a global lower bound. -/
theorem rotation_half_step_sharp (a t : ℝ) (ha : a ≤ 1) :
    (1 + a) / 2 ≤ 1 - 2 * t * (1 - t) * (1 - a) := by
  apply sub_nonneg.mp
  rw [rotation_half_step_exact_gap]
  exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ha)) (sq_nonneg _)

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.rotation_half_step_exact_gap
#print axioms GoebelMidpointIteration.rotation_half_step_sharp
