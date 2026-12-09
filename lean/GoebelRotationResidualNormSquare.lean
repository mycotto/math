import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace GoebelMidpointIteration

/-- The squared coordinate residual of a rotation with unit coefficients. -/
theorem rotation_residual_norm_square
    (a b x y : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ((1 - a) * x + b * y) ^ 2 + ((1 - a) * y - b * x) ^ 2 =
      2 * (1 - a) * (x ^ 2 + y ^ 2) := by
  calc
    _ = (a ^ 2 + b ^ 2 + 1 - 2 * a) * (x ^ 2 + y ^ 2) := by ring
    _ = _ := by rw [h]; ring

#print axioms rotation_residual_norm_square

end GoebelMidpointIteration
