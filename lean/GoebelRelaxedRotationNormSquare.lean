import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace GoebelMidpointIteration

/-- The coordinate squared-norm identity for a relaxed planar rotation.
No restriction on the real parameter `t` is needed. -/
theorem relaxed_rotation_norm_square
    (a b t x y : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ((1 - t + t * a) * x - t * b * y) ^ 2 +
      ((1 - t + t * a) * y + t * b * x) ^ 2 =
    (1 - 2 * t * (1 - t) * (1 - a)) * (x ^ 2 + y ^ 2) := by
  calc
    _ = (1 - 2 * t * (1 - t) * (1 - a)) * (x ^ 2 + y ^ 2) +
        t ^ 2 * (a ^ 2 + b ^ 2 - 1) * (x ^ 2 + y ^ 2) := by ring
    _ = _ := by rw [h, sub_self, mul_zero, zero_mul, add_zero]

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.relaxed_rotation_norm_square
