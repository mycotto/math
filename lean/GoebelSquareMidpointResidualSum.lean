import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace GoebelMidpointIteration

/-- The finite sum of the successive geometric residuals. -/
theorem square_midpoint_residual_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) =
      1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (1 / 2 : ℝ) N]
    ring

#print axioms square_midpoint_residual_sum

end GoebelMidpointIteration
