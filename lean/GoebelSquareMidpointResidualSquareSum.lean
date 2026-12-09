import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace GoebelMidpointIteration

/-- Exact finite sum of the squared geometric residuals. -/
theorem square_midpoint_residual_square_sum (N : ℕ) :
    3 * (∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (k + 1)) ^ 2) =
      1 - (1 / 4 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hc : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by ring
    have hterm : ((1 / 2 : ℝ) ^ (N + 1)) ^ 2 =
        (1 / 4 : ℝ) ^ (N + 1) := by
      rw [pow_two, ← mul_pow, hc]
    rw [Finset.sum_range_succ, mul_add, ih, hterm]
    simp only [pow_succ (1 / 4 : ℝ) N]
    ring

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.square_midpoint_residual_square_sum
