import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace GoebelMidpointIteration

/-- Exact finite tail of the geometric sequence with ratio one half. -/
theorem square_midpoint_residual_tail_sum (m N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + k + 1)) =
      (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rw [pow_succ (1 / 2 : ℝ) (m + N),
      pow_add (1 / 2 : ℝ) m N, pow_succ (1 / 2 : ℝ) N]
    ring

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.square_midpoint_residual_tail_sum
