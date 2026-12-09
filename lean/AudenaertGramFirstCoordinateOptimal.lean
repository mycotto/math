import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace AudenaertGramFirstCoordinateOptimal

/-- The scalar witness `(41, 20)` forces every universal coefficient
in the first-coordinate inequality to be at least `41 / 25`. -/
theorem gram_first_coordinate_optimal_lower (C : ℝ)
    (h : ∀ u w : ℝ, |u| ^ 2 ≤
      C * (|u - (4 / 5 : ℝ) * w| ^ 2 + |w| ^ 2)) :
    (41 / 25 : ℝ) ≤ C := by
  have hw := h 41 20
  norm_num at hw
  linarith

#print axioms gram_first_coordinate_optimal_lower

end AudenaertGramFirstCoordinateOptimal
