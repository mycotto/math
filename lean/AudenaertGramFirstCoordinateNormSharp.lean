import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! Exact real scalar equality witness for the first-coordinate bound. -/

namespace AudenaertGramFirstCoordinateNormSharp

theorem scalar_equality_witness :
    25 * |(41 : ℝ)| ^ 2 =
      41 * (|(41 : ℝ) - (4 / 5 : ℝ) * 20| ^ 2 + |(20 : ℝ)| ^ 2) := by
  norm_num [abs_of_nonneg]

theorem scalar_witness_denominator_pos :
    0 < |(41 : ℝ) - (4 / 5 : ℝ) * 20| ^ 2 + |(20 : ℝ)| ^ 2 := by
  norm_num [abs_of_nonneg]

#print axioms scalar_equality_witness
#print axioms scalar_witness_denominator_pos

end AudenaertGramFirstCoordinateNormSharp
