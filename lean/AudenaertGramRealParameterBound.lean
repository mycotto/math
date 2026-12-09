import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace AudenaertGramRealParameterBound

/-- The two-square Cauchy–Schwarz bound, for arbitrary real parameters. -/
theorem gram_real_parameter_bound (c u w : ℝ) :
    u ^ 2 ≤ (1 + c ^ 2) * ((u - c * w) ^ 2 + w ^ 2) := by
  calc
    u ^ 2 ≤ u ^ 2 + (c * (u - c * w) - w) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (1 + c ^ 2) * ((u - c * w) ^ 2 + w ^ 2) := by ring

#print axioms gram_real_parameter_bound

end AudenaertGramRealParameterBound
