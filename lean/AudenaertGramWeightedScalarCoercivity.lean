import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Weighted scalar coercivity via an exact square identity.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace AudenaertGramWeightedScalarCoercivity

/-- The weighted inequality follows from a single nonnegative square.
In fact, the algebraic proof does not require positivity of `lam`. -/
theorem weighted_scalar_coercivity (lam c u w : ℝ) (_hlam : 0 < lam) :
    lam * u^2 ≤ (lam + c^2) * ((u - c*w)^2 + lam*w^2) := by
  have hidentity :
      (lam + c^2) * ((u - c*w)^2 + lam*w^2) - lam*u^2 =
        (c*(u - c*w) - lam*w)^2 := by
    ring
  apply sub_nonneg.mp
  rw [hidentity]
  exact sq_nonneg _

#print axioms weighted_scalar_coercivity

end AudenaertGramWeightedScalarCoercivity
