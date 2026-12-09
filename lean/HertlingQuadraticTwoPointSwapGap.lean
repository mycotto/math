import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace HertlingQuadraticTwoPointSwapGap

/-- The exact two-point swap gap for a quadratic cost with affine terms.
    No ordering or sign assumptions are needed for this identity. -/
theorem quadratic_two_point_swap_gap
    (φ : ℝ → ℝ) (lam c b x₁ x₂ y₁ y₂ : ℝ)
    (hφ : ∀ t : ℝ, φ t = lam * t ^ 2 + c * t + b) :
    φ (x₁ - y₂) + φ (x₂ - y₁) - φ (x₁ - y₁) - φ (x₂ - y₂) =
      2 * lam * (x₂ - x₁) * (y₂ - y₁) := by
  simp only [hφ]
  ring

#print axioms quadratic_two_point_swap_gap

end HertlingQuadraticTwoPointSwapGap
