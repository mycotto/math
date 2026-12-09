import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace HertlingTwoPointDotGapSign

theorem two_point_dot_gap_factor (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ - (x₁ * y₂ + x₂ * y₁) =
      (x₂ - x₁) * (y₂ - y₁) := by
  ring

theorem two_point_dot_gap_nonneg (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    0 ≤ x₁ * y₁ + x₂ * y₂ - (x₁ * y₂ + x₂ * y₁) := by
  rw [two_point_dot_gap_factor]
  exact mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)

theorem two_point_dot_gap_eq_zero_iff (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ - (x₁ * y₂ + x₂ * y₁) = 0 ↔
      x₁ = x₂ ∨ y₁ = y₂ := by
  rw [two_point_dot_gap_factor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_congr eq_comm eq_comm

#print axioms two_point_dot_gap_factor
#print axioms two_point_dot_gap_nonneg
#print axioms two_point_dot_gap_eq_zero_iff

end HertlingTwoPointDotGapSign
