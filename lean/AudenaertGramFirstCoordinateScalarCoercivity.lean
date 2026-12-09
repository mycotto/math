import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Scalar coercivity for the first Gram coordinate. -/

namespace Audenaert

/-- A real scalar bound, with no normed-space or matrix hypotheses. -/
theorem gram_first_coordinate_scalar_coercivity
    (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : t ≤ a + (4 / 5 : ℝ) * b) :
    25 * t ^ 2 ≤ 41 * (a ^ 2 + b ^ 2) := by
  have hs : 0 ≤ a + (4 / 5 : ℝ) * b + t := by
    linarith
  have hd : 0 ≤ (a + (4 / 5 : ℝ) * b - t) *
      (a + (4 / 5 : ℝ) * b + t) :=
    mul_nonneg (sub_nonneg.mpr h) hs
  nlinarith only [hd, sq_nonneg (4 * a - 5 * b)]

#print axioms gram_first_coordinate_scalar_coercivity

end Audenaert
