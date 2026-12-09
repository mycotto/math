import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Standalone norm coercivity for the first Gram coordinate.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The preceding scalar and triangle arguments are reproduced locally so that
no other Audenaert module is needed.
-/

namespace AudenaertGramFirstCoordinateNormCoercivity

private theorem scalar_bound (a b t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : t ≤ a + (4 / 5 : ℝ) * b) :
    25 * t ^ 2 ≤ 41 * (a ^ 2 + b ^ 2) := by
  have hs : 0 ≤ a + (4 / 5 : ℝ) * b + t := by
    linarith
  have hd : 0 ≤ (a + (4 / 5 : ℝ) * b - t) *
      (a + (4 / 5 : ℝ) * b + t) :=
    mul_nonneg (sub_nonneg.mpr h) hs
  nlinarith only [hd, sq_nonneg (4 * a - 5 * b)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gram_first_coordinate_norm_coercivity (u w : E) :
    25 * ‖u‖ ^ 2 ≤
      41 * (‖u - (4 / 5 : ℝ) • w‖ ^ 2 + ‖w‖ ^ 2) := by
  have hc : (0 : ℝ) ≤ 4 / 5 := by norm_num
  have h : ‖u‖ ≤ ‖u - (4 / 5 : ℝ) • w‖ + (4 / 5 : ℝ) * ‖w‖ := by
    calc
      ‖u‖ = ‖(u - (4 / 5 : ℝ) • w) + (4 / 5 : ℝ) • w‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖u - (4 / 5 : ℝ) • w‖ + ‖(4 / 5 : ℝ) • w‖ := norm_add_le _ _
      _ = ‖u - (4 / 5 : ℝ) • w‖ + (4 / 5 : ℝ) * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc]
  exact scalar_bound _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h

#print axioms gram_first_coordinate_norm_coercivity

end AudenaertGramFirstCoordinateNormCoercivity
