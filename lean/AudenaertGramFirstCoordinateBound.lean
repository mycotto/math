import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.NormNum

/-! A single triangle-inequality estimate in a real normed space. -/

namespace AudenaertGramFirstCoordinateBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gram_first_coordinate_bound (u w : E) :
    ‖u‖ ≤ ‖u - (4 / 5 : ℝ) • w‖ + (4 / 5 : ℝ) * ‖w‖ := by
  have h : (0 : ℝ) ≤ 4 / 5 := by norm_num
  calc
    ‖u‖ = ‖(u - (4 / 5 : ℝ) • w) + (4 / 5 : ℝ) • w‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖u - (4 / 5 : ℝ) • w‖ + ‖(4 / 5 : ℝ) • w‖ := norm_add_le _ _
    _ = ‖u - (4 / 5 : ℝ) • w‖ + (4 / 5 : ℝ) * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg h]

#print axioms gram_first_coordinate_bound

end AudenaertGramFirstCoordinateBound
