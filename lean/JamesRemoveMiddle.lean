import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem james_sq_variation_remove_middle (a b c : ℝ)
    (h : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) :
    (b - a)^2 + (c - b)^2 ≤ (c - a)^2 := by
  rcases h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · have hprod : 0 ≤ (b - a) * (c - b) :=
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)
    nlinarith [hprod]
  · have hprod : 0 ≤ (a - b) * (b - c) :=
      mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hcb)
    nlinarith [hprod]

#print axioms james_sq_variation_remove_middle
