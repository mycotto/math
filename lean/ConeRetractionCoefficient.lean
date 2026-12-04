import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

theorem cone_retraction_coefficient_nonneg
    (b φ : ℝ) (hφ : 0 < φ) (hφ' : φ ≤ Real.pi / 2)
    (_hb : 0 ≤ b) (hb' : b ≤ φ) :
    0 ≤ Real.cos b - (Real.cos φ / Real.sin φ) * Real.sin b := by
  have hsinφ : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ (lt_of_le_of_lt hφ' (by linarith [Real.pi_pos]))
  have hsin_sub : 0 ≤ Real.sin (φ - b) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hb') (by linarith [Real.pi_pos])
  have h_eq : Real.cos b - (Real.cos φ / Real.sin φ) * Real.sin b =
      Real.sin (φ - b) / Real.sin φ := by
    rw [Real.sin_sub]
    field_simp [hsinφ.ne']
  rw [h_eq]
  exact div_nonneg hsin_sub hsinφ.le

#print axioms cone_retraction_coefficient_nonneg
