import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

namespace LandauAxialScalar

def h (u : ℝ) : ℝ :=
  3 * Real.cosh u -
    Real.sqrt (9 * (Real.cosh u) ^ 2 - 6)

private theorem cosh_radicand_lower (u : ℝ) :
    3 ≤ 9 * (Real.cosh u) ^ 2 - 6 := by
  have hc : 1 ≤ Real.cosh u := Real.one_le_cosh u
  have hcplus : 0 ≤ Real.cosh u + 1 := by linarith
  have hcprod :
      0 ≤ (Real.cosh u - 1) * (Real.cosh u + 1) :=
    mul_nonneg (sub_nonneg.mpr hc) hcplus
  nlinarith [hcprod]

private theorem h_eq_rationalized (u : ℝ) :
    h u =
      6 / (3 * Real.cosh u +
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6)) := by
  let c : ℝ := Real.cosh u
  have hrad : 0 ≤ 9 * c ^ 2 - 6 := by
    have hr := cosh_radicand_lower u
    dsimp [c] at hr ⊢
    linarith
  have hsqrt :
      (Real.sqrt (9 * c ^ 2 - 6)) ^ 2 = 9 * c ^ 2 - 6 :=
    Real.sq_sqrt hrad
  have hcpos : 0 < c := by
    dsimp [c]
    exact Real.cosh_pos u
  have hden : 0 < 3 * c + Real.sqrt (9 * c ^ 2 - 6) := by
    have hsqrt_nonneg :
        0 ≤ Real.sqrt (9 * c ^ 2 - 6) := Real.sqrt_nonneg _
    nlinarith
  change 3 * c - Real.sqrt (9 * c ^ 2 - 6) =
    6 / (3 * c + Real.sqrt (9 * c ^ 2 - 6))
  field_simp [ne_of_gt hden]
  ring_nf at hsqrt ⊢
  linarith

private theorem rationalized_at_one :
    6 / (3 + Real.sqrt (3 : ℝ)) = 3 - Real.sqrt 3 := by
  have hsqrt : (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  have hden : 0 < 3 + Real.sqrt (3 : ℝ) := by positivity
  field_simp [ne_of_gt hden]
  ring_nf at hsqrt ⊢
  linarith

theorem h_pos (u : ℝ) : 0 < h u := by
  rw [h_eq_rationalized]
  have hrad : 0 < 9 * (Real.cosh u) ^ 2 - 6 := by
    have hr := cosh_radicand_lower u
    linarith
  have hden :
      0 < 3 * Real.cosh u +
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6) := by
    exact add_pos
      (mul_pos (by norm_num) (Real.cosh_pos u))
      (Real.sqrt_pos.2 hrad)
  exact div_pos (by norm_num) hden

theorem h_le_upper (u : ℝ) :
    h u ≤ 3 - Real.sqrt (3 : ℝ) := by
  rw [h_eq_rationalized]
  have hrad : 3 ≤ 9 * (Real.cosh u) ^ 2 - 6 :=
    cosh_radicand_lower u
  have hroot :
      Real.sqrt (3 : ℝ) ≤
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6) :=
    Real.sqrt_le_sqrt hrad
  have hden :
      0 < 3 * Real.cosh u +
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6) := by
    have hradpos : 0 < 9 * (Real.cosh u) ^ 2 - 6 := by linarith
    exact add_pos
      (mul_pos (by norm_num) (Real.cosh_pos u))
      (Real.sqrt_pos.2 hradpos)
  have hone : 0 < 3 + Real.sqrt (3 : ℝ) := by positivity
  calc
    6 / (3 * Real.cosh u +
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6))
        ≤ 6 / (3 + Real.sqrt (3 : ℝ)) := by
          rw [div_le_div_iff₀ hden hone]
          nlinarith [Real.one_le_cosh u, hroot]
    _ = 3 - Real.sqrt 3 := rationalized_at_one

private theorem h_lt_upper_of_ne_zero (u : ℝ) (hu : u ≠ 0) :
    h u < 3 - Real.sqrt (3 : ℝ) := by
  rw [h_eq_rationalized]
  have hcosh : 1 < Real.cosh u :=
    Real.one_lt_cosh.mpr hu
  have hcoshplus : 0 < Real.cosh u + 1 := by
    linarith [Real.cosh_pos u]
  have hcoshprod :
      0 < (Real.cosh u - 1) * (Real.cosh u + 1) :=
    mul_pos (sub_pos.mpr hcosh) hcoshplus
  have hcoshsq : 1 < (Real.cosh u) ^ 2 := by
    nlinarith [hcoshprod]
  have hrad :
      3 < 9 * (Real.cosh u) ^ 2 - 6 := by
    nlinarith [hcoshsq]
  have hroot :
      Real.sqrt (3 : ℝ) <
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6) :=
    Real.sqrt_lt_sqrt (by norm_num) hrad
  have hden :
      0 < 3 * Real.cosh u +
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6) := by
    exact add_pos
      (mul_pos (by norm_num) (Real.cosh_pos u))
      (Real.sqrt_pos.2 (lt_trans (by norm_num) hrad))
  have hone : 0 < 3 + Real.sqrt (3 : ℝ) := by positivity
  calc
    6 / (3 * Real.cosh u +
        Real.sqrt (9 * (Real.cosh u) ^ 2 - 6))
        < 6 / (3 + Real.sqrt (3 : ℝ)) := by
          rw [div_lt_div_iff₀ hden hone]
          nlinarith [hcosh, hroot]
    _ = 3 - Real.sqrt 3 := rationalized_at_one

theorem h_eq_upper_iff (u : ℝ) :
    h u = 3 - Real.sqrt (3 : ℝ) ↔ u = 0 := by
  constructor
  · intro heq
    by_contra hu
    have hlt := h_lt_upper_of_ne_zero u hu
    linarith
  · intro hu
    subst u
    norm_num [h]

theorem h_scalar_properties (u : ℝ) :
    0 < h u ∧
      h u ≤ 3 - Real.sqrt (3 : ℝ) ∧
      (h u = 3 - Real.sqrt (3 : ℝ) ↔ u = 0) :=
  ⟨h_pos u, h_le_upper u, h_eq_upper_iff u⟩

end LandauAxialScalar

#print axioms LandauAxialScalar.h_scalar_properties
