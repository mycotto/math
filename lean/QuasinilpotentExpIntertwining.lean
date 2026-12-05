import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! The exponential intertwining step of DOI 10.5281/zenodo.24740511. -/
namespace QuasinilpotentExpIntertwining

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem exp_intertwining_real_scalar
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (y a b : A) (u : ℝ) (h : y * a = b * y) :
    y = NormedSpace.exp (-(u • b)) * y * NormedSpace.exp (u • a) := by
  have hscaled : y * (u • a) = (u • b) * y := by
    calc
      y * (u • a) = u • (y * a) := mul_smul_comm u y a
      _ = u • (b * y) := by rw [h]
      _ = (u • b) * y := (smul_mul_assoc u b y).symm
  have hsemiconj : SemiconjBy y (u • a) (u • b) := hscaled
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact (SemiconjBy.exp_neg_mul_mul_exp_eq_self hsemiconj).symm

#print axioms exp_intertwining_real_scalar


-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem exponential_spectral_cut_vanishes
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (Y X Z : A) (a b ε C : ℝ)
    (hintertwine : Y * X = Z * Y)
    (hC : 1 ≤ C) (hgap : 2 * ε < b - a)
    (hneg : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (-(t • Z))‖ ≤ C * Real.exp (t * (ε - b)))
    (hpos : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • X)‖ ≤ C * Real.exp (t * (ε + a))) :
    Y = 0 := by
  let d : ℝ := b - a - 2 * ε
  have hd : 0 < d := by
    dsimp [d]
    linarith
  have hd' : 0 < b - a - 2 * ε := by
    simpa [d] using hd
  have hC2 : 1 ≤ C ^ 2 := by
    nlinarith [sq_nonneg (C - 1)]
  let t : ℝ := (Real.log (C ^ 2) + 1) / d
  have ht : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg
      (add_nonneg (Real.log_nonneg hC2) (by positivity))
      (le_of_lt hd)
  have harg : t * (2 * ε + a - b) = -(Real.log (C ^ 2) + 1) := by
    dsimp [t, d]
    field_simp [ne_of_gt hd']
    ring

  let Eminus : A := NormedSpace.exp (-(t • Z))
  let Eplus : A := NormedSpace.exp (t • X)
  let U : ℝ := C * Real.exp (t * (ε - b))
  let V : ℝ := C * Real.exp (t * (ε + a))
  let q : ℝ := C ^ 2 * Real.exp (t * (2 * ε + a - b))

  have hfactor :
      Real.exp (-(Real.log (C ^ 2) + 1)) =
        (C ^ 2)⁻¹ * Real.exp (-1) := by
    calc
      Real.exp (-(Real.log (C ^ 2) + 1)) =
          Real.exp (-Real.log (C ^ 2)) * Real.exp (-1) := by
            rw [neg_add, Real.exp_add]
      _ = (C ^ 2)⁻¹ * Real.exp (-1) := by
            rw [Real.exp_neg, Real.exp_log
              (lt_of_lt_of_le zero_lt_one hC2)]
  have hqeq : q = Real.exp (-1) := by
    dsimp [q]
    rw [harg]
    calc
      C ^ 2 * Real.exp (-(Real.log (C ^ 2) + 1)) =
          C ^ 2 * ((C ^ 2)⁻¹ * Real.exp (-1)) := by rw [hfactor]
      _ = Real.exp (-1) := by
        rw [← mul_assoc, mul_inv_cancel₀
          (ne_of_gt (lt_of_lt_of_le zero_lt_one hC2)), one_mul]
  have hqlt : q < 1 := by
    rw [hqeq]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

  have hexp : Eminus * Y * Eplus = Y :=
    (exp_intertwining_real_scalar Y X Z t hintertwine).symm

  have hEminus : ‖Eminus‖ ≤ U := by
    simpa [Eminus, U] using hneg t ht
  have hEplus : ‖Eplus‖ ≤ V := by
    simpa [Eplus, V] using hpos t ht
  have hUnonneg : 0 ≤ U := by
    dsimp [U]
    exact mul_nonneg (le_trans zero_le_one hC) (le_of_lt (Real.exp_pos _))
  have hnormProduct :
      ‖Eminus‖ * ‖Y‖ * ‖Eplus‖ ≤ U * ‖Y‖ * V := by
    calc
      ‖Eminus‖ * ‖Y‖ * ‖Eplus‖ ≤
          U * ‖Y‖ * ‖Eplus‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hEminus (norm_nonneg Y))
              (norm_nonneg Eplus)
      _ ≤ U * ‖Y‖ * V :=
            mul_le_mul_of_nonneg_left hEplus
              (mul_nonneg hUnonneg (norm_nonneg Y))

  have hcoef : U * V = q := by
    dsimp [U, V, q]
    calc
      (C * Real.exp (t * (ε - b))) *
          (C * Real.exp (t * (ε + a))) =
          C ^ 2 *
            (Real.exp (t * (ε - b)) * Real.exp (t * (ε + a))) := by ring
      _ = C ^ 2 *
          Real.exp (t * (ε - b) + t * (ε + a)) := by
            rw [← Real.exp_add]
      _ = C ^ 2 * Real.exp (t * (2 * ε + a - b)) :=
            congrArg (fun z : ℝ => C ^ 2 * Real.exp z) (by ring)

  have hnorm : ‖Y‖ ≤ q * ‖Y‖ := by
    calc
      ‖Y‖ = ‖Eminus * Y * Eplus‖ := congrArg norm hexp.symm
      _ ≤ ‖Eminus‖ * ‖Y‖ * ‖Eplus‖ := by
        calc
          ‖Eminus * Y * Eplus‖ = ‖(Eminus * Y) * Eplus‖ := rfl
          _ ≤ ‖Eminus * Y‖ * ‖Eplus‖ := norm_mul_le _ _
          _ ≤ (‖Eminus‖ * ‖Y‖) * ‖Eplus‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg Eplus)
      _ ≤ U * ‖Y‖ * V := hnormProduct
      _ = (U * V) * ‖Y‖ := by ring
      _ = q * ‖Y‖ := by rw [hcoef]

  by_contra hY
  have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hstrict : q * ‖Y‖ < ‖Y‖ := by
    calc
      q * ‖Y‖ < 1 * ‖Y‖ := mul_lt_mul_of_pos_right hqlt hYpos
      _ = ‖Y‖ := one_mul _
  exact (not_lt_of_ge hnorm) hstrict

#print axioms exponential_spectral_cut_vanishes

end QuasinilpotentExpIntertwining
