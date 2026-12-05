import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith

/-! The exceptional p=4 angular algebra in §4 of DOI 10.5281/zenodo.24837989. -/
namespace LandauExceptionalAngle

theorem p4_special_angle_algebra (θ ψ : ℝ) :
    ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) +
        Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2 =
      3 + 2 * (Real.cos θ + Real.cos ψ + Real.cos (θ - ψ)) ∧
    |‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ - 1| ≤
      ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp ((ψ : ℂ) * Complex.I)‖ := by
  constructor
  · rw [Complex.sq_norm, Complex.exp_ofReal_mul_I θ, Complex.exp_ofReal_mul_I ψ]
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin,
      Complex.I_re, Complex.I_im, Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq ψ]
  · simpa [sub_neg_eq_add] using
      (abs_norm_sub_norm_le
        ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I))
        (-Complex.exp ((ψ : ℂ) * Complex.I)))

#print axioms p4_special_angle_algebra


theorem first_angle_distance_estimate (t : ℝ)
    (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi / 2) :
    |t - Real.pi / 3| ≤ Real.pi * |Real.cos t - (1 : ℝ) / 2| := by
  let m : ℝ := (t + Real.pi / 3) / 2
  let d : ℝ := (t - Real.pi / 3) / 2

  have hmlo : Real.pi / 6 ≤ m := by
    dsimp [m]
    linarith [ht0]

  have hmhi : m ≤ Real.pi / 2 := by
    dsimp [m]
    nlinarith [htπ, Real.pi_pos]

  have hdlo : -(Real.pi / 2) ≤ d := by
    dsimp [d]
    nlinarith [ht0, Real.pi_pos]

  have hdhi : d ≤ Real.pi / 2 := by
    dsimp [d]
    nlinarith [htπ, Real.pi_pos]

  have hdabs : |d| ≤ Real.pi / 2 := abs_le.mpr ⟨hdlo, hdhi⟩

  have hsinm : (1 : ℝ) / 2 ≤ Real.sin m := by
    have hsin :
        Real.sin (Real.pi / 6) ≤ Real.sin m :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) hmhi hmlo
    simpa using hsin

  have hsinm0 : 0 ≤ Real.sin m :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hsinm

  have hdiff :
      Real.cos t - (1 : ℝ) / 2 =
        (-2) * Real.sin m * Real.sin d := by
    simpa [m, d, Real.cos_pi_div_three] using
      (Real.cos_sub_cos t (Real.pi / 3))

  have habsdiff :
      |Real.cos t - (1 : ℝ) / 2| =
        2 * Real.sin m * |Real.sin d| := by
    rw [hdiff, abs_mul, abs_mul]
    rw [abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
    rw [abs_of_nonneg hsinm0]
    ring

  have hjordan : (2 / Real.pi) * |d| ≤ |Real.sin d| :=
    Real.mul_abs_le_abs_sin hdabs

  have hfac : 1 ≤ 2 * Real.sin m := by
    linarith [hsinm]

  have hprod : |Real.sin d| ≤ 2 * Real.sin m * |Real.sin d| := by
    calc
      |Real.sin d| = 1 * |Real.sin d| := by ring
      _ ≤ (2 * Real.sin m) * |Real.sin d| :=
        mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

  have hcoslower :
      (2 / Real.pi) * |d| ≤ |Real.cos t - (1 : ℝ) / 2| := by
    rw [habsdiff]
    exact hjordan.trans hprod

  have hdelta : 2 * |d| = |t - Real.pi / 3| := by
    dsimp [d]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring

  calc
    |t - Real.pi / 3| = 2 * |d| := hdelta.symm
    _ = Real.pi * ((2 / Real.pi) * |d|) := by
      field_simp [ne_of_gt Real.pi_pos]
    _ ≤ Real.pi * |Real.cos t - (1 : ℝ) / 2| :=
      mul_le_mul_of_nonneg_left hcoslower (le_of_lt Real.pi_pos)

#print axioms first_angle_distance_estimate


-- Append after the declarations of `first_angle_distance_estimate`
-- and `p4_special_angle_algebra`.

theorem half_angle_norm_formula (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)‖ =
      2 * Real.cos (|θ| / 2) := by
  let A : ℂ := (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)

  have hrewrite :
      (1 : ℂ) +
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
        ((1 + Real.cos θ : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    push_cast
    ring

  have hnormSq : Complex.normSq A = 2 + 2 * Real.cos θ := by
    dsimp [A]
    rw [Complex.exp_ofReal_mul_I θ, hrewrite, Complex.normSq_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq θ]

  have hnorm : ‖A‖ = Real.sqrt (2 + 2 * Real.cos θ) := by
    rw [Complex.norm_def, hnormSq]

  have hcosHalf :
      Real.cos (|θ| / 2) =
        Real.sqrt ((1 + Real.cos |θ|) / 2) :=
    Real.cos_half (x := |θ|)
      (by nlinarith [Real.pi_pos, abs_nonneg θ]) hθ

  have hrad : 0 ≤ (1 + Real.cos θ) / 2 := by
    nlinarith [Real.neg_one_le_cos θ]

  have hhalfSq :
      Real.cos (|θ| / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    rw [hcosHalf, Real.cos_abs, Real.sq_sqrt hrad]

  have hradNorm : 0 ≤ 2 + 2 * Real.cos θ := by
    nlinarith [Real.neg_one_le_cos θ]

  have hhalfLo : -(Real.pi / 2) ≤ |θ| / 2 := by
    nlinarith [Real.pi_pos, abs_nonneg θ]

  have hhalfHi : |θ| / 2 ≤ Real.pi / 2 := by
    nlinarith [hθ]

  have hcosNonneg : 0 ≤ Real.cos (|θ| / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le hhalfLo hhalfHi

  have hvalueNonneg : 0 ≤ 2 * Real.cos (|θ| / 2) :=
    mul_nonneg (by norm_num) hcosNonneg

  have hvalueSq :
      (2 * Real.cos (|θ| / 2)) ^ 2 = 2 + 2 * Real.cos θ := by
    nlinarith [hhalfSq]

  have hroot :
      Real.sqrt (2 + 2 * Real.cos θ) =
        2 * Real.cos (|θ| / 2) :=
    (Real.sqrt_eq_iff_eq_sq hradNorm hvalueNonneg).2 hvalueSq.symm

  change ‖A‖ = 2 * Real.cos (|θ| / 2)
  rw [hnorm, hroot]

theorem p4_first_angle_bound (θ ψ : ℝ) (hθ : |θ| ≤ Real.pi) :
    |(|θ| - 2 * Real.pi / 3)| ≤
      Real.pi *
        ‖(1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp ((ψ : ℂ) * Complex.I)‖ := by
  let t : ℝ := |θ| / 2
  let A : ℂ := (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)
  let Z : ℂ := A + Complex.exp ((ψ : ℂ) * Complex.I)

  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity

  have htπ : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [hθ]

  have hangle := first_angle_distance_estimate t ht0 htπ

  have hnormA : ‖A‖ = 2 * Real.cos t := by
    simpa [A, t] using half_angle_norm_formula θ hθ

  have hp4 : |‖A‖ - 1| ≤ ‖Z‖ := by
    simpa [A, Z] using (p4_special_angle_algebra θ ψ).2

  have hgap : |2 * Real.cos t - 1| ≤ ‖Z‖ := by
    calc
      |2 * Real.cos t - 1| = |‖A‖ - 1| := by rw [hnormA]
      _ ≤ ‖Z‖ := hp4

  have hnormdiff :
      |2 * Real.cos t - 1| = 2 * |Real.cos t - (1 : ℝ) / 2| := by
    calc
      |2 * Real.cos t - 1| =
          |2 * (Real.cos t - (1 : ℝ) / 2)| := by
            congr 1; ring
      _ = |2| * |Real.cos t - (1 : ℝ) / 2| := abs_mul _ _
      _ = 2 * |Real.cos t - (1 : ℝ) / 2| := by norm_num

  have hdist :
      |(|θ| - 2 * Real.pi / 3)| = 2 * |t - Real.pi / 3| := by
    dsimp [t]
    calc
      |(|θ| - 2 * Real.pi / 3)| =
          |2 * (|θ| / 2 - Real.pi / 3)| := by
            congr 1; ring
      _ = |2| * |(|θ| / 2 - Real.pi / 3)| := abs_mul _ _
      _ = 2 * |(|θ| / 2 - Real.pi / 3)| := by norm_num

  change
    |(|θ| - 2 * Real.pi / 3)| ≤ Real.pi * ‖Z‖
  calc
    |(|θ| - 2 * Real.pi / 3)| = 2 * |t - Real.pi / 3| := hdist
    _ ≤ 2 * (Real.pi * |Real.cos t - (1 : ℝ) / 2|) :=
      mul_le_mul_of_nonneg_left hangle (by norm_num)
    _ = Real.pi * |2 * Real.cos t - 1| := by
      calc
        _ = Real.pi * (2 * |Real.cos t - (1 : ℝ) / 2|) := by ring
        _ = Real.pi * |2 * Real.cos t - 1| := by rw [← hnormdiff]
    _ ≤ Real.pi * ‖Z‖ :=
      mul_le_mul_of_nonneg_left hgap (le_of_lt Real.pi_pos)

#print axioms p4_first_angle_bound


noncomputable def circleExp (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ))

noncomputable def circleSum (θ ψ : ℝ) : ℂ :=
  (1 : ℂ) + circleExp θ + circleExp ψ

theorem circleExp_sub_norm (x y : ℝ) :
    ‖circleExp x - circleExp y‖ =
      2 * |Real.sin ((x - y) / 2)| := by
  have harg :
      Complex.I * (x : ℂ) =
        Complex.I * (y : ℂ) + Complex.I * ((x - y : ℝ) : ℂ) := by
    push_cast
    ring
  have hfactor :
      circleExp x - circleExp y =
        circleExp y * (circleExp (x - y) - 1) := by
    dsimp [circleExp]
    calc
      Complex.exp (Complex.I * (x : ℂ)) -
          Complex.exp (Complex.I * (y : ℂ)) =
        Complex.exp
            (Complex.I * (y : ℂ) + Complex.I * ((x - y : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (y : ℂ)) := by rw [harg]
      _ = Complex.exp (Complex.I * (y : ℂ)) *
            Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (y : ℂ)) := by rw [Complex.exp_add]
      _ = Complex.exp (Complex.I * (y : ℂ)) *
            (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by ring
  calc
    ‖circleExp x - circleExp y‖ =
        ‖circleExp y * (circleExp (x - y) - 1)‖ := by rw [hfactor]
    _ = 1 * ‖circleExp (x - y) - 1‖ := by
      simp only [Complex.norm_mul, circleExp, Complex.norm_exp_I_mul_ofReal]
    _ = 2 * |Real.sin ((x - y) / 2)| := by
      rw [one_mul]
      change
        ‖Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1‖ =
          2 * |Real.sin ((x - y) / 2)|
      rw [Complex.norm_exp_I_mul_ofReal_sub_one]
      simp [Real.norm_eq_abs]

theorem circleExp_sub_norm_le (x y : ℝ) :
    ‖circleExp x - circleExp y‖ ≤ |x - y| := by
  rw [circleExp_sub_norm]
  calc
    2 * |Real.sin ((x - y) / 2)| ≤ 2 * |(x - y) / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |x - y| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring

theorem circleExp_sub_norm_lower {x y : ℝ}
    (hxy : |x - y| ≤ Real.pi) :
    (2 / Real.pi) * |x - y| ≤ ‖circleExp x - circleExp y‖ := by
  have hhalf : |(x - y) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hxy]
  have hjordan :
      (2 / Real.pi) * |(x - y) / 2| ≤
        |Real.sin ((x - y) / 2)| :=
    Real.mul_abs_le_abs_sin hhalf
  have hscale :
      (2 / Real.pi) * |x - y| =
        2 * ((2 / Real.pi) * |(x - y) / 2|) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp [ne_of_gt Real.pi_pos]
  calc
    (2 / Real.pi) * |x - y| =
        2 * ((2 / Real.pi) * |(x - y) / 2|) := hscale
    _ ≤ 2 * |Real.sin ((x - y) / 2)| :=
      mul_le_mul_of_nonneg_left hjordan (by norm_num)
    _ = ‖circleExp x - circleExp y‖ := (circleExp_sub_norm x y).symm

theorem second_angle_bound
    (θ ψ θ₀ ψ₀ : ℝ)
    (hcancel : circleSum θ₀ ψ₀ = 0)
    (hψ : |ψ - ψ₀| ≤ Real.pi)
    (hθ : |θ - θ₀| ≤ Real.pi * ‖circleSum θ ψ‖) :
    |ψ - ψ₀| ≤
      (Real.pi / 2) * (1 + Real.pi) * ‖circleSum θ ψ‖ := by
  have hcancel' :
      (1 : ℂ) + circleExp θ₀ + circleExp ψ₀ = 0 := by
    simpa [circleSum] using hcancel

  have hzdiff :
      circleSum θ ψ =
        (circleExp θ - circleExp θ₀) +
          (circleExp ψ - circleExp ψ₀) := by
    calc
      circleSum θ ψ =
          ((1 : ℂ) + circleExp θ₀ + circleExp ψ₀) +
            (circleExp θ - circleExp θ₀) +
            (circleExp ψ - circleExp ψ₀) := by
              dsimp [circleSum]
              ring
      _ = (circleExp θ - circleExp θ₀) +
            (circleExp ψ - circleExp ψ₀) := by
              rw [hcancel']
              simp

  have hψeq :
      circleExp ψ - circleExp ψ₀ =
        circleSum θ ψ - (circleExp θ - circleExp θ₀) := by
    rw [hzdiff]
    ring

  have htriangle :
      ‖circleExp ψ - circleExp ψ₀‖ ≤
        ‖circleSum θ ψ‖ + ‖circleExp θ - circleExp θ₀‖ := by
    rw [hψeq, sub_eq_add_neg]
    calc
      ‖circleSum θ ψ + -(circleExp θ - circleExp θ₀)‖ ≤
          ‖circleSum θ ψ‖ + ‖-(circleExp θ - circleExp θ₀)‖ :=
        norm_add_le _ _
      _ = ‖circleSum θ ψ‖ + ‖circleExp θ - circleExp θ₀‖ := by simp only [norm_neg]

  have hθchord :
      ‖circleExp θ - circleExp θ₀‖ ≤
        Real.pi * ‖circleSum θ ψ‖ :=
    (circleExp_sub_norm_le θ θ₀).trans hθ

  have hψchord :
      ‖circleExp ψ - circleExp ψ₀‖ ≤
        (1 + Real.pi) * ‖circleSum θ ψ‖ := by
    calc
      ‖circleExp ψ - circleExp ψ₀‖ ≤
          ‖circleSum θ ψ‖ + ‖circleExp θ - circleExp θ₀‖ :=
        htriangle
      _ ≤ ‖circleSum θ ψ‖ + Real.pi * ‖circleSum θ ψ‖ :=
        by linarith only [hθchord]
      _ = (1 + Real.pi) * ‖circleSum θ ψ‖ := by ring

  have hψlower :
      (2 / Real.pi) * |ψ - ψ₀| ≤
        ‖circleExp ψ - circleExp ψ₀‖ :=
    circleExp_sub_norm_lower hψ

  have hπhalf : 0 ≤ Real.pi / 2 := by positivity

  calc
    |ψ - ψ₀| =
        (Real.pi / 2) * ((2 / Real.pi) * |ψ - ψ₀|) := by
          field_simp [ne_of_gt Real.pi_pos]
    _ ≤ (Real.pi / 2) * ‖circleExp ψ - circleExp ψ₀‖ :=
      mul_le_mul_of_nonneg_left hψlower hπhalf
    _ ≤ (Real.pi / 2) * ((1 + Real.pi) * ‖circleSum θ ψ‖) :=
      mul_le_mul_of_nonneg_left hψchord hπhalf
    _ = (Real.pi / 2) * (1 + Real.pi) * ‖circleSum θ ψ‖ := by ring

#print axioms second_angle_bound


-- Continue after the declarations of `circleExp`, `circleSum`,
-- `p4_first_angle_bound`, and `second_angle_bound`.

noncomputable def thetaRef (θ : ℝ) : ℝ :=
  if θ < 0 then -(2 * Real.pi / 3) else 2 * Real.pi / 3

noncomputable def psiRef (θ : ℝ) : ℝ :=
  -thetaRef θ

theorem explicit_54
    (θ ψ : ℝ)
    (hθ : |θ| ≤ Real.pi)
    (hψ : |ψ - psiRef θ| ≤ Real.pi) :
    (θ - thetaRef θ) ^ 2 + (ψ - psiRef θ) ^ 2 ≤
      54 * ‖circleSum θ ψ‖ ^ 2 := by
  let c : ℝ := 2 * Real.pi / 3
  let K : ℝ := (Real.pi / 2) * (1 + Real.pi)

  have hcosC : Real.cos c = -(1 : ℝ) / 2 := by
    have hc : c = Real.pi - Real.pi / 3 := by
      dsimp [c]
      ring
    rw [hc, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num

  have hExp (x : ℝ) :
      circleExp x =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    dsimp [circleExp]
    calc
      Complex.exp (Complex.I * (x : ℂ)) =
          Complex.exp ((x : ℂ) * Complex.I) := by
            congr 1
            ring
      _ = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I :=
        Complex.exp_ofReal_mul_I x

  have hpair (x : ℝ) :
      circleExp x + circleExp (-x) =
        ((2 * Real.cos x : ℝ) : ℂ) := by
    rw [hExp x, hExp (-x), Real.cos_neg, Real.sin_neg]
    push_cast
    ring

  have hcancelPos :
      (1 : ℂ) + (circleExp c + circleExp (-c)) = 0 := by
    rw [hpair c, hcosC]
    norm_num

  have hcancelNeg :
      (1 : ℂ) + (circleExp (-c) + circleExp c) = 0 := by
    rw [add_comm (circleExp (-c)) (circleExp c), hpair c, hcosC]
    norm_num

  have hcancel : circleSum (thetaRef θ) (psiRef θ) = 0 := by
    by_cases hneg : θ < 0
    · have hθ₀ : thetaRef θ = -c := by
        simp [thetaRef, hneg, c]
      have hψ₀ : psiRef θ = c := by
        simp [psiRef, hθ₀]
      rw [hθ₀, hψ₀]
      simpa [circleSum, add_assoc] using hcancelNeg
    · have hθ₀ : thetaRef θ = c := by
        simp [thetaRef, hneg, c]
      have hψ₀ : psiRef θ = -c := by
        simp [psiRef, hθ₀]
      rw [hθ₀, hψ₀]
      simpa [circleSum, add_assoc] using hcancelPos

  have hthetaDev :
      |θ - thetaRef θ| = |(|θ| - c)| := by
    by_cases hneg : θ < 0
    · have hθ₀ : thetaRef θ = -c := by
        simp [thetaRef, hneg, c]
      have hθabs : |θ| = -θ := abs_of_neg hneg
      rw [hθ₀, hθabs]
      calc
        |θ - -c| = |θ + c| := by congr 1; ring
        _ = |-((-θ) - c)| := by
          rw [show θ + c = -((-θ) - c) by ring]
        _ = |(-θ) - c| := abs_neg _
    · have hθ₀ : thetaRef θ = c := by
        simp [thetaRef, hneg, c]
      have hθabs : |θ| = θ := abs_of_nonneg (le_of_not_gt hneg)
      rw [hθ₀, hθabs]

  have hthetaBound :
      |θ - thetaRef θ| ≤ Real.pi * ‖circleSum θ ψ‖ := by
    calc
      |θ - thetaRef θ| = |(|θ| - c)| := hthetaDev
      _ ≤ Real.pi * ‖circleSum θ ψ‖ := by
        simpa [c, circleSum, circleExp, mul_comm] using p4_first_angle_bound θ ψ hθ

  have hpsiBound :
      |ψ - psiRef θ| ≤ K * ‖circleSum θ ψ‖ := by
    simpa [K] using
      (second_angle_bound θ ψ (thetaRef θ) (psiRef θ)
        hcancel hψ hthetaBound)

  have hπupper : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2

  have hπsq : Real.pi ^ 2 ≤ 10 := by
    calc
      Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [Real.pi_pos]) hπupper.le
      _ ≤ 10 := by norm_num

  have hπhalf : Real.pi / 2 ≤ (3.15 : ℝ) / 2 := by
    nlinarith [hπupper]

  have honeplus : 1 + Real.pi ≤ (4.15 : ℝ) := by
    linarith [hπupper]

  have hKnonneg : 0 ≤ K := by
    dsimp [K]
    positivity

  have hKbound :
      K ≤ ((3.15 : ℝ) / 2) * (4.15 : ℝ) := by
    dsimp [K]
    calc
      Real.pi / 2 * (1 + Real.pi) ≤
          ((3.15 : ℝ) / 2) * (1 + Real.pi) :=
        mul_le_mul_of_nonneg_right hπhalf (by positivity)
      _ ≤ ((3.15 : ℝ) / 2) * (4.15 : ℝ) :=
        mul_le_mul_of_nonneg_left honeplus (by positivity)

  have hKsq : K ^ 2 ≤ 43 := by
    have hBnonneg : 0 ≤ ((3.15 : ℝ) / 2) * (4.15 : ℝ) := by
      positivity
    have hsq :
        K ^ 2 ≤ (((3.15 : ℝ) / 2) * (4.15 : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [hKnonneg, hBnonneg]) hKbound
    exact hsq.trans (by norm_num)

  have hcoeff : Real.pi ^ 2 + K ^ 2 ≤ 54 := by
    calc
      Real.pi ^ 2 + K ^ 2 ≤ 10 + 43 :=
        add_le_add hπsq hKsq
      _ ≤ 54 := by norm_num

  have hNnonneg : 0 ≤ ‖circleSum θ ψ‖ := norm_nonneg _
  have hthetaRhsNonneg :
      0 ≤ Real.pi * ‖circleSum θ ψ‖ :=
    mul_nonneg (le_of_lt Real.pi_pos) hNnonneg
  have hpsiRhsNonneg :
      0 ≤ K * ‖circleSum θ ψ‖ :=
    mul_nonneg hKnonneg hNnonneg

  have hthetaSq :
      (θ - thetaRef θ) ^ 2 ≤
        (Real.pi * ‖circleSum θ ψ‖) ^ 2 := by
    apply (sq_le_sq).2
    simpa [abs_of_nonneg hthetaRhsNonneg] using hthetaBound

  have hpsiSq :
      (ψ - psiRef θ) ^ 2 ≤
        (K * ‖circleSum θ ψ‖) ^ 2 := by
    apply (sq_le_sq).2
    simpa [abs_of_nonneg hpsiRhsNonneg] using hpsiBound

  calc
    (θ - thetaRef θ) ^ 2 + (ψ - psiRef θ) ^ 2 ≤
        (Real.pi * ‖circleSum θ ψ‖) ^ 2 +
          (K * ‖circleSum θ ψ‖) ^ 2 :=
      add_le_add hthetaSq hpsiSq
    _ = (Real.pi ^ 2 + K ^ 2) * ‖circleSum θ ψ‖ ^ 2 := by ring
    _ ≤ 54 * ‖circleSum θ ψ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

#print axioms explicit_54

-- Continue after the declarations of `circleExp`, `circleSum`, and `explicit_54`.

theorem exists_periodic_representative (ψ c : ℝ) :
    ∃ k : ℤ,
      |(ψ - 2 * Real.pi * (k : ℝ)) - c| ≤ Real.pi ∧
      circleExp (ψ - 2 * Real.pi * (k : ℝ)) = circleExp ψ := by
  let q : ℝ := (ψ - c + Real.pi) / (2 * Real.pi)
  let k : ℤ := Int.floor q
  let ψ' : ℝ := ψ - 2 * Real.pi * (k : ℝ)

  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfloorLo : (k : ℝ) ≤ q := by
    dsimp [k]
    exact Int.floor_le q
  have hfloorHi : q < (k : ℝ) + 1 := by
    dsimp [k]
    exact Int.lt_floor_add_one q

  have hqLo : 0 ≤ q - (k : ℝ) := sub_nonneg.mpr hfloorLo
  have hqHi : q - (k : ℝ) < 1 := by linarith

  have hdev :
      ψ' - c = (2 * Real.pi) * (q - (k : ℝ)) - Real.pi := by
    dsimp [ψ', q]
    field_simp [ne_of_gt h2pi]
    ring

  have hscaledLo :
      0 ≤ (2 * Real.pi) * (q - (k : ℝ)) :=
    mul_nonneg h2pi.le hqLo
  have hscaledHi :
      (2 * Real.pi) * (q - (k : ℝ)) < 2 * Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hqHi h2pi

  have hbound : |ψ' - c| ≤ Real.pi := by
    apply abs_le.mpr
    constructor
    · rw [hdev]
      linarith
    · rw [hdev]
      linarith

  have harg :
      Complex.I * (ψ' : ℂ) =
        Complex.I * (ψ : ℂ) +
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp [ψ']
    push_cast
    ring

  have hperiod : circleExp ψ' = circleExp ψ := by
    dsimp [circleExp]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    simp

  exact ⟨k, by simpa [ψ'] using hbound, by simpa [ψ'] using hperiod⟩

theorem exists_selected_angle_explicit_54
    (θ ψ : ℝ) (hθ : |θ| ≤ Real.pi) :
    ∃ ψ' : ℝ,
      |ψ' - psiRef θ| ≤ Real.pi ∧
      circleExp ψ' = circleExp ψ ∧
      (θ - thetaRef θ) ^ 2 + (ψ' - psiRef θ) ^ 2 ≤
        54 * ‖circleSum θ ψ‖ ^ 2 := by
  obtain ⟨k, hclose, hperiod⟩ :=
    exists_periodic_representative ψ (psiRef θ)
  let ψ' : ℝ := ψ - 2 * Real.pi * (k : ℝ)

  have hclose' : |ψ' - psiRef θ| ≤ Real.pi := by
    simpa [ψ'] using hclose
  have hperiod' : circleExp ψ' = circleExp ψ := by
    simpa [ψ'] using hperiod
  have hsum : circleSum θ ψ' = circleSum θ ψ := by
    simp [circleSum, hperiod']

  refine ⟨ψ', hclose', hperiod', ?_⟩
  have hbound := explicit_54 θ ψ' hθ hclose'
  simpa [hsum] using hbound

#print axioms exists_selected_angle_explicit_54

end LandauExceptionalAngle
