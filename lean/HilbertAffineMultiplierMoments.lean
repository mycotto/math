import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open MeasureTheory

private theorem integral_quadratic_unit (a b d : ℝ) :
    (∫ v in (0 : ℝ)..1, a * v ^ 2 + b * v ^ 1 + d) = a / 3 + b / 2 + d := by
  have ha : IntervalIntegrable (fun v : ℝ => a * v ^ 2) volume 0 1 :=
    (show Continuous (fun v : ℝ => a * v ^ 2) by fun_prop).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun v : ℝ => b * v ^ 1) volume 0 1 :=
    (show Continuous (fun v : ℝ => b * v ^ 1) by fun_prop).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun _ : ℝ => d) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ha.add hb) hd, intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  <;> ring

/-- First and second moments of the affine multiplier used in the Hilbert
sphere retraction manuscript, Section 2. -/
theorem retraction_affine_multiplier_moments
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let m : ℝ → ℝ := fun v => c + s * (Real.sqrt 3 * (2 * v - 1))
    (∫ v in (0 : ℝ)..1, m v) = c ∧
      (∫ v in (0 : ℝ)..1, (m v) ^ 2) = 1 := by
  intro m
  have hroot : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  let t : ℝ := s * Real.sqrt 3
  have ht : t ^ 2 = 3 * s ^ 2 := by
    dsimp [t]
    rw [mul_pow, hroot]
    ring
  have hm (v : ℝ) : m v = 0 * v ^ 2 + (2 * t) * v ^ 1 + (c - t) := by
    dsimp [m, t]
    ring
  have hm_sq (v : ℝ) : (m v) ^ 2 =
      (4 * t ^ 2) * v ^ 2 + (4 * t * (c - t)) * v ^ 1 + (c - t) ^ 2 := by
    rw [hm]
    ring
  constructor
  · simp_rw [hm]
    rw [integral_quadratic_unit]
    ring
  · simp_rw [hm_sq]
    rw [integral_quadratic_unit]
    calc
      _ = c ^ 2 + t ^ 2 / 3 := by ring
      _ = c ^ 2 + s ^ 2 := by rw [ht]; ring
      _ = 1 := hcs

#print axioms retraction_affine_multiplier_moments
