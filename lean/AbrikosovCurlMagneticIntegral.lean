import AbrikosovPlanarCurlPullback
import AbrikosovPlanarJacobian

/-!
# Full-plane magnetic energy under an invertible linear pullback

Abrikosov v2, Section 12, Theorem 12.1, classical magnetic term.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This file reuses the actual Euclidean plane, real continuous linear maps,
standard column matrix, Fréchet-derivative curl, and Lebesgue change of
variables of the two imported modules. No Jacobian or curl identity is
postulated. The signed determinant appears in the transformed field,
whereas its absolute value appears in the integral scaling factor.

The analytic hypotheses are differentiability of the original coefficient
field at every point and integrability of the shifted square of its curl
on the whole plane. Integrability of the pulled-back density is derived.
No weak derivative, Sobolev result, restricted-domain formula, or full
variational comparison is claimed here.

Source reviewed against the available upstream declarations and the pinned
Mathlib API. Not kernel-compiled in the delivery environment.
-/

open MeasureTheory

noncomputable section

namespace Abrikosov

/-- Pointwise magnetic density transformation. The differentiability
    assumption is only at S x; d is the signed determinant. -/
theorem curl_magnetic_density_pullback
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (A : PullbackPlane → PullbackPlane) (b : ℝ) (x : PullbackPlane)
    (hA : DifferentiableAt ℝ A (S x)) :
    (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2 =
      (pullbackColumnMatrix S.toContinuousLinearMap).det ^ 2 *
        (planarCurl A (S x) -
          b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2 := by
  let d : ℝ := (pullbackColumnMatrix S.toContinuousLinearMap).det
  have hd : d ≠ 0 := planar_jacobian_det_ne_zero S
  have hcurl : planarCurl (linearPullback S.toContinuousLinearMap A) x =
      d * planarCurl A (S x) :=
    planar_curl_linear_pullback S.toContinuousLinearMap A x hA
  change (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2 =
    d ^ 2 * (planarCurl A (S x) - b / d) ^ 2
  rw [hcurl]
  have hfactor : d * planarCurl A (S x) - b =
      d * (planarCurl A (S x) - b / d) := by
    field_simp [hd] <;> ring
  rw [hfactor, mul_pow]

/-- Integrability of the pulled-back squared magnetic defect follows
    from integrability of the original shifted squared curl. -/
theorem curl_magnetic_integrable
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (A : PullbackPlane → PullbackPlane) (b : ℝ)
    (hA : ∀ y : PullbackPlane, DifferentiableAt ℝ A y)
    (hInt : Integrable (fun y : PullbackPlane =>
      (planarCurl A y -
        b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2)
      (volume : Measure PullbackPlane)) :
    Integrable (fun x : PullbackPlane =>
      (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2)
      (volume : Measure PullbackPlane) := by
  let d : ℝ := (pullbackColumnMatrix S.toContinuousLinearMap).det
  let f : PullbackPlane → ℝ := fun y => (planarCurl A y - b / d) ^ 2
  have hf : Integrable f (volume : Measure PullbackPlane) := hInt
  have hcomp : Integrable (fun x : PullbackPlane => f (S x))
      (volume : Measure PullbackPlane) :=
    planar_integrable_comp_linearEquiv S f hf
  have hscaled : Integrable (fun x : PullbackPlane => d ^ 2 * f (S x))
      (volume : Measure PullbackPlane) := hcomp.const_mul (d ^ 2)
  apply hscaled.congr
  exact Filter.Eventually.of_forall fun x : PullbackPlane =>
    (curl_magnetic_density_pullback S A b x (hA (S x))).symm

/-- Whole-plane Bochner integral identity for the magnetic term.

    ∫ (curl(P_S A) - b)^2 = |det S| ∫ (curl A - b/det S)^2.

    There is no sign assumption on det S. In particular, the shift
    b/det S uses the signed determinant, not its absolute value. -/
theorem curl_magnetic_integral
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (A : PullbackPlane → PullbackPlane) (b : ℝ)
    (hA : ∀ y : PullbackPlane, DifferentiableAt ℝ A y)
    (hInt : Integrable (fun y : PullbackPlane =>
      (planarCurl A y -
        b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2)
      (volume : Measure PullbackPlane)) :
    (∫ x, (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2
      ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det| *
        (∫ y, (planarCurl A y -
          b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2
          ∂(volume : Measure PullbackPlane)) := by
  let d : ℝ := (pullbackColumnMatrix S.toContinuousLinearMap).det
  let f : PullbackPlane → ℝ := fun y => (planarCurl A y - b / d) ^ 2
  have hf : Integrable f (volume : Measure PullbackPlane) := hInt
  have hd : d ≠ 0 := planar_jacobian_det_ne_zero S
  have habs : |d| ≠ 0 := ne_of_gt (abs_pos.mpr hd)
  have hscale : d ^ 2 * |d|⁻¹ = |d| := by
    calc
      d ^ 2 * |d|⁻¹ = |d| ^ 2 * |d|⁻¹ := by rw [sq_abs]
      _ = |d| := by rw [pow_two, mul_assoc, mul_inv_cancel₀ habs, mul_one]
  have hchange : (∫ x, f (S x) ∂(volume : Measure PullbackPlane)) =
      |d|⁻¹ * (∫ y, f y ∂(volume : Measure PullbackPlane)) :=
    planar_integral_comp_linearEquiv S f hf
  change (∫ x, (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2
    ∂(volume : Measure PullbackPlane)) =
      |d| * (∫ y, f y ∂(volume : Measure PullbackPlane))
  calc
    (∫ x, (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2
      ∂(volume : Measure PullbackPlane)) =
        ∫ x, d ^ 2 * f (S x) ∂(volume : Measure PullbackPlane) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x : PullbackPlane =>
        curl_magnetic_density_pullback S A b x (hA (S x))
    _ = d ^ 2 * (∫ x, f (S x) ∂(volume : Measure PullbackPlane)) :=
      integral_const_mul (d ^ 2) (fun x : PullbackPlane => f (S x))
    _ = |d| * (∫ y, f y ∂(volume : Measure PullbackPlane)) := by
      rw [hchange, ← mul_assoc, hscale]

end Abrikosov

#print axioms Abrikosov.planar_curl_linear_pullback
#print axioms Abrikosov.planar_jacobian_det_ne_zero
#print axioms Abrikosov.planar_integrable_comp_linearEquiv
#print axioms Abrikosov.planar_integral_comp_linearEquiv
#print axioms Abrikosov.curl_magnetic_density_pullback
#print axioms Abrikosov.curl_magnetic_integrable
#print axioms Abrikosov.curl_magnetic_integral
