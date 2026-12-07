import AbrikosovCurlMagneticIntegral

/-!
# Magnetic energy under linear pullback on a measurable planar region

Abrikosov v2, Section 12.1, classical magnetic term.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The plane, classical curl (defined using the actual fderiv), one-form
pullback, standard column matrix, and restricted Lebesgue change of
variables are imported from the preceding modules.

For any measurable set Ω, the hypothesis is differentiability of A at
each point of Ω in the ambient plane, not differentiability merely
within Ω. No differentiability outside Ω is needed. The shifted squared
curl of A is required to be integrable only on Ω. The pulled-back density
is then integrable on the preimage of Ω. No sign of the determinant is
assumed: the shift uses the signed determinant, the integral prefactor
its absolute value. No weak derivatives or Sobolev assertions are made.

Source reviewed against the actual preceding files and the pinned
Mathlib declarations; not kernel-compiled in the delivery environment.
-/

open MeasureTheory

noncomputable section

namespace Abrikosov

/-- The pointwise magnetic density identity holds almost everywhere for
    volume restricted to the genuine preimage of a measurable region.
    In particular, no regularity of A outside that region is needed. -/
theorem curl_magnetic_density_pullback_ae_restrict
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (A : PullbackPlane → PullbackPlane) (b : ℝ)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hA : ∀ y ∈ Ω, DifferentiableAt ℝ A y) :
    (fun x : PullbackPlane =>
      (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2)
      =ᵐ[(volume : Measure PullbackPlane).restrict
        ((fun x : PullbackPlane => S x) ⁻¹' Ω)]
      (fun x : PullbackPlane =>
        (pullbackColumnMatrix S.toContinuousLinearMap).det ^ 2 *
          (planarCurl A (S x) -
            b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2) := by
  have hpre : MeasurableSet ((fun x : PullbackPlane => S x) ⁻¹' Ω) :=
    S.continuous.measurable hΩ
  apply ae_restrict_of_forall_mem hpre
  intro x hx
  have hx' : S x ∈ Ω := hx
  exact curl_magnetic_density_pullback S A b x (hA (S x) hx')

/-- Actual integrability on Ω suffices for integrability on S⁻¹ Ω of
    the transformed magnetic energy density. -/
theorem curl_magnetic_integrableOn
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (A : PullbackPlane → PullbackPlane) (b : ℝ)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hA : ∀ y ∈ Ω, DifferentiableAt ℝ A y)
    (hInt : IntegrableOn (fun y : PullbackPlane =>
      (planarCurl A y -
        b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2)
      Ω (volume : Measure PullbackPlane)) :
    IntegrableOn (fun x : PullbackPlane =>
      (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2)
      ((fun x : PullbackPlane => S x) ⁻¹' Ω)
      (volume : Measure PullbackPlane) := by
  let d : ℝ := (pullbackColumnMatrix S.toContinuousLinearMap).det
  let f : PullbackPlane → ℝ := fun y => (planarCurl A y - b / d) ^ 2
  let μ : Measure PullbackPlane := (volume : Measure PullbackPlane).restrict
    ((fun x : PullbackPlane => S x) ⁻¹' Ω)
  have hf : IntegrableOn f Ω (volume : Measure PullbackPlane) := hInt
  have hcomp : Integrable (fun x : PullbackPlane => f (S x)) μ :=
    planar_integrableOn_comp_linearEquiv S Ω hΩ f hf
  have hscaled : Integrable (fun x : PullbackPlane => d ^ 2 * f (S x)) μ :=
    hcomp.const_mul (d ^ 2)
  have hAE :
      (fun x : PullbackPlane =>
        (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2)
      =ᵐ[μ] (fun x : PullbackPlane => d ^ 2 * f (S x)) :=
    curl_magnetic_density_pullback_ae_restrict S A b Ω hΩ hA
  change Integrable (fun x : PullbackPlane =>
    (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2) μ
  exact hscaled.congr hAE.symm

/-- Magnetic energy change of variables on an arbitrary measurable Ω:
    ∫_{S⁻¹ Ω} (curl(P_S A) - b)^2
      = |det S| ∫_Ω (curl(A) - b / det S)^2.

    The integrals are Bochner set integrals for actual Euclidean volume.
    Only the right-hand integrand's integrability on Ω is assumed. -/
theorem curl_magnetic_setIntegral
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (A : PullbackPlane → PullbackPlane) (b : ℝ)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hA : ∀ y ∈ Ω, DifferentiableAt ℝ A y)
    (hInt : IntegrableOn (fun y : PullbackPlane =>
      (planarCurl A y -
        b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2)
      Ω (volume : Measure PullbackPlane)) :
    (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
      (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2
      ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det| *
        (∫ y in Ω, (planarCurl A y -
          b / (pullbackColumnMatrix S.toContinuousLinearMap).det) ^ 2
          ∂(volume : Measure PullbackPlane)) := by
  let d : ℝ := (pullbackColumnMatrix S.toContinuousLinearMap).det
  let f : PullbackPlane → ℝ := fun y => (planarCurl A y - b / d) ^ 2
  let μ : Measure PullbackPlane := (volume : Measure PullbackPlane).restrict
    ((fun x : PullbackPlane => S x) ⁻¹' Ω)
  have hf : IntegrableOn f Ω (volume : Measure PullbackPlane) := hInt
  have hd : d ≠ 0 := planar_jacobian_det_ne_zero S
  have habs : |d| ≠ 0 := ne_of_gt (abs_pos.mpr hd)
  have hscale : d ^ 2 * |d|⁻¹ = |d| := by
    calc
      d ^ 2 * |d|⁻¹ = |d| ^ 2 * |d|⁻¹ := by rw [sq_abs]
      _ = |d| := by rw [pow_two, mul_assoc, mul_inv_cancel₀ habs, mul_one]
  have hAE :
      (fun x : PullbackPlane =>
        (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2)
      =ᵐ[μ] (fun x : PullbackPlane => d ^ 2 * f (S x)) :=
    curl_magnetic_density_pullback_ae_restrict S A b Ω hΩ hA
  have hchange : (∫ x, f (S x) ∂μ) =
      |d|⁻¹ * (∫ y in Ω, f y ∂(volume : Measure PullbackPlane)) :=
    planar_setIntegral_comp_linearEquiv S Ω hΩ f hf
  change (∫ x,
    (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2 ∂μ) =
      |d| * (∫ y in Ω, f y ∂(volume : Measure PullbackPlane))
  calc
    (∫ x, (planarCurl (linearPullback S.toContinuousLinearMap A) x - b) ^ 2 ∂μ) =
        ∫ x, d ^ 2 * f (S x) ∂μ := integral_congr_ae hAE
    _ = d ^ 2 * (∫ x, f (S x) ∂μ) :=
      integral_const_mul (d ^ 2) (fun x : PullbackPlane => f (S x))
    _ = |d| * (∫ y in Ω, f y ∂(volume : Measure PullbackPlane)) := by
      rw [hchange, ← mul_assoc, hscale]

end Abrikosov

#print axioms Abrikosov.curl_magnetic_density_pullback
#print axioms Abrikosov.planar_jacobian_det_ne_zero
#print axioms Abrikosov.planar_integrableOn_comp_linearEquiv
#print axioms Abrikosov.planar_setIntegral_comp_linearEquiv
#print axioms Abrikosov.curl_magnetic_density_pullback_ae_restrict
#print axioms Abrikosov.curl_magnetic_integrableOn
#print axioms Abrikosov.curl_magnetic_setIntegral
