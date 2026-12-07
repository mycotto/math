import AbrikosovLinearPullbackDerivative
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Planar linear Jacobian and Bochner change of variables

Abrikosov v2, Section 12, Theorem 12.1: classical linear measure scaling.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

`PullbackPlane` is the real Euclidean space `EuclideanSpace ℝ (Fin 2)`.
`pullbackColumnMatrix` is the existing actual standard-orthonormal-basis
matrix (output coordinate first, input coordinate second). We use the
canonical Mathlib Lebesgue volume of this Euclidean space, not a formal
energy or a postulated Jacobian. In particular, orientation-reversing
linear equivalences are allowed and the scaling factor is the inverse
absolute determinant.

The final two lemmas also give the measurable-domain version, useful
for a planar slice. No differentiability of the integrand, weak
covariant derivatives, Sobolev pullback, or variational comparison is
asserted. This file is source-reviewed against the pinned Mathlib API,
not kernel-compiled in the delivery environment.
-/

open MeasureTheory

noncomputable section

namespace Abrikosov

/-- The determinant of the actual column matrix is the determinant of
    the underlying real linear endomorphism used by the Haar theorem. -/
theorem planar_column_det_eq_linearMap_det
    (S : PullbackPlane ≃L[ℝ] PullbackPlane) :
    (pullbackColumnMatrix S.toContinuousLinearMap).det =
      LinearMap.det S.toLinearEquiv.toLinearMap := by
  unfold pullbackColumnMatrix
  exact LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    S.toLinearEquiv.toLinearMap

/-- Nonsingularity is a consequence of the actual linear equivalence. -/
theorem planar_jacobian_det_ne_zero
    (S : PullbackPlane ≃L[ℝ] PullbackPlane) :
    (pullbackColumnMatrix S.toContinuousLinearMap).det ≠ 0 := by
  rw [planar_column_det_eq_linearMap_det]
  exact S.toLinearEquiv.isUnit_det'.ne_zero

/-- Pushforward of canonical Euclidean Lebesgue volume by S is
    `|det S|⁻¹` times the original volume. The determinant is the
    determinant of the existing real column matrix. -/
theorem planar_map_volume_linearEquiv
    (S : PullbackPlane ≃L[ℝ] PullbackPlane) :
    Measure.map (fun x : PullbackPlane => S x)
        (volume : Measure PullbackPlane) =
      ENNReal.ofReal (|(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹) •
        (volume : Measure PullbackPlane) := by
  have hdet : LinearMap.det S.toLinearEquiv.toLinearMap ≠ 0 :=
    S.toLinearEquiv.isUnit_det'.ne_zero
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure PullbackPlane) (f := S.toLinearEquiv.toLinearMap) hdet
  rw [abs_inv, ← planar_column_det_eq_linearMap_det S] at h
  exact h

/-- Actual integrability of a real integrand is preserved by composition
    with the linear equivalence. -/
theorem planar_integrable_comp_linearEquiv
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (f : PullbackPlane → ℝ)
    (hf : Integrable f (volume : Measure PullbackPlane)) :
    Integrable (fun x : PullbackPlane => f (S x))
      (volume : Measure PullbackPlane) := by
  have hfmap : Integrable f
      (Measure.map (fun x : PullbackPlane => S x)
        (volume : Measure PullbackPlane)) := by
    rw [planar_map_volume_linearEquiv S]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hfmap.comp_measurable S.continuous.measurable

/-- Bochner change of variables on the whole Euclidean plane. -/
theorem planar_integral_comp_linearEquiv
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (f : PullbackPlane → ℝ)
    (hf : Integrable f (volume : Measure PullbackPlane)) :
    (∫ x, f (S x) ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹ *
        (∫ y, f y ∂(volume : Measure PullbackPlane)) := by
  have hfmap : Integrable f
      (Measure.map (fun x : PullbackPlane => S x)
        (volume : Measure PullbackPlane)) := by
    rw [planar_map_volume_linearEquiv S]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  calc
    (∫ x, f (S x) ∂(volume : Measure PullbackPlane)) =
        ∫ y, f y ∂Measure.map (fun x : PullbackPlane => S x)
          (volume : Measure PullbackPlane) :=
      (integral_map S.continuous.measurable.aemeasurable
        hfmap.aestronglyMeasurable).symm
    _ = _ := by
      rw [planar_map_volume_linearEquiv S, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), smul_eq_mul]

/-- The corresponding pushforward of the volume restricted to a genuine
    measurable preimage. No domain-change formula is assumed. -/
theorem planar_map_volume_restrict_preimage
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (D : Set PullbackPlane) (hD : MeasurableSet D) :
    Measure.map (fun x : PullbackPlane => S x)
      ((volume : Measure PullbackPlane).restrict
        ((fun x : PullbackPlane => S x) ⁻¹' D)) =
      ENNReal.ofReal (|(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹) •
        (volume : Measure PullbackPlane).restrict D := by
  rw [← Measure.restrict_map S.continuous.measurable hD,
    planar_map_volume_linearEquiv S, Measure.restrict_smul]

/-- Integrability on the transformed domain follows from integrability
    on D, using the actual pushforward of the restricted measure. -/
theorem planar_integrableOn_comp_linearEquiv
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (D : Set PullbackPlane) (hD : MeasurableSet D)
    (f : PullbackPlane → ℝ)
    (hf : IntegrableOn f D (volume : Measure PullbackPlane)) :
    IntegrableOn (fun x : PullbackPlane => f (S x))
      ((fun x : PullbackPlane => S x) ⁻¹' D) (volume : Measure PullbackPlane) := by
  have hf' : Integrable f ((volume : Measure PullbackPlane).restrict D) := hf
  have hfmap : Integrable f
      (Measure.map (fun x : PullbackPlane => S x)
        ((volume : Measure PullbackPlane).restrict
          ((fun x : PullbackPlane => S x) ⁻¹' D))) := by
    rw [planar_map_volume_restrict_preimage S D hD]
    exact hf'.smul_measure ENNReal.ofReal_ne_top
  exact hfmap.comp_measurable S.continuous.measurable

/-- Bochner change of variables on a measurable planar domain. The
    integrand is required to be integrable only on D, not globally. -/
theorem planar_setIntegral_comp_linearEquiv
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (D : Set PullbackPlane) (hD : MeasurableSet D)
    (f : PullbackPlane → ℝ)
    (hf : IntegrableOn f D (volume : Measure PullbackPlane)) :
    (∫ x in (fun x : PullbackPlane => S x) ⁻¹' D,
        f (S x) ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹ *
        (∫ y in D, f y ∂(volume : Measure PullbackPlane)) := by
  let μ : Measure PullbackPlane := (volume : Measure PullbackPlane).restrict
    ((fun x : PullbackPlane => S x) ⁻¹' D)
  have hf' : Integrable f ((volume : Measure PullbackPlane).restrict D) := hf
  have hm : Measure.map (fun x : PullbackPlane => S x) μ =
      ENNReal.ofReal (|(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹) •
        (volume : Measure PullbackPlane).restrict D :=
    planar_map_volume_restrict_preimage S D hD
  have hfmap : Integrable f (Measure.map (fun x : PullbackPlane => S x) μ) := by
    rw [hm]
    exact hf'.smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f (S x) ∂μ) =
    |(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹ *
      (∫ y, f y ∂((volume : Measure PullbackPlane).restrict D))
  calc
    (∫ x, f (S x) ∂μ) =
        ∫ y, f y ∂Measure.map (fun x : PullbackPlane => S x) μ :=
      (integral_map S.continuous.measurable.aemeasurable
        hfmap.aestronglyMeasurable).symm
    _ = _ := by
      rw [hm, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), smul_eq_mul]

end Abrikosov

#print axioms Abrikosov.pullbackColumnMatrix
#print axioms Abrikosov.planar_column_det_eq_linearMap_det
#print axioms Abrikosov.planar_jacobian_det_ne_zero
#print axioms Abrikosov.planar_map_volume_linearEquiv
#print axioms Abrikosov.planar_integrable_comp_linearEquiv
#print axioms Abrikosov.planar_integral_comp_linearEquiv
#print axioms Abrikosov.planar_map_volume_restrict_preimage
#print axioms Abrikosov.planar_integrableOn_comp_linearEquiv
#print axioms Abrikosov.planar_setIntegral_comp_linearEquiv
