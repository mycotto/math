import AbrikosovAnisotropicKineticCongruence
import AbrikosovPlanarJacobian

/-!
# Anisotropic kinetic energy on a measurable planar region

Abrikosov v2, Section 12.1 (classical kinetic-energy change of variables).
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The real plane is the existing `PullbackPlane = EuclideanSpace ℝ (Fin 2)`.
For a continuous linear equivalence S of this plane, its real column matrix
M is `pullbackColumnMatrix S.toContinuousLinearMap`: entry (i,j) is the
output coordinate i of S applied to the input coordinate vector j.

A complex vector field v has type `PullbackPlane → Fin 2 → ℂ`. For the
coordinate substitution y = S x, its transformed coefficients are
Mᵀ v(S x), with the real matrix embedded entrywise into ℂ. The original
anisotropic kinetic density is Re(v* K v), where K = M Mᵀ; the transformed
isotropic density is the sum of the two squared complex norms.

For any measurable Ω, the original density is assumed integrable on Ω.
The transformed density is proved integrable on S⁻¹ Ω. The transformed
integral is |det M|⁻¹ times the original integral, by the already developed
actual restricted Lebesgue/Bochner change of variables. No sign of the
determinant is required. The original density identity and the measure
scaling formula are proved lemmas, not hypotheses of the new theorem.

Only vector-field algebra and measurable-domain integration are treated.
In particular, no identification of the transformed vector field with a
weak covariant derivative, Sobolev pullback, or variational comparison is
asserted. The preceding module signatures were inspected in the actual
source files. This file is not kernel-compiled in the delivery environment.
-/

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

namespace Abrikosov

/-- Real-coordinate linear pullback of the coefficients of a complex
    two-component vector field: Mᵀ v(S x), with M the actual column matrix. -/
def planarKineticPullback
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (v : PullbackPlane → Fin 2 → ℂ) : PullbackPlane → Fin 2 → ℂ :=
  fun x => Matrix.mulVec
    (kineticComplexMatrix (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (v (S x))

/-- The genuine real density of the complex quadratic form v* K v. -/
def planarAnisotropicKineticDensity
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PullbackPlane → Fin 2 → ℂ) : PullbackPlane → ℝ :=
  fun y => (∑ i : Fin 2, conj (v y i) *
    (Matrix.mulVec (kineticComplexMatrix K) (v y)) i).re

/-- Sum of squared absolute values of the two complex components. -/
def planarIsotropicKineticDensity
    (w : PullbackPlane → Fin 2 → ℂ) : PullbackPlane → ℝ :=
  fun x => ∑ i : Fin 2, ‖w x i‖ ^ 2

/-- The pointwise identity uses the actual transpose action and the
    existing complex kinetic congruence theorem. -/
theorem anisotropic_kinetic_density_pullback
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PullbackPlane → Fin 2 → ℂ)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (x : PullbackPlane) :
    planarIsotropicKineticDensity (planarKineticPullback S v) x =
      planarAnisotropicKineticDensity K v (S x) := by
  exact anisotropic_kinetic_congruence
    (pullbackColumnMatrix S.toContinuousLinearMap) K (v (S x)) hK

/-- Equality of the actual real-valued density functions, suitable for
    rewriting inside both `IntegrableOn` and the Bochner set integral. -/
theorem anisotropic_kinetic_density_pullback_fun
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PullbackPlane → Fin 2 → ℂ)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose) :
    planarIsotropicKineticDensity (planarKineticPullback S v) =
      (fun x : PullbackPlane => planarAnisotropicKineticDensity K v (S x)) := by
  funext x
  exact anisotropic_kinetic_density_pullback S K v hK x

/-- Integrability of the transformed isotropic kinetic density is a
    consequence of integrability of the original anisotropic density. -/
theorem anisotropic_kinetic_integrableOn
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PullbackPlane → Fin 2 → ℂ)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hInt : IntegrableOn (planarAnisotropicKineticDensity K v)
      Ω (volume : Measure PullbackPlane)) :
    IntegrableOn (planarIsotropicKineticDensity (planarKineticPullback S v))
      ((fun x : PullbackPlane => S x) ⁻¹' Ω)
      (volume : Measure PullbackPlane) := by
  rw [anisotropic_kinetic_density_pullback_fun S K v hK]
  exact planar_integrableOn_comp_linearEquiv S Ω hΩ
    (planarAnisotropicKineticDensity K v) hInt

/-- Transformed-coordinate kinetic integral on the actual preimage Ω.
    The inverse absolute determinant comes from the restricted measure
    pushforward, not from a postulated integral identity. -/
theorem anisotropic_kinetic_setIntegral
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PullbackPlane → Fin 2 → ℂ)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hInt : IntegrableOn (planarAnisotropicKineticDensity K v)
      Ω (volume : Measure PullbackPlane)) :
    (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
      planarIsotropicKineticDensity (planarKineticPullback S v) x
      ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹ *
        (∫ y in Ω, planarAnisotropicKineticDensity K v y
          ∂(volume : Measure PullbackPlane)) := by
  rw [anisotropic_kinetic_density_pullback_fun S K v hK]
  exact planar_setIntegral_comp_linearEquiv S Ω hΩ
    (planarAnisotropicKineticDensity K v) hInt

/-- The same identity in the original-coordinate direction used in the
    energy comparison. The determinant is nonzero because S is an
    equivalence. Orientation-reversing equivalences are also allowed. -/
theorem anisotropic_kinetic_setIntegral_physical
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (v : PullbackPlane → Fin 2 → ℂ)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hInt : IntegrableOn (planarAnisotropicKineticDensity K v)
      Ω (volume : Measure PullbackPlane)) :
    (∫ y in Ω, planarAnisotropicKineticDensity K v y
      ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det| *
        (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
          planarIsotropicKineticDensity (planarKineticPullback S v) x
          ∂(volume : Measure PullbackPlane)) := by
  have hd : |(pullbackColumnMatrix S.toContinuousLinearMap).det| ≠ 0 :=
    ne_of_gt (abs_pos.mpr (planar_jacobian_det_ne_zero S))
  rw [anisotropic_kinetic_setIntegral S K v hK Ω hΩ hInt,
    ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

end Abrikosov

#print axioms Abrikosov.anisotropic_kinetic_congruence
#print axioms Abrikosov.planar_jacobian_det_ne_zero
#print axioms Abrikosov.planar_integrableOn_comp_linearEquiv
#print axioms Abrikosov.planar_setIntegral_comp_linearEquiv
#print axioms Abrikosov.anisotropic_kinetic_density_pullback
#print axioms Abrikosov.anisotropic_kinetic_density_pullback_fun
#print axioms Abrikosov.anisotropic_kinetic_integrableOn
#print axioms Abrikosov.anisotropic_kinetic_setIntegral
#print axioms Abrikosov.anisotropic_kinetic_setIntegral_physical
