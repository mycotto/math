import AbrikosovPlanarCurlPullback

/-!
# Inverse linear pullback of a classical planar curl

Abrikosov v2, Section 12, Theorem 12.1: inverse classical pullback only.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The imported plane is `EuclideanSpace ℝ (Fin 2)`. The matrix convention
is output coordinate first, input coordinate second. We reuse the actual
coefficient-field pullback, its pairing identity, and the curl defined
from `fderiv`. Here S is a continuous linear equivalence, and the inverse
is its actual inverse equivalence `S.symm`, not a new independent map.

The coefficient-field cancellation is unconditional; the curl formulas
retain the indicated pointwise differentiability hypotheses. No weak
derivative, Sobolev pullback, integral change of variables, or variational
comparison is asserted.

Validation: upstream source signatures and the pinned Mathlib interfaces
were checked. This file has not been kernel-compiled in the delivery
environment; the commands below request the actual axiom audit.
-/

noncomputable section

namespace Abrikosov

/-- A genuine continuous linear equivalence of the real Euclidean plane. -/
abbrev PullbackCLE := PullbackPlane ≃L[ℝ] PullbackPlane

/-- Pulling back first by S and then by its inverse restores the entire
coefficient field, even without any differentiability assumption. -/
theorem linear_pullback_symm_cancel
    (S : PullbackCLE) (A : PullbackPlane → PullbackPlane) :
    linearPullback S.symm.toContinuousLinearMap
      (linearPullback S.toContinuousLinearMap A) = A := by
  funext x
  apply ext_inner_right ℝ
  intro v
  calc
    inner ℝ (linearPullback S.symm.toContinuousLinearMap
        (linearPullback S.toContinuousLinearMap A) x) v =
        inner ℝ (linearPullback S.toContinuousLinearMap A (S.symm x))
          (S.symm v) :=
      linearPullback_pairing S.symm.toContinuousLinearMap
        (linearPullback S.toContinuousLinearMap A) x v
    _ = inner ℝ (A (S (S.symm x))) (S (S.symm v)) :=
      linearPullback_pairing S.toContinuousLinearMap A (S.symm x) (S.symm v)
    _ = inner ℝ (A x) v := by
      simp only [S.apply_symm_apply]

/-- The opposite order of pullbacks also restores the field. -/
theorem linear_pullback_cancel_symm
    (S : PullbackCLE) (A : PullbackPlane → PullbackPlane) :
    linearPullback S.toContinuousLinearMap
      (linearPullback S.symm.toContinuousLinearMap A) = A := by
  simpa only [ContinuousLinearEquiv.symm_symm] using
    linear_pullback_symm_cancel S.symm A

/-- The standard column matrix of the actual identity map is the identity matrix. -/
theorem pullbackColumnMatrix_id :
    pullbackColumnMatrix (ContinuousLinearMap.id ℝ PullbackPlane) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change LinearMap.toMatrix b b (LinearMap.id : PullbackPlane →ₗ[ℝ] PullbackPlane) = 1
  exact LinearMap.toMatrix_id b

/-- The determinant product is one because S composed with its actual
inverse is the identity. This proof does not assume nonsingularity. -/
theorem pullbackColumnMatrix_det_mul_symm (S : PullbackCLE) :
    (pullbackColumnMatrix S.toContinuousLinearMap).det *
      (pullbackColumnMatrix S.symm.toContinuousLinearMap).det = 1 := by
  have hc : S.toContinuousLinearMap.comp S.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ PullbackPlane := by
    apply ContinuousLinearMap.ext
    intro x
    change S (S.symm x) = x
    exact S.apply_symm_apply x
  calc
    (pullbackColumnMatrix S.toContinuousLinearMap).det *
        (pullbackColumnMatrix S.symm.toContinuousLinearMap).det =
        (pullbackColumnMatrix
          (S.toContinuousLinearMap.comp S.symm.toContinuousLinearMap)).det := by
      rw [pullbackColumnMatrix_comp, Matrix.det_mul]
    _ = 1 := by
      rw [hc, pullbackColumnMatrix_id, Matrix.det_one]

/-- A continuous linear equivalence has nonzero coordinate determinant. -/
theorem pullbackColumnMatrix_det_ne_zero (S : PullbackCLE) :
    (pullbackColumnMatrix S.toContinuousLinearMap).det ≠ 0 := by
  intro hz
  have h := pullbackColumnMatrix_det_mul_symm S
  rw [hz, zero_mul] at h
  exact zero_ne_one h

/-- The determinant of the actual inverse is the reciprocal determinant. -/
theorem pullbackColumnMatrix_symm_det (S : PullbackCLE) :
    (pullbackColumnMatrix S.symm.toContinuousLinearMap).det =
      ((pullbackColumnMatrix S.toContinuousLinearMap).det)⁻¹ := by
  have hprod := pullbackColumnMatrix_det_mul_symm S
  have hne := pullbackColumnMatrix_det_ne_zero S
  field_simp [hne] <;> nlinarith only [hprod]

/-- Inverse curl pullback at a point where A has an actual Fréchet derivative. -/
theorem planar_curl_inverse_linear_pullback_of_hasFDerivAt
    (S : PullbackCLE) (A : PullbackPlane → PullbackPlane)
    (DA : PullbackCLM) (x : PullbackPlane)
    (hA : HasFDerivAt A DA (S.symm x)) :
    planarCurl (linearPullback S.symm.toContinuousLinearMap A) x =
      ((pullbackColumnMatrix S.toContinuousLinearMap).det)⁻¹ *
        planarCurl A (S.symm x) := by
  calc
    planarCurl (linearPullback S.symm.toContinuousLinearMap A) x =
        (pullbackColumnMatrix S.symm.toContinuousLinearMap).det *
          planarCurl A (S.symm x) :=
      planar_curl_linear_pullback_of_hasFDerivAt
        S.symm.toContinuousLinearMap A DA x hA
    _ = ((pullbackColumnMatrix S.toContinuousLinearMap).det)⁻¹ *
        planarCurl A (S.symm x) := by
      rw [pullbackColumnMatrix_symm_det S]

/-- Inverse curl formula using only differentiability at S⁻¹ x; the curl
remains the imported actual `fderiv`-based definition. -/
theorem planar_curl_inverse_linear_pullback
    (S : PullbackCLE) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (hA : DifferentiableAt ℝ A (S.symm x)) :
    planarCurl (linearPullback S.symm.toContinuousLinearMap A) x =
      ((pullbackColumnMatrix S.toContinuousLinearMap).det)⁻¹ *
        planarCurl A (S.symm x) :=
  planar_curl_inverse_linear_pullback_of_hasFDerivAt S A
    (fderiv ℝ A (S.symm x)) x hA.hasFDerivAt

/-- Recover the original curl at a differentiability point x from the curl
of the forward pullback at S⁻¹ x. Differentiability of the forward pullback
is derived from the imported chain rule rather than assumed. -/
theorem planar_curl_recover_from_linear_pullback
    (S : PullbackCLE) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (hA : DifferentiableAt ℝ A x) :
    planarCurl A x =
      ((pullbackColumnMatrix S.toContinuousLinearMap).det)⁻¹ *
        planarCurl (linearPullback S.toContinuousLinearMap A) (S.symm x) := by
  have hpoint : HasFDerivAt A (fderiv ℝ A x)
      (S.toContinuousLinearMap (S.symm x)) := by
    change HasFDerivAt A (fderiv ℝ A x) (S (S.symm x))
    rw [S.apply_symm_apply]
    exact hA.hasFDerivAt
  have hpull : DifferentiableAt ℝ (linearPullback S.toContinuousLinearMap A)
      (S.symm x) :=
    (linear_pullback_hasFDerivAt S.toContinuousLinearMap A
      (fderiv ℝ A x) (S.symm x) hpoint).differentiableAt
  have h := planar_curl_inverse_linear_pullback S
    (linearPullback S.toContinuousLinearMap A) x hpull
  rw [linear_pullback_symm_cancel S A] at h
  exact h

end Abrikosov

#print axioms Abrikosov.linearPullback_pairing
#print axioms Abrikosov.pullbackColumnMatrix_comp
#print axioms Abrikosov.planar_curl_linear_pullback_of_hasFDerivAt
#print axioms Abrikosov.linear_pullback_symm_cancel
#print axioms Abrikosov.linear_pullback_cancel_symm
#print axioms Abrikosov.pullbackColumnMatrix_id
#print axioms Abrikosov.pullbackColumnMatrix_det_mul_symm
#print axioms Abrikosov.pullbackColumnMatrix_det_ne_zero
#print axioms Abrikosov.pullbackColumnMatrix_symm_det
#print axioms Abrikosov.planar_curl_inverse_linear_pullback_of_hasFDerivAt
#print axioms Abrikosov.planar_curl_inverse_linear_pullback
#print axioms Abrikosov.planar_curl_recover_from_linear_pullback
