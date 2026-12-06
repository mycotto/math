import AbrikosovLinearPullbackDerivative
import AbrikosovAnisotropicCurlAlgebra

/-!
# Planar curl under linear pullback

Abrikosov v2, Section 12, Theorem 12.1 (classical pointwise curl identity).
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The imported plane is `EuclideanSpace ℝ (Fin 2)`. A one-form is represented
by its real coefficient column vector. With the output index first, the
Jacobian entry (i,j) is the derivative of component i in direction j.
Thus curl is entry (1,0) minus entry (0,1), with zero-based indices.
The imported `linearPullback S A` is x ↦ S.adjoint (A (S x)), where the
adjoint is represented by the transpose in the standard orthonormal basis.

The theorem uses the actual Fréchet derivative and the actual determinant
of the matrix of S. It does not require S to be invertible. Only a classical
pointwise derivative is considered, not Sobolev derivatives, integral
change of variables, or a variational comparison.

Validation: checked against the two available upstream sources and pinned
Mathlib API; not kernel-compiled in the delivery environment (Lake absent).
-/

noncomputable section

namespace Abrikosov

/-- The classical planar curl of a coefficient field, defined from its
actual Mathlib Fréchet derivative in the standard column convention.
The pullback theorem below is asserted only at a differentiability point. -/
def planarCurl (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) : ℝ :=
  pullbackColumnMatrix (fderiv ℝ A x) 1 0 -
    pullbackColumnMatrix (fderiv ℝ A x) 0 1

/-- Curl transformation with an explicitly supplied genuine derivative.
The congruence formula and determinant scaling are both imported theorems. -/
theorem planar_curl_linear_pullback_of_hasFDerivAt
    (S : PullbackCLM) (A : PullbackPlane → PullbackPlane)
    (DA : PullbackCLM) (x : PullbackPlane)
    (hA : HasFDerivAt A DA (S x)) :
    planarCurl (linearPullback S A) x =
      (pullbackColumnMatrix S).det * planarCurl A (S x) := by
  unfold planarCurl
  rw [linear_pullback_fderiv_matrix S A DA x hA, hA.fderiv]
  exact anisotropic_curl_algebra (pullbackColumnMatrix S) (pullbackColumnMatrix DA)

/-- Curl of the pullback of a differentiable planar one-form:
    curl(Sᵀ A ∘ S)(x) = det(S) curl(A)(S x).
Here the only analytic hypothesis is differentiability of A at S x. -/
theorem planar_curl_linear_pullback
    (S : PullbackCLM) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (hA : DifferentiableAt ℝ A (S x)) :
    planarCurl (linearPullback S A) x =
      (pullbackColumnMatrix S).det * planarCurl A (S x) :=
  planar_curl_linear_pullback_of_hasFDerivAt S A (fderiv ℝ A (S x)) x
    hA.hasFDerivAt

end Abrikosov

#print axioms Abrikosov.linear_pullback_fderiv_matrix
#print axioms Abrikosov.anisotropic_curl_algebra
#print axioms Abrikosov.planarCurl
#print axioms Abrikosov.planar_curl_linear_pullback_of_hasFDerivAt
#print axioms Abrikosov.planar_curl_linear_pullback
