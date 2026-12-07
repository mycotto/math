import AbrikosovClassicalGaugeCovariance
import AbrikosovPlanarCurlPullback

/-!
# Classical gauge invariance of planar curl

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

This module reuses the existing `planarRealGradient`, `planarGaugePotential`,
`planarCurl`, and `pullbackColumnMatrix` on the actual real Euclidean plane.
The Jacobian entry (i,j) is the derivative of output coordinate i in
input direction j. The gradient is the vector of the actual first real
Frechet derivative evaluated on the standard orthonormal basis.

A local C^2 hypothesis (`ContDiffAt ℝ 2 χ x`) implies differentiability of
that derivative and, by Mathlib's Schwarz theorem, symmetry of its actual
second Frechet derivative. Neither gradient differentiability nor Hessian
symmetry is a separate hypothesis. No weak derivatives or Sobolev statements
are asserted.

The source is intended for kernel checking with the pinned toolchain and
unchanged imported modules. The delivery environment has no Lake executable.
-/

noncomputable section

namespace Abrikosov

/-- The linear coordinate identification from real covectors to Euclidean
vectors: the j-th coordinate is evaluation on the j-th orthonormal basis
vector. This is a genuine continuous linear map, not a formal gradient. -/
def planarGradientCoordinateMap :
    (PullbackPlane →L[ℝ] ℝ) →L[ℝ] PullbackPlane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Fin 2 =>
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j)))

@[simp]
theorem planarGradientCoordinateMap_apply (L : PullbackPlane →L[ℝ] ℝ)
    (j : Fin 2) :
    planarGradientCoordinateMap L j = L (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  rfl

/-- Identify the imported gradient with the coordinate map applied to the
actual derivative. This is valid as an equality of functions, so the chain
rule applies to the imported gradient itself. -/
theorem planarRealGradient_eq_coordinateMap (χ : PullbackPlane → ℝ) :
    planarRealGradient χ =
      (fun y => planarGradientCoordinateMap (fderiv ℝ χ y)) := by
  funext y
  rfl

/-- A C^2 real scalar field has a differentiable gradient at the point.
The derivative is obtained by the actual chain rule for the fixed coordinate
map and the actual first derivative of χ. -/
theorem classical_real_gradient_hasFDerivAt
    (χ : PullbackPlane → ℝ) (x : PullbackPlane)
    (hχ : ContDiffAt ℝ 2 χ x) :
    HasFDerivAt (planarRealGradient χ)
      (planarGradientCoordinateMap.comp (fderiv ℝ (fderiv ℝ χ) x)) x := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ χ) x :=
    hχ.fderiv_right (by norm_num)
  have hDf : HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) x) x :=
    hD.differentiableAt (by norm_num) |>.hasFDerivAt
  rw [planarRealGradient_eq_coordinateMap χ]
  exact planarGradientCoordinateMap.hasFDerivAt.comp x hDf

/-- The exact Jacobian entry of the existing gradient, with output i and
input j. This is the iterated actual Frechet derivative evaluated first
on e_j and then on e_i. -/
theorem classical_real_gradient_fderiv_matrix_apply
    (χ : PullbackPlane → ℝ) (x : PullbackPlane) (i j : Fin 2)
    (hχ : ContDiffAt ℝ 2 χ x) :
    pullbackColumnMatrix (fderiv ℝ (planarRealGradient χ) x) i j =
      fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.basisFun (Fin 2) ℝ j)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [(classical_real_gradient_hasFDerivAt χ x hχ).fderiv,
    pullbackColumnMatrix_apply, ContinuousLinearMap.comp_apply,
    planarGradientCoordinateMap_apply]

/-- Schwarz symmetry for the actual second derivative, derived solely from
C^2 regularity using the pinned Mathlib theorem. -/
theorem classical_real_hessian_symmetric
    (χ : PullbackPlane → ℝ) (x : PullbackPlane) (u v : PullbackPlane)
    (hχ : ContDiffAt ℝ 2 χ x) :
    fderiv ℝ (fderiv ℝ χ) x u v = fderiv ℝ (fderiv ℝ χ) x v u := by
  have hs : IsSymmSndFDerivAt ℝ χ x :=
    hχ.isSymmSndFDerivAt (by simp)
  exact hs.eq u v

/-- Symmetry of the actual Jacobian of the imported real gradient. -/
theorem classical_real_gradient_fderiv_matrix_symmetric
    (χ : PullbackPlane → ℝ) (x : PullbackPlane) (i j : Fin 2)
    (hχ : ContDiffAt ℝ 2 χ x) :
    pullbackColumnMatrix (fderiv ℝ (planarRealGradient χ) x) i j =
      pullbackColumnMatrix (fderiv ℝ (planarRealGradient χ) x) j i := by
  rw [classical_real_gradient_fderiv_matrix_apply χ x i j hχ,
    classical_real_gradient_fderiv_matrix_apply χ x j i hχ]
  exact classical_real_hessian_symmetric χ x
    (EuclideanSpace.basisFun (Fin 2) ℝ j)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) hχ

/-- Curl grad χ = 0 at a classical C^2 point, with the imported curl
computed from the genuine fderiv matrix, not a symbolic Hessian. -/
theorem classical_planar_curl_gradient_zero
    (χ : PullbackPlane → ℝ) (x : PullbackPlane)
    (hχ : ContDiffAt ℝ 2 χ x) :
    planarCurl (planarRealGradient χ) x = 0 := by
  unfold planarCurl
  exact sub_eq_zero.mpr
    (classical_real_gradient_fderiv_matrix_symmetric χ x 1 0 hχ)

/-- Additivity of the actual curl at a common differentiability point. -/
theorem classical_planar_curl_add
    (A B : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    planarCurl (fun y => A y + B y) x = planarCurl A x + planarCurl B x := by
  unfold planarCurl
  rw [fderiv_fun_add hA hB]
  simp only [pullbackColumnMatrix_apply, ContinuousLinearMap.add_apply, PiLp.add_apply]
  ring

/-- Classical gauge invariance of the curl, with exactly the potential
transformation from the preceding gauge covariance module. -/
theorem classical_gauge_curl_invariance
    (χ : PullbackPlane → ℝ) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (hχ : ContDiffAt ℝ 2 χ x)
    (hA : DifferentiableAt ℝ A x) :
    planarCurl (planarGaugePotential χ A) x = planarCurl A x := by
  have hg : DifferentiableAt ℝ (planarRealGradient χ) x :=
    (classical_real_gradient_hasFDerivAt χ x hχ).differentiableAt
  change planarCurl (fun y => A y + planarRealGradient χ y) x = planarCurl A x
  rw [classical_planar_curl_add A (planarRealGradient χ) x hA hg,
    classical_planar_curl_gradient_zero χ x hχ, add_zero]

/-- The same conclusion written directly with addition of coefficient fields. -/
theorem classical_planar_curl_add_gradient
    (χ : PullbackPlane → ℝ) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (hχ : ContDiffAt ℝ 2 χ x)
    (hA : DifferentiableAt ℝ A x) :
    planarCurl (fun y => A y + planarRealGradient χ y) x = planarCurl A x :=
  classical_gauge_curl_invariance χ A x hχ hA

end Abrikosov

#print axioms Abrikosov.planarRealGradient
#print axioms Abrikosov.planarCurl
#print axioms Abrikosov.planarGradientCoordinateMap
#print axioms Abrikosov.planarGradientCoordinateMap_apply
#print axioms Abrikosov.planarRealGradient_eq_coordinateMap
#print axioms Abrikosov.classical_real_gradient_hasFDerivAt
#print axioms Abrikosov.classical_real_gradient_fderiv_matrix_apply
#print axioms Abrikosov.classical_real_hessian_symmetric
#print axioms Abrikosov.classical_real_gradient_fderiv_matrix_symmetric
#print axioms Abrikosov.classical_planar_curl_gradient_zero
#print axioms Abrikosov.classical_planar_curl_add
#print axioms Abrikosov.classical_gauge_curl_invariance
#print axioms Abrikosov.classical_planar_curl_add_gradient
