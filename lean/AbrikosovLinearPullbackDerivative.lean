import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Linear pullback of a planar one-form: pointwise derivative

Target Lean: 4.33.1
Target Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474
Reference: Abrikosov, Theorem 12.1, DOI 10.5281/zenodo.24890076.
The formula was also checked against the available revised manuscript, p. 31;
the exact DOI version was not independently retrieved in this environment.

The plane is the actual real Euclidean space with two coordinates. Vectors
are columns, and the matrix of a linear map has its output index first and
its input index second. A one-form is represented by its coefficient vector
using the Euclidean inner product; pullback uses the actual adjoint of S.

Only the classical pointwise Fréchet derivative is treated. No weak
derivative, Sobolev pullback, curl, change of variables, or variational
comparison is asserted. No invertibility or symmetry of S is required.
Audit commands for the exported declarations are included below.
-/

noncomputable section

namespace Abrikosov

/-- The real Euclidean plane with standard orthonormal coordinate vectors. -/
abbrev PullbackPlane := EuclideanSpace ℝ (Fin 2)

/-- Actual real continuous linear endomorphisms of the plane. -/
abbrev PullbackCLM := PullbackPlane →L[ℝ] PullbackPlane

/-- The column-coordinate matrix of a continuous linear map. -/
def pullbackColumnMatrix (L : PullbackCLM) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap

/-- Entry (i,j) is output coordinate i of the image of input basis vector j. -/
theorem pullbackColumnMatrix_apply (L : PullbackCLM) (i j : Fin 2) :
    pullbackColumnMatrix L i j = (L (EuclideanSpace.basisFun (Fin 2) ℝ j)) i := by
  simp only [pullbackColumnMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr]
  rfl

/-- Composition corresponds to ordinary matrix multiplication in column convention. -/
theorem pullbackColumnMatrix_comp (L M : PullbackCLM) :
    pullbackColumnMatrix (L.comp M) = pullbackColumnMatrix L * pullbackColumnMatrix M := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change LinearMap.toMatrix b b (L.toLinearMap.comp M.toLinearMap) =
    LinearMap.toMatrix b b L.toLinearMap * LinearMap.toMatrix b b M.toLinearMap
  exact LinearMap.toMatrix_comp b b b L.toLinearMap M.toLinearMap

/-- In real orthonormal coordinates the Hilbert adjoint is precisely transpose. -/
theorem pullbackColumnMatrix_adjoint (S : PullbackCLM) :
    pullbackColumnMatrix S.adjoint = (pullbackColumnMatrix S).transpose := by
  ext i j
  simp only [Matrix.transpose_apply, pullbackColumnMatrix_apply]
  calc
    (S.adjoint (EuclideanSpace.basisFun (Fin 2) ℝ j)) i =
        inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
          (S.adjoint (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
      (EuclideanSpace.basisFun_inner (Fin 2) ℝ _ i).symm
    _ = inner ℝ (S (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ j) :=
      ContinuousLinearMap.adjoint_inner_right S _ _
    _ = (S (EuclideanSpace.basisFun (Fin 2) ℝ i)) j :=
      EuclideanSpace.inner_basisFun_real (Fin 2) _ j

/-- The coefficient vector of the pulled-back one-form, Sᵀ A(S x). -/
def linearPullback (S : PullbackCLM) (A : PullbackPlane → PullbackPlane) :
    PullbackPlane → PullbackPlane :=
  fun x => S.adjoint (A (S x))

/-- This coefficient-vector definition implements the genuine covector pullback:
    evaluating the pulled-back one-form on v equals evaluating the original
    one-form at S x on the tangent vector S v. -/
theorem linearPullback_pairing (S : PullbackCLM)
    (A : PullbackPlane → PullbackPlane) (x v : PullbackPlane) :
    inner ℝ (linearPullback S A x) v = inner ℝ (A (S x)) (S v) :=
  ContinuousLinearMap.adjoint_inner_left S v (A (S x))

/-- Classical chain rule at a differentiability point: D(Sᵀ A ∘ S)(x)
    is Sᵀ ∘ DA(S x) ∘ S as a genuine continuous linear map. -/
theorem linear_pullback_hasFDerivAt (S : PullbackCLM)
    (A : PullbackPlane → PullbackPlane) (DA : PullbackCLM) (x : PullbackPlane)
    (hA : HasFDerivAt A DA (S x)) :
    HasFDerivAt (linearPullback S A) (S.adjoint.comp (DA.comp S)) x := by
  have hS : HasFDerivAt (fun y : PullbackPlane => S y) S x := S.hasFDerivAt
  have hinner : HasFDerivAt (fun y : PullbackPlane => A (S y)) (DA.comp S) x :=
    hA.comp x hS
  have hST : HasFDerivAt (fun y : PullbackPlane => S.adjoint y) S.adjoint (A (S x)) :=
    S.adjoint.hasFDerivAt
  exact hST.comp x hinner

/-- The actual Mathlib Fréchet derivative, not an assigned candidate. -/
theorem linear_pullback_fderiv (S : PullbackCLM)
    (A : PullbackPlane → PullbackPlane) (DA : PullbackCLM) (x : PullbackPlane)
    (hA : HasFDerivAt A DA (S x)) :
    fderiv ℝ (linearPullback S A) x = S.adjoint.comp (DA.comp S) :=
  (linear_pullback_hasFDerivAt S A DA x hA).fderiv

/-- Matrix form in the column convention: Sᵀ DA(S x) S, with ordinary
    real 2 × 2 matrix multiplication and the actual fderiv. -/
theorem linear_pullback_fderiv_matrix (S : PullbackCLM)
    (A : PullbackPlane → PullbackPlane) (DA : PullbackCLM) (x : PullbackPlane)
    (hA : HasFDerivAt A DA (S x)) :
    pullbackColumnMatrix (fderiv ℝ (linearPullback S A) x) =
      (pullbackColumnMatrix S).transpose * pullbackColumnMatrix DA * pullbackColumnMatrix S := by
  rw [linear_pullback_fderiv S A DA x hA]
  simp only [pullbackColumnMatrix_comp, pullbackColumnMatrix_adjoint, mul_assoc]

end Abrikosov

#print axioms Abrikosov.pullbackColumnMatrix_apply
#print axioms Abrikosov.pullbackColumnMatrix_comp
#print axioms Abrikosov.pullbackColumnMatrix_adjoint
#print axioms Abrikosov.linearPullback_pairing
#print axioms Abrikosov.linear_pullback_hasFDerivAt
#print axioms Abrikosov.linear_pullback_fderiv
#print axioms Abrikosov.linear_pullback_fderiv_matrix
