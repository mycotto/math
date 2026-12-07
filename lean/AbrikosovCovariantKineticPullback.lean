import AbrikosovAnisotropicKineticSetIntegral

/-!
# Classical covariant-gradient pullback and kinetic energy

Abrikosov v2, Theorem 12.1, affine-coordinate algebra and classical kinetic
term only. Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

The plane is `PullbackPlane = EuclideanSpace ℝ (Fin 2)`. Its vectors
are columns; M = pullbackColumnMatrix S has output index first. The
complex scalar field is differentiated over ℝ, and the j-th complex
partial derivative is the actual Fréchet derivative applied to e_j.
The real potential A is a coefficient vector for a one-form. Its
pullback is the existing `linearPullback S A = S.adjoint ∘ A ∘ S`.
The covariant derivative is ∂_j ψ − I * A_j * ψ.

The separate ordinary complex-gradient module was not available in the
local attachments or the inspected repository tree. The small coordinate
chain-rule bridge is therefore proved here from Mathlib's actual
HasFDerivAt.comp, rather than assumed. The real one-form pullback and the
anisotropic kinetic set-integral theorem are reused from the supplied
source modules. Only differentiability of ψ at the image point is needed;
A itself is not differentiated in this kinetic calculation.

For integration, S is an actual continuous linear equivalence, Ω is
measurable, ψ is differentiable at each point of Ω, and the original
anisotropic density is integrable on Ω. The transformed isotropic density
is integrable on S⁻¹ Ω and its integral is |det M|⁻¹ times the original
integral. Both determinant signs are allowed. No weak derivative,
Sobolev pullback, or variational comparison is asserted.

Source reviewed against the pinned API; kernel compilation and the
transitive axiom audit were not executable in the delivery environment.
-/

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section

namespace Abrikosov

/-- The actual coordinate partial derivatives of a complex scalar field,
    with differentiation over the real plane. -/
def planarComplexGradient (ψ : PullbackPlane → ℂ) :
    PullbackPlane → Fin 2 → ℂ :=
  fun x j => fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 2) ℝ j)

/-- The classical complex covariant gradient, in the sign convention
    D_A = ∇ − i A. No independent derivative data are assigned. -/
def planarCovariantGradient (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) : PullbackPlane → Fin 2 → ℂ :=
  fun x j => planarComplexGradient ψ x j - Complex.I * (A x j : ℂ) * ψ x

/-- Expansion in the actual standard orthonormal basis. -/
theorem covariant_basis_expansion (u : PullbackPlane) :
    u = ∑ j : Fin 2, u j • EuclideanSpace.basisFun (Fin 2) ℝ j := by
  simpa only [EuclideanSpace.basisFun_repr] using
    ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr u).symm

/-- Evaluating a real-linear complex-valued derivative on an arbitrary
    real tangent vector in standard coordinates. -/
theorem covariant_complex_clm_apply
    (L : PullbackPlane →L[ℝ] ℂ) (u : PullbackPlane) :
    L u = ∑ j : Fin 2, (u j : ℂ) * L (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  calc
    L u = L (∑ j : Fin 2, u j • EuclideanSpace.basisFun (Fin 2) ℝ j) :=
      congrArg (fun w : PullbackPlane => L w) (covariant_basis_expansion u)
    _ = _ := by
      simp only [Fin.sum_univ_two, map_add, map_smul, Complex.real_smul]

/-- The ordinary gradient chain rule in the exact complex column-vector
    representation used by the kinetic integral module. The chain rule
    is a theorem of genuine real Fréchet differentiation. -/
theorem planar_complex_gradient_linear_pullback
    (S : PullbackCLM) (ψ : PullbackPlane → ℂ) (x : PullbackPlane)
    (hψ : DifferentiableAt ℝ ψ (S x)) :
    planarComplexGradient (fun y : PullbackPlane => ψ (S y)) x =
      Matrix.mulVec (kineticComplexMatrix (pullbackColumnMatrix S).transpose)
        (planarComplexGradient ψ (S x)) := by
  have hS : HasFDerivAt (fun y : PullbackPlane => S y) S x := S.hasFDerivAt
  have hchain : HasFDerivAt (fun y : PullbackPlane => ψ (S y))
      ((fderiv ℝ ψ (S x)).comp S) x := hψ.hasFDerivAt.comp x hS
  funext i
  calc
    planarComplexGradient (fun y : PullbackPlane => ψ (S y)) x i =
        (fderiv ℝ ψ (S x)) (S (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
      simp only [planarComplexGradient, hchain.fderiv, ContinuousLinearMap.comp_apply]
    _ = ∑ j : Fin 2,
        ((S (EuclideanSpace.basisFun (Fin 2) ℝ i)) j : ℂ) *
          (fderiv ℝ ψ (S x)) (EuclideanSpace.basisFun (Fin 2) ℝ j) :=
      covariant_complex_clm_apply _ _
    _ = _ := by
      simp only [Matrix.mulVec_apply_eq_sum, kineticComplexMatrix_apply,
        Matrix.transpose_apply, pullbackColumnMatrix_apply, planarComplexGradient]

/-- Coordinate description of the existing genuine real one-form pullback.
    The transpose comes from the adjoint pairing, not an assumption. -/
theorem covariant_linearPullback_coeff_sum
    (S : PullbackCLM) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (i : Fin 2) :
    linearPullback S A x i = ∑ j : Fin 2,
      pullbackColumnMatrix S j i * A (S x) j := by
  calc
    linearPullback S A x i =
        inner ℝ (linearPullback S A x) (EuclideanSpace.basisFun (Fin 2) ℝ i) :=
      (EuclideanSpace.inner_basisFun_real _ _ i).symm
    _ = inner ℝ (A (S x)) (S (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      linearPullback_pairing S A x _
    _ = inner ℝ (A (S x)) (∑ j : Fin 2,
        (S (EuclideanSpace.basisFun (Fin 2) ℝ i)) j •
          EuclideanSpace.basisFun (Fin 2) ℝ j) :=
      congrArg (fun w : PullbackPlane => inner ℝ (A (S x)) w)
        (covariant_basis_expansion (S (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    _ = _ := by
      simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_basisFun_real, pullbackColumnMatrix_apply]

/-- The requested covariant-gradient identity, without assuming it.
    S need not be invertible for this pointwise statement. -/
theorem covariant_gradient_linear_pullback
    (S : PullbackCLM) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hψ : DifferentiableAt ℝ ψ (S x)) :
    planarCovariantGradient (fun y : PullbackPlane => ψ (S y))
        (linearPullback S A) x =
      Matrix.mulVec (kineticComplexMatrix (pullbackColumnMatrix S).transpose)
        (planarCovariantGradient ψ A (S x)) := by
  funext i
  simp only [planarCovariantGradient]
  rw [planar_complex_gradient_linear_pullback S ψ x hψ,
    covariant_linearPullback_coeff_sum S A x i]
  simp only [Matrix.mulVec_apply_eq_sum, kineticComplexMatrix_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul,
    planarCovariantGradient]
  ring

/-- The exact field equality in the notation of the existing kinetic
    pullback module. -/
theorem covariant_gradient_equiv_pullback
    (S : PullbackPlane ≃L[ℝ] PullbackPlane) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hψ : DifferentiableAt ℝ ψ (S x)) :
    planarCovariantGradient (fun y : PullbackPlane => ψ (S y))
        (linearPullback S.toContinuousLinearMap A) x =
      planarKineticPullback S (planarCovariantGradient ψ A) x :=
  covariant_gradient_linear_pullback S.toContinuousLinearMap ψ A x hψ

/-- Local differentiability suffices: the two actual isotropic kinetic
    densities agree almost everywhere for the restricted volume. -/
theorem covariant_kinetic_density_ae_restrict
    (S : PullbackPlane ≃L[ℝ] PullbackPlane) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hψ : ∀ y ∈ Ω, DifferentiableAt ℝ ψ y) :
    planarIsotropicKineticDensity
      (planarCovariantGradient (fun y : PullbackPlane => ψ (S y))
        (linearPullback S.toContinuousLinearMap A))
      =ᵐ[(volume : Measure PullbackPlane).restrict
        ((fun x : PullbackPlane => S x) ⁻¹' Ω)]
    planarIsotropicKineticDensity (planarKineticPullback S (planarCovariantGradient ψ A)) := by
  have hpre : MeasurableSet ((fun x : PullbackPlane => S x) ⁻¹' Ω) :=
    S.continuous.measurable hΩ
  apply ae_restrict_of_forall_mem hpre
  intro x hx
  have hx' : S x ∈ Ω := hx
  unfold planarIsotropicKineticDensity
  rw [covariant_gradient_equiv_pullback S ψ A x (hψ (S x) hx')]

/-- The genuine pulled-back covariant kinetic density is integrable on
    the preimage region. Only the original anisotropic density is assumed
    integrable; the transformed one is derived. -/
theorem covariant_kinetic_integrableOn
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hψ : ∀ y ∈ Ω, DifferentiableAt ℝ ψ y)
    (hInt : IntegrableOn (planarAnisotropicKineticDensity K (planarCovariantGradient ψ A))
      Ω (volume : Measure PullbackPlane)) :
    IntegrableOn (planarIsotropicKineticDensity
      (planarCovariantGradient (fun y : PullbackPlane => ψ (S y))
        (linearPullback S.toContinuousLinearMap A)))
      ((fun x : PullbackPlane => S x) ⁻¹' Ω) (volume : Measure PullbackPlane) := by
  have h := anisotropic_kinetic_integrableOn S K (planarCovariantGradient ψ A)
    hK Ω hΩ hInt
  have h' : Integrable
      (planarIsotropicKineticDensity (planarKineticPullback S (planarCovariantGradient ψ A)))
      ((volume : Measure PullbackPlane).restrict ((fun x : PullbackPlane => S x) ⁻¹' Ω)) := h
  exact h'.congr (covariant_kinetic_density_ae_restrict S ψ A Ω hΩ hψ).symm

/-- Actual Lebesgue set-integral change of variables for the classical
    covariant kinetic energy, in transformed coordinates. -/
theorem covariant_kinetic_setIntegral
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hψ : ∀ y ∈ Ω, DifferentiableAt ℝ ψ y)
    (hInt : IntegrableOn (planarAnisotropicKineticDensity K (planarCovariantGradient ψ A))
      Ω (volume : Measure PullbackPlane)) :
    (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
      planarIsotropicKineticDensity
        (planarCovariantGradient (fun y : PullbackPlane => ψ (S y))
          (linearPullback S.toContinuousLinearMap A)) x
        ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det|⁻¹ *
        (∫ y in Ω, planarAnisotropicKineticDensity K (planarCovariantGradient ψ A) y
          ∂(volume : Measure PullbackPlane)) := by
  calc
    _ = (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
        planarIsotropicKineticDensity (planarKineticPullback S (planarCovariantGradient ψ A)) x
          ∂(volume : Measure PullbackPlane)) :=
      integral_congr_ae (covariant_kinetic_density_ae_restrict S ψ A Ω hΩ hψ)
    _ = _ := anisotropic_kinetic_setIntegral S K (planarCovariantGradient ψ A) hK Ω hΩ hInt

/-- The same classical energy identity in the physical-coordinate direction. -/
theorem covariant_kinetic_setIntegral_physical
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hψ : ∀ y ∈ Ω, DifferentiableAt ℝ ψ y)
    (hInt : IntegrableOn (planarAnisotropicKineticDensity K (planarCovariantGradient ψ A))
      Ω (volume : Measure PullbackPlane)) :
    (∫ y in Ω, planarAnisotropicKineticDensity K (planarCovariantGradient ψ A) y
      ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det| *
        (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
          planarIsotropicKineticDensity
            (planarCovariantGradient (fun y : PullbackPlane => ψ (S y))
              (linearPullback S.toContinuousLinearMap A)) x
            ∂(volume : Measure PullbackPlane)) := by
  have hd : |(pullbackColumnMatrix S.toContinuousLinearMap).det| ≠ 0 :=
    ne_of_gt (abs_pos.mpr (planar_jacobian_det_ne_zero S))
  rw [covariant_kinetic_setIntegral S K ψ A hK Ω hΩ hψ hInt,
    ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

end Abrikosov

#print axioms Abrikosov.planarComplexGradient
#print axioms Abrikosov.planarCovariantGradient
#print axioms Abrikosov.covariant_basis_expansion
#print axioms Abrikosov.covariant_complex_clm_apply
#print axioms Abrikosov.planar_complex_gradient_linear_pullback
#print axioms Abrikosov.covariant_linearPullback_coeff_sum
#print axioms Abrikosov.covariant_gradient_linear_pullback
#print axioms Abrikosov.covariant_gradient_equiv_pullback
#print axioms Abrikosov.covariant_kinetic_density_ae_restrict
#print axioms Abrikosov.covariant_kinetic_integrableOn
#print axioms Abrikosov.covariant_kinetic_setIntegral
#print axioms Abrikosov.covariant_kinetic_setIntegral_physical
