import AbrikosovCovariantKineticPullback
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Classical planar gauge covariance

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Use the existing actual plane `PullbackPlane = EuclideanSpace ℝ (Fin 2)`,
`planarComplexGradient`, `planarCovariantGradient` (D_A = ∇ − iA), and
`planarAnisotropicKineticDensity`. All derivatives are real Fréchet
derivatives. A real scalar gauge χ has gradient coefficients obtained by
applying its actual derivative to the standard orthonormal basis vectors.
The transformation is ψ ↦ exp(iχ) ψ, A ↦ A + ∇χ.

Only χ and ψ need to be differentiable at the point under consideration.
The potential A is not differentiated, and no assumption on K (not even
symmetry or positive definiteness) is needed for the quadratic-form identity.
The phase derivative and product derivative are established using Mathlib's
actual chain and product rules, not supplied as premises.

No assertion concerning curl, weak derivatives, Sobolev classes, integrals,
or variational minimizers is made. This source has not been kernel-compiled
in the delivery environment; the printed axiom commands are for subsequent
kernel verification with the pinned toolchain and the imported modules.
-/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace Abrikosov

/-- The real gradient, as a genuine vector in the Euclidean plane. -/
def planarRealGradient (χ : PullbackPlane → ℝ) (x : PullbackPlane) :
    PullbackPlane :=
  WithLp.toLp 2 (fun j : Fin 2 =>
    fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 2) ℝ j))

@[simp]
theorem planarRealGradient_apply (χ : PullbackPlane → ℝ)
    (x : PullbackPlane) (j : Fin 2) :
    planarRealGradient χ x j =
      fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 2) ℝ j) := rfl

/-- The unit complex phase of a real scalar gauge. -/
def planarGaugePhase (χ : PullbackPlane → ℝ) (x : PullbackPlane) : ℂ :=
  Complex.exp (Complex.I * (χ x : ℂ))

/-- Gauge transformation of the complex scalar field. -/
def planarGaugeField (χ : PullbackPlane → ℝ)
    (ψ : PullbackPlane → ℂ) : PullbackPlane → ℂ :=
  fun x => planarGaugePhase χ x * ψ x

/-- Gauge transformation of the real one-form coefficients. -/
def planarGaugePotential (χ : PullbackPlane → ℝ)
    (A : PullbackPlane → PullbackPlane) : PullbackPlane → PullbackPlane :=
  fun x => A x + planarRealGradient χ x

/-- First prove the actual real Fréchet derivative of exp(iχ).
    The inner map is obtained by composing χ with the canonical real-to-complex
    continuous linear map, then multiplying by i. The outer map is the
    complex exponential differentiated over ℝ. -/
theorem classical_gauge_phase_hasFDerivAt
    (χ : PullbackPlane → ℝ) (x : PullbackPlane)
    (hχ : DifferentiableAt ℝ χ x) :
    HasFDerivAt (planarGaugePhase χ)
      ((planarGaugePhase χ x • (1 : ℂ →L[ℝ] ℂ)).comp
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ χ x)))) x := by
  have hcast : HasFDerivAt (fun y : PullbackPlane => (χ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt
  have harg : HasFDerivAt (fun y : PullbackPlane => Complex.I * (χ y : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ χ x))) x :=
    hcast.const_mul Complex.I
  exact (Complex.hasStrictFDerivAt_exp_real
    (Complex.I * (χ x : ℂ))).hasFDerivAt.comp x harg

/-- Evaluate the actual derivative of the phase on an arbitrary real
    tangent vector, not merely on coordinate directions. -/
theorem classical_gauge_phase_fderiv_apply
    (χ : PullbackPlane → ℝ) (x u : PullbackPlane)
    (hχ : DifferentiableAt ℝ χ x) :
    fderiv ℝ (planarGaugePhase χ) x u =
      planarGaugePhase χ x * Complex.I * (fderiv ℝ χ x u : ℂ) := by
  rw [(classical_gauge_phase_hasFDerivAt χ x hχ).fderiv]
  change planarGaugePhase χ x * (Complex.I * (fderiv ℝ χ x u : ℂ)) = _
  exact (mul_assoc _ _ _).symm

/-- The ordinary coordinate gradient of exp(iχ), obtained from the
    previous genuine Fréchet derivative. -/
theorem classical_gauge_phase_gradient
    (χ : PullbackPlane → ℝ) (x : PullbackPlane) (j : Fin 2)
    (hχ : DifferentiableAt ℝ χ x) :
    planarComplexGradient (planarGaugePhase χ) x j =
      planarGaugePhase χ x * Complex.I * (planarRealGradient χ x j : ℂ) := by
  simpa only [planarComplexGradient, planarRealGradient_apply] using
    classical_gauge_phase_fderiv_apply χ x
      (EuclideanSpace.basisFun (Fin 2) ℝ j) hχ

/-- Actual product-rule derivative of exp(iχ)ψ. -/
theorem classical_gauge_field_hasFDerivAt
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ) (x : PullbackPlane)
    (hχ : DifferentiableAt ℝ χ x) (hψ : DifferentiableAt ℝ ψ x) :
    HasFDerivAt (planarGaugeField χ ψ)
      (planarGaugePhase χ x • fderiv ℝ ψ x +
        ψ x • fderiv ℝ (planarGaugePhase χ) x) x := by
  have hp : HasFDerivAt (planarGaugePhase χ)
      (fderiv ℝ (planarGaugePhase χ) x) x :=
    (classical_gauge_phase_hasFDerivAt χ x hχ).differentiableAt.hasFDerivAt
  exact hp.mul hψ.hasFDerivAt

/-- Product rule in the exact coordinates of the existing covariant
    gradient: ∂_j(e^{iχ}ψ) = e^{iχ}∂_jψ + ψ ∂_j(e^{iχ}). -/
theorem classical_gauge_product_gradient
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ) (x : PullbackPlane)
    (j : Fin 2) (hχ : DifferentiableAt ℝ χ x) (hψ : DifferentiableAt ℝ ψ x) :
    planarComplexGradient (planarGaugeField χ ψ) x j =
      planarGaugePhase χ x * planarComplexGradient ψ x j +
        ψ x * planarComplexGradient (planarGaugePhase χ) x j := by
  unfold planarComplexGradient
  rw [(classical_gauge_field_hasFDerivAt χ ψ x hχ hψ).fderiv] <;> rfl

/-- Classical pointwise gauge covariance in actual real Fréchet coordinates.
    The real potential itself need not be differentiable. -/
theorem classical_gauge_covariance
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hχ : DifferentiableAt ℝ χ x) (hψ : DifferentiableAt ℝ ψ x) :
    planarCovariantGradient (planarGaugeField χ ψ) (planarGaugePotential χ A) x =
      (fun j : Fin 2 => planarGaugePhase χ x * planarCovariantGradient ψ A x j) := by
  funext j
  change planarComplexGradient (planarGaugeField χ ψ) x j -
      Complex.I * (planarGaugePotential χ A x j : ℂ) * planarGaugeField χ ψ x =
    planarGaugePhase χ x *
      (planarComplexGradient ψ x j - Complex.I * (A x j : ℂ) * ψ x)
  rw [classical_gauge_product_gradient χ ψ x j hχ hψ,
    classical_gauge_phase_gradient χ x j hχ]
  simp only [planarGaugePotential, planarGaugeField, PiLp.add_apply, Complex.ofReal_add]
  ring

/-- The phase has modulus one, because iχ has zero real part. -/
theorem classical_gauge_phase_norm (χ : PullbackPlane → ℝ) (x : PullbackPlane) :
    ‖planarGaugePhase χ x‖ = 1 := by
  simp [planarGaugePhase, Complex.norm_exp, Complex.mul_re]

/-- Unit phase in the exact algebraic form needed for the Hermitian quadratic
    form: conjugate(q) q = 1. -/
theorem classical_gauge_phase_conj_mul (χ : PullbackPlane → ℝ) (x : PullbackPlane) :
    conj (planarGaugePhase χ x) * planarGaugePhase χ x = 1 := by
  calc
    conj (planarGaugePhase χ x) * planarGaugePhase χ x =
        (Complex.normSq (planarGaugePhase χ x) : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    _ = 1 := by
      rw [Complex.normSq_eq_norm_sq, classical_gauge_phase_norm χ x] <;> norm_num

/-- Complex quadratic-form invariance under a scalar unit phase. The real
    matrix K is explicitly embedded in ℂ using the previous definition.
    In fact the identity holds before taking the real part. -/
theorem classical_kinetic_quadratic_unit_phase
    (K : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℂ) (q : ℂ)
    (hq : conj q * q = 1) :
    (∑ j : Fin 2, conj (q * v j) *
      (Matrix.mulVec (kineticComplexMatrix K) (fun i : Fin 2 => q * v i)) j) =
    (∑ j : Fin 2, conj (v j) * (Matrix.mulVec (kineticComplexMatrix K) v) j) := by
  have hlin : Matrix.mulVec (kineticComplexMatrix K) (fun i : Fin 2 => q * v i) =
      (fun j : Fin 2 => q * (Matrix.mulVec (kineticComplexMatrix K) v) j) := by
    funext j
    simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    ring
  rw [hlin]
  apply Finset.sum_congr rfl
  intro j _hj
  simp only [map_mul]
  calc
    conj q * conj (v j) * (q * (Matrix.mulVec (kineticComplexMatrix K) v) j) =
        (conj q * q) * (conj (v j) * (Matrix.mulVec (kineticComplexMatrix K) v) j) := by
      ring
    _ = _ := by rw [hq, one_mul]

/-- Pointwise invariance of the actual anisotropic kinetic density
    Re((D_A ψ)* K (D_A ψ)) under the classical gauge transformation. -/
theorem classical_gauge_anisotropic_kinetic_density
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hχ : DifferentiableAt ℝ χ x) (hψ : DifferentiableAt ℝ ψ x) :
    planarAnisotropicKineticDensity K
        (planarCovariantGradient (planarGaugeField χ ψ) (planarGaugePotential χ A)) x =
      planarAnisotropicKineticDensity K (planarCovariantGradient ψ A) x := by
  unfold planarAnisotropicKineticDensity
  rw [classical_gauge_covariance χ ψ A x hχ hψ]
  exact congrArg Complex.re
    (classical_kinetic_quadratic_unit_phase K (planarCovariantGradient ψ A x)
      (planarGaugePhase χ x) (classical_gauge_phase_conj_mul χ x))

end Abrikosov

#print axioms Abrikosov.planarComplexGradient
#print axioms Abrikosov.planarCovariantGradient
#print axioms Abrikosov.planarAnisotropicKineticDensity
#print axioms Abrikosov.planarRealGradient_apply
#print axioms Abrikosov.classical_gauge_phase_hasFDerivAt
#print axioms Abrikosov.classical_gauge_phase_fderiv_apply
#print axioms Abrikosov.classical_gauge_phase_gradient
#print axioms Abrikosov.classical_gauge_field_hasFDerivAt
#print axioms Abrikosov.classical_gauge_product_gradient
#print axioms Abrikosov.classical_gauge_covariance
#print axioms Abrikosov.classical_gauge_phase_norm
#print axioms Abrikosov.classical_gauge_phase_conj_mul
#print axioms Abrikosov.classical_kinetic_quadratic_unit_phase
#print axioms Abrikosov.classical_gauge_anisotropic_kinetic_density
