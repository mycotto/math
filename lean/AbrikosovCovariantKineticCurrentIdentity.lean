import AbrikosovCovariantKineticPullback
import AbrikosovPlanarCurlPullback
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Classical covariant kinetic/current identity

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

We use the imported actual Euclidean plane and real Frechet derivatives.
Indices 0,1 correspond to the physical indices 1,2. In particular,
D_j psi = partial_j psi - i A_j psi,
j_j = Im(conj(psi) D_j psi), B = partial_1 A_2 - partial_2 A_1.
The jet indices on second derivatives are (direction, component), whereas
pullbackColumnMatrix uses (output, input). The algebraic jet lemma needs
only equality of the two mixed scalar derivatives. The classical bridge
uses genuine evaluation, conjugation, multiplication and imaginary-part
continuous linear maps, the product rule, and the real Schwarz theorem.
No integration, weak differentiation, boundary or spectral claim is made.
Source reviewed against pinned APIs; not kernel-compiled locally.
-/

open scoped ComplexConjugate
noncomputable section
namespace Abrikosov

/-- Covariant derivative of one scalar jet component. -/
def currentJetCovariant (z u : ℂ) (a : ℝ) : ℂ :=
  u - Complex.I * (a : ℂ) * z

/-- The jet of partial_i j_j. Here u = partial_i psi, v = partial_j psi,
    w = partial_i partial_j psi, a = A_j, da = partial_i A_j. -/
def currentJetPartial (z u v w : ℂ) (a da : ℝ) : ℝ :=
  (conj u * currentJetCovariant z v a +
    conj z * (w - Complex.I * ((da : ℂ) * z + (a : ℂ) * u))).im

/-- Pure second-jet identity, with the only second-jet constraint being
    equality of the two mixed partials. The sign of B is a12 - a21. -/
theorem covariant_kinetic_current_jet_identity
    (z u v w12 w21 : ℂ) (a1 a2 a12 a21 : ℝ)
    (hmix : w12 = w21) :
    ‖currentJetCovariant z u a1‖ ^ 2 + ‖currentJetCovariant z v a2‖ ^ 2 =
      ‖currentJetCovariant z u a1 + Complex.I * currentJetCovariant z v a2‖ ^ 2 +
        (a12 - a21) * ‖z‖ ^ 2 +
        currentJetPartial z u v w12 a2 a12 - currentJetPartial z v u w21 a1 a21 := by
  subst w21
  simp only [currentJetCovariant, currentJetPartial, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im] <;> ring

/-- The coordinate vectors of the imported actual Euclidean plane. -/
abbrev kineticCurrentBasis (i : Fin 2) : PullbackPlane :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

/-- The physical current coefficients, defined using the imported actual
    real Frechet covariant gradient, not assigned jet data. -/
def planarKineticCurrent (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) (j : Fin 2) : ℝ :=
  (conj (ψ x) * planarCovariantGradient ψ A x j).im

/-- Actual coordinate derivative of a current coefficient. -/
def planarKineticCurrentPartial (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) (i j : Fin 2) : ℝ :=
  fderiv ℝ (fun y => planarKineticCurrent ψ A y j) x (kineticCurrentBasis i)

/-- Real Frechet Leibniz bridge for the imaginary part of a conjugated
    product. Conjugation and imaginary part are actual real CLMs. -/
theorem kinetic_current_conj_product_fderiv
    (ψ w : PullbackPlane → ℂ) (x v : PullbackPlane)
    (hψ : DifferentiableAt ℝ ψ x) (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun y => (conj (ψ y) * w y).im) x v =
      (conj (fderiv ℝ ψ x v) * w x + conj (ψ x) * fderiv ℝ w x v).im := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hc : HasFDerivAt (fun y => conj (ψ y)) (C.comp (fderiv ℝ ψ x)) x :=
    C.hasFDerivAt.comp x hψ.hasFDerivAt
  have hp : HasFDerivAt (fun y => conj (ψ y) * w y)
      (conj (ψ x) • fderiv ℝ w x + w x • (C.comp (fderiv ℝ ψ x))) x :=
    hc.mul hw.hasFDerivAt
  have him : HasFDerivAt (fun y => (conj (ψ y) * w y).im)
      (Complex.imCLM.comp (conj (ψ x) • fderiv ℝ w x +
        w x • (C.comp (fderiv ℝ ψ x)))) x :=
    Complex.imCLM.hasFDerivAt.comp x hp
  rw [him.fderiv]
  change (conj (ψ x) * fderiv ℝ w x v + w x * conj (fderiv ℝ ψ x v)).im = _
  apply congrArg Complex.im
  ring

/-- Differentiate the actual covariant component D_j psi by evaluating
    the differentiated Frechet derivative and using the product rule on
    (i A_j) psi. Both differentiability and its formula are conclusions. -/
theorem kinetic_current_covariant_component_fderiv
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (j : Fin 2)
    (hψ : DifferentiableAt ℝ ψ x)
    (hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x)
    (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => planarCovariantGradient ψ A y j) x ∧
      ∀ v : PullbackPlane,
        fderiv ℝ (fun y => planarCovariantGradient ψ A y j) x v =
          fderiv ℝ (fderiv ℝ ψ) x v (kineticCurrentBasis j) -
            Complex.I * ((((fderiv ℝ A x v) j : ℝ) : ℂ) * ψ x +
              (A x j : ℂ) * fderiv ℝ ψ x v) := by
  let ev : (PullbackPlane →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (kineticCurrentBasis j)
  let coeff : PullbackPlane →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hg : HasFDerivAt (fun y => planarComplexGradient ψ y j)
      (ev.comp (fderiv ℝ (fderiv ℝ ψ) x)) x :=
    ev.hasFDerivAt.comp x hψ₂.hasFDerivAt
  have ha : HasFDerivAt (fun y => (A y j : ℂ))
      (coeff.comp (fderiv ℝ A x)) x :=
    coeff.hasFDerivAt.comp x hA.hasFDerivAt
  have hi : HasFDerivAt (fun y => Complex.I * (A y j : ℂ))
      (Complex.I • (coeff.comp (fderiv ℝ A x))) x :=
    ha.const_mul Complex.I
  have hd : HasFDerivAt (fun y => planarCovariantGradient ψ A y j)
      (ev.comp (fderiv ℝ (fderiv ℝ ψ) x) -
        ((Complex.I * (A x j : ℂ)) • fderiv ℝ ψ x +
          ψ x • (Complex.I • (coeff.comp (fderiv ℝ A x))))) x :=
    hg.sub (hi.mul hψ.hasFDerivAt)
  refine ⟨hd.differentiableAt, ?_⟩
  intro v
  rw [hd.fderiv]
  change fderiv ℝ (fderiv ℝ ψ) x v (kineticCurrentBasis j) -
    ((Complex.I * (A x j : ℂ)) * fderiv ℝ ψ x v +
      ψ x * (Complex.I * (((fderiv ℝ A x v) j : ℝ) : ℂ))) = _
  ring

/-- The explicit jet of the actual current coefficient derivative, proved
    from the preceding Leibniz and covariant-component derivative bridges. -/
theorem kinetic_current_partial_eq_jet
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (i j : Fin 2)
    (hψ : DifferentiableAt ℝ ψ x)
    (hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x)
    (hA : DifferentiableAt ℝ A x) :
    planarKineticCurrentPartial ψ A x i j =
      currentJetPartial (ψ x) (planarComplexGradient ψ x i)
        (planarComplexGradient ψ x j)
        (fderiv ℝ (fderiv ℝ ψ) x (kineticCurrentBasis i) (kineticCurrentBasis j))
        (A x j) (pullbackColumnMatrix (fderiv ℝ A x) j i) := by
  obtain ⟨hd, hdv⟩ := kinetic_current_covariant_component_fderiv ψ A x j hψ hψ₂ hA
  unfold planarKineticCurrentPartial planarKineticCurrent
  rw [kinetic_current_conj_product_fderiv ψ
    (fun y => planarCovariantGradient ψ A y j) x (kineticCurrentBasis i) hψ hd,
    hdv (kineticCurrentBasis i)]
  simp only [currentJetPartial, currentJetCovariant, planarCovariantGradient,
    planarComplexGradient, pullbackColumnMatrix_apply, kineticCurrentBasis]

/-- Actual pointwise identity, assuming equality of the two mixed actual
    derivatives. All Leibniz formulas have already been established above. -/
theorem covariant_kinetic_current_identity_of_mixed
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane)
    (hψ : DifferentiableAt ℝ ψ x)
    (hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x)
    (hA : DifferentiableAt ℝ A x)
    (hmix : fderiv ℝ (fderiv ℝ ψ) x (kineticCurrentBasis 0) (kineticCurrentBasis 1) =
      fderiv ℝ (fderiv ℝ ψ) x (kineticCurrentBasis 1) (kineticCurrentBasis 0)) :
    ‖planarCovariantGradient ψ A x 0‖ ^ 2 + ‖planarCovariantGradient ψ A x 1‖ ^ 2 =
      ‖planarCovariantGradient ψ A x 0 + Complex.I * planarCovariantGradient ψ A x 1‖ ^ 2 +
        planarCurl A x * ‖ψ x‖ ^ 2 +
        planarKineticCurrentPartial ψ A x 0 1 - planarKineticCurrentPartial ψ A x 1 0 := by
  rw [kinetic_current_partial_eq_jet ψ A x 0 1 hψ hψ₂ hA,
    kinetic_current_partial_eq_jet ψ A x 1 0 hψ hψ₂ hA]
  simpa only [currentJetCovariant, planarCovariantGradient, planarCurl] using
    covariant_kinetic_current_jet_identity (ψ x) (planarComplexGradient ψ x 0)
      (planarComplexGradient ψ x 1)
      (fderiv ℝ (fderiv ℝ ψ) x (kineticCurrentBasis 0) (kineticCurrentBasis 1))
      (fderiv ℝ (fderiv ℝ ψ) x (kineticCurrentBasis 1) (kineticCurrentBasis 0))
      (A x 0) (A x 1) (pullbackColumnMatrix (fderiv ℝ A x) 1 0)
      (pullbackColumnMatrix (fderiv ℝ A x) 0 1) hmix

/-- Classical pointwise kinetic/current identity under C^2 regularity of
    psi at x and differentiability of A at x. Schwarz symmetry follows
    from Mathlib, and is NOT a separate hypothesis. -/
theorem covariant_kinetic_current_identity
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : DifferentiableAt ℝ A x) :
    ‖planarCovariantGradient ψ A x 0‖ ^ 2 + ‖planarCovariantGradient ψ A x 1‖ ^ 2 =
      ‖planarCovariantGradient ψ A x 0 + Complex.I * planarCovariantGradient ψ A x 1‖ ^ 2 +
        planarCurl A x * ‖ψ x‖ ^ 2 +
        planarKineticCurrentPartial ψ A x 0 1 - planarKineticCurrentPartial ψ A x 1 0 := by
  have hψ₁ : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x := hD.differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ ψ x := hψ.isSymmSndFDerivAt (by simp)
  exact covariant_kinetic_current_identity_of_mixed ψ A x hψ₁ hψ₂ hA
    (hs.eq (kineticCurrentBasis 0) (kineticCurrentBasis 1))

end Abrikosov

#print axioms Abrikosov.covariant_kinetic_current_jet_identity
#print axioms Abrikosov.kinetic_current_conj_product_fderiv
#print axioms Abrikosov.kinetic_current_covariant_component_fderiv
#print axioms Abrikosov.kinetic_current_partial_eq_jet
#print axioms Abrikosov.covariant_kinetic_current_identity_of_mixed
#print axioms Abrikosov.covariant_kinetic_current_identity
