import AbrikosovPeriodicCurrentBoundaryCancellation

/-!
# Magnetic boundary laws imply periodic covariant current

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Keep the actual `PullbackPlane`, `MagneticTranslationLaw`,
`planarGaugeField`, `planarGaugePotential`, `planarCovariantGradient`,
`planarKineticCurrent`, and `periodicKineticCurrentField` from the imported
modules. We use D = ∇ − iA and real Fréchet differentiation of complex
scalar fields. Translation has derivative the identity. Consequently the
actual translated covariant derivative is the derivative of the translated
fields. The two boundary laws identify those fields with a genuine gauge
transform. The already established classical gauge covariance then gives
the phase law for Dψ, not an assumed periodicity of Dψ. The phase cancels
in the physical current.

General differentiable real phases are permitted. The imported affine
magnetic phase (b/2) det(s,x) + θ is shown to be differentiable by an
explicit continuous linear map; its gradient components are computed.
No quantization/nonvanishing assumption is needed for current periodicity.
We also give the C¹ current consequence of global C² ψ and C¹ A, and
feed it into the preceding actual parameter-square cancellation theorem.
No weak derivative, spectral or optimality result is asserted.

The source was not kernel-compiled in the delivery environment. The audit
commands are for the pinned toolchain with the imported modules available.
-/

open scoped ComplexConjugate
open MeasureTheory

noncomputable section
namespace Abrikosov

/-- The potential boundary law uses the actual real gradient, with the
    same positive sign as the imported gauge transform. -/
def MagneticPotentialTranslationLaw
    (A : PullbackPlane → PullbackPlane) (s : PullbackPlane)
    (α : PullbackPlane → ℝ) : Prop :=
  ∀ x : PullbackPlane, A (x + s) = A x + planarRealGradient α x

/-- The derivative of genuine translation on the real Euclidean plane. -/
theorem magnetic_shift_hasFDerivAt (s x : PullbackPlane) :
    HasFDerivAt (fun y : PullbackPlane => y + s)
      (ContinuousLinearMap.id ℝ PullbackPlane) x := by
  have h : HasFDerivAt (fun y : PullbackPlane => y)
      (ContinuousLinearMap.id ℝ PullbackPlane) x :=
    (ContinuousLinearMap.id ℝ PullbackPlane).hasFDerivAt
  exact h.add_const s

/-- Actual chain rule for the translated complex field. -/
theorem magnetic_shift_complex_fderiv (ψ : PullbackPlane → ℂ)
    (s x : PullbackPlane) (hψ : DifferentiableAt ℝ ψ (x + s)) :
    fderiv ℝ (fun y : PullbackPlane => ψ (y + s)) x = fderiv ℝ ψ (x + s) := by
  have h : HasFDerivAt (fun y : PullbackPlane => ψ (y + s))
      ((fderiv ℝ ψ (x + s)).comp (ContinuousLinearMap.id ℝ PullbackPlane)) x :=
    hψ.hasFDerivAt.comp x (magnetic_shift_hasFDerivAt s x)
  simpa only [ContinuousLinearMap.comp_id] using h.fderiv

/-- Shift both coefficient fields, then take the *actual* covariant
    gradient. The translation derivative is the identity, not a new
    formal derivative symbol. -/
theorem magnetic_shift_covariant_gradient
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (s x : PullbackPlane) (hψ : DifferentiableAt ℝ ψ (x + s)) :
    planarCovariantGradient (fun y => ψ (y + s)) (fun y => A (y + s)) x =
      planarCovariantGradient ψ A (x + s) := by
  funext i
  simp only [planarCovariantGradient, planarComplexGradient,
    magnetic_shift_complex_fderiv ψ s x hψ]

/-- Both exact boundary laws are equalities of actual functions, so one
    may differentiate their scalar-field equality. No derivative law for
    A, and no phase/periodicity law for Dψ, is assumed. -/
theorem magnetic_covariant_gradient_translate
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (s : PullbackPlane) (α : PullbackPlane → ℝ)
    (hψlaw : MagneticTranslationLaw ψ s α)
    (hAlaw : MagneticPotentialTranslationLaw A s α)
    (x : PullbackPlane) (hψx : DifferentiableAt ℝ ψ x)
    (hψs : DifferentiableAt ℝ ψ (x + s)) (hα : DifferentiableAt ℝ α x) :
    planarCovariantGradient ψ A (x + s) =
      (fun i : Fin 2 => magneticPhaseExp (α x) * planarCovariantGradient ψ A x i) := by
  have hfield : (fun y : PullbackPlane => ψ (y + s)) = planarGaugeField α ψ := by
    funext y
    exact hψlaw y
  have hpotential : (fun y : PullbackPlane => A (y + s)) = planarGaugePotential α A := by
    funext y
    exact hAlaw y
  calc
    planarCovariantGradient ψ A (x + s) =
        planarCovariantGradient (fun y => ψ (y + s)) (fun y => A (y + s)) x :=
      (magnetic_shift_covariant_gradient ψ A s x hψs).symm
    _ = planarCovariantGradient (planarGaugeField α ψ) (planarGaugePotential α A) x := by
      rw [hfield, hpotential]
    _ = _ := classical_gauge_covariance α ψ A x hα hψx

/-- A unit phase cancels in the actual current coefficient. In particular,
    the scalar field need not be nonzero at this point. -/
theorem magnetic_kinetic_current_translate
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (s : PullbackPlane) (α : PullbackPlane → ℝ)
    (hψlaw : MagneticTranslationLaw ψ s α)
    (hAlaw : MagneticPotentialTranslationLaw A s α)
    (x : PullbackPlane) (i : Fin 2) (hψx : DifferentiableAt ℝ ψ x)
    (hψs : DifferentiableAt ℝ ψ (x + s)) (hα : DifferentiableAt ℝ α x) :
    planarKineticCurrent ψ A (x + s) i = planarKineticCurrent ψ A x i := by
  unfold planarKineticCurrent
  rw [hψlaw x, magnetic_covariant_gradient_translate ψ A s α hψlaw hAlaw x hψx hψs hα]
  change (conj (planarGaugePhase α x * ψ x) *
      (planarGaugePhase α x * planarCovariantGradient ψ A x i)).im = _
  apply congrArg Complex.im
  simp only [map_mul]
  calc
    conj (planarGaugePhase α x) * conj (ψ x) *
        (planarGaugePhase α x * planarCovariantGradient ψ A x i) =
      (conj (planarGaugePhase α x) * planarGaugePhase α x) *
        (conj (ψ x) * planarCovariantGradient ψ A x i) := by ring
    _ = _ := by rw [classical_gauge_phase_conj_mul α x, one_mul]

/-- Ordinary periodicity of the actual bundled Euclidean current, in
    exactly the type needed by the preceding FTC/Fubini module. Global
    differentiability is sufficient (hence global C¹ scalar phases work). -/
theorem magnetic_kinetic_current_field_periodic
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (s : PullbackPlane) (α : PullbackPlane → ℝ)
    (hψlaw : MagneticTranslationLaw ψ s α)
    (hAlaw : MagneticPotentialTranslationLaw A s α)
    (hψ : Differentiable ℝ ψ) (hα : Differentiable ℝ α) :
    ∀ x, periodicKineticCurrentField ψ A (x + s) = periodicKineticCurrentField ψ A x := by
  intro x
  unfold periodicKineticCurrentField
  exact congrArg (fun v : Fin 2 → ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm v)
    (funext fun i => magnetic_kinetic_current_translate ψ A s α hψlaw hAlaw
      x i (hψ x) (hψ (x + s)) (hα x))

/-- Continuous linear part of the actual affine magnetic boundary phase. -/
def magneticAffinePhaseLinear (b : ℝ) (s : PullbackPlane) : PullbackPlane →L[ℝ] ℝ :=
  (b / 2) • (s 0 • (EuclideanSpace.proj (1 : Fin 2)) -
    s 1 • (EuclideanSpace.proj (0 : Fin 2)))

theorem magnetic_affine_phase_linear_apply (b : ℝ) (s v : PullbackPlane) :
    magneticAffinePhaseLinear b s v = b / 2 * magneticPlanarDet s v := by
  simp only [magneticAffinePhaseLinear, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, EuclideanSpace.coe_proj, smul_eq_mul, magneticPlanarDet]

/-- The actual affine phase has this true Fréchet derivative everywhere. -/
theorem magnetic_affine_phase_hasFDerivAt (b θ : ℝ) (s x : PullbackPlane) :
    HasFDerivAt (magneticBoundaryPhase b θ s) (magneticAffinePhaseLinear b s) x := by
  have h : HasFDerivAt (fun y => magneticAffinePhaseLinear b s y + θ)
      (magneticAffinePhaseLinear b s) x :=
    (magneticAffinePhaseLinear b s).hasFDerivAt.add_const θ
  convert h using 1
  funext y
  simp [magneticBoundaryPhase, magnetic_affine_phase_linear_apply]

/-- In physical coordinates the gradient is (b/2)(−s₂,s₁). This is
    computed from the original `planarRealGradient`, rather than stipulated. -/
theorem magnetic_affine_phase_gradient_components (b θ : ℝ) (s x : PullbackPlane) :
    planarRealGradient (magneticBoundaryPhase b θ s) x 0 = -(b / 2) * s 1 ∧
    planarRealGradient (magneticBoundaryPhase b θ s) x 1 = (b / 2) * s 0 := by
  constructor <;>
    rw [planarRealGradient_apply, (magnetic_affine_phase_hasFDerivAt b θ s x).fderiv,
      magnetic_affine_phase_linear_apply] <;>
    simp [magneticPlanarDet, EuclideanSpace.basisFun_apply, PiLp.single_apply] <;> ring

/-- Specialization of the covariant phase law to one affine magnetic
    period. Its differentiability is a theorem above, not a hypothesis. -/
theorem magnetic_affine_covariant_gradient_translate
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (b θ : ℝ) (s : PullbackPlane)
    (hψlaw : MagneticTranslationLaw ψ s (magneticBoundaryPhase b θ s))
    (hAlaw : MagneticPotentialTranslationLaw A s (magneticBoundaryPhase b θ s))
    (hψ : Differentiable ℝ ψ) (x : PullbackPlane) :
    planarCovariantGradient ψ A (x + s) =
      (fun i : Fin 2 => magneticPhaseExp (magneticBoundaryPhase b θ s x) *
        planarCovariantGradient ψ A x i) :=
  magnetic_covariant_gradient_translate ψ A s (magneticBoundaryPhase b θ s)
    hψlaw hAlaw x (hψ x) (hψ (x + s))
    (magnetic_affine_phase_hasFDerivAt b θ s x).differentiableAt

/-- Both physical current periods follow from the two magnetic scalar
    and potential boundary laws. No ordinary periodicity is assumed. -/
theorem magnetic_periodic_current_field_periodic
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (p q : PullbackPlane) (b θp θq : ℝ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q))
    (hψ : Differentiable ℝ ψ) :
    (∀ x, periodicKineticCurrentField ψ A (x + p) = periodicKineticCurrentField ψ A x) ∧
      (∀ x, periodicKineticCurrentField ψ A (x + q) = periodicKineticCurrentField ψ A x) := by
  exact ⟨magnetic_kinetic_current_field_periodic ψ A p (magneticBoundaryPhase b θp p)
      hψlaw.1 hAp hψ (fun x => (magnetic_affine_phase_hasFDerivAt b θp p x).differentiableAt),
    magnetic_kinetic_current_field_periodic ψ A q (magneticBoundaryPhase b θq q)
      hψlaw.2 hAq hψ (fun x => (magnetic_affine_phase_hasFDerivAt b θq q x).differentiableAt)⟩

/-- Under global classical C²/C¹ regularity the *actual* bundled current
    is C¹, by coordinate evaluation, complex multiplication/conjugation,
    and imaginary-part projection of genuine differentiable functions. -/
theorem magnetic_kinetic_current_field_contDiff
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (periodicKineticCurrentField ψ A) := by
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hcoord (i : Fin 2) : ContDiff ℝ 1 (fun y => planarKineticCurrent ψ A y i) := by
    let ev : (PullbackPlane →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ (kineticCurrentBasis i)
    let coeff : PullbackPlane →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
    have hd : ContDiff ℝ 1 (fun y => planarComplexGradient ψ y i) :=
      ev.contDiff.comp hgrad
    have hAi : ContDiff ℝ 1 (fun y => (A y i : ℂ)) := coeff.contDiff.comp hA
    have hI : ContDiff ℝ 1 (fun _ : PullbackPlane => Complex.I) := contDiff_const
    have hD : ContDiff ℝ 1 (fun y => planarCovariantGradient ψ A y i) :=
      hd.sub ((hI.mul hAi).mul hψ₁)
    have hc : ContDiff ℝ 1 (fun y => conj (ψ y)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp hψ₁
    exact Complex.imCLM.contDiff.comp (hc.mul hD)
  have hv : ContDiff ℝ 1 (fun y i => planarKineticCurrent ψ A y i) :=
    contDiff_pi.2 hcoord
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hv

/-- Direct connection to the prior verified cancellation theorem. Its
    C¹-current and ordinary-current-periodicity inputs are now derived
    from classical field regularity and the genuine magnetic boundary
    laws, not assumed. The integral is on the prior parameter square. -/
theorem magnetic_periodic_current_defect_integral_zero
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q)) :
    (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
      (planarKineticCurrentPartial ψ A (periodicCurrentCellPoint x0 p q z) 0 1 -
        planarKineticCurrentPartial ψ A (periodicCurrentCellPoint x0 p q z) 1 0)) = 0 := by
  obtain ⟨hp, hq⟩ := magnetic_periodic_current_field_periodic ψ A p q b θp θq
    hψlaw hAp hAq (hψ.differentiable (by norm_num))
  exact periodic_kinetic_current_defect_integral_zero ψ A x0 p q
    (magnetic_kinetic_current_field_contDiff ψ A hψ hA) hp hq

end Abrikosov

#print axioms Abrikosov.magnetic_shift_hasFDerivAt
#print axioms Abrikosov.magnetic_shift_complex_fderiv
#print axioms Abrikosov.magnetic_shift_covariant_gradient
#print axioms Abrikosov.classical_gauge_covariance
#print axioms Abrikosov.magnetic_covariant_gradient_translate
#print axioms Abrikosov.magnetic_kinetic_current_translate
#print axioms Abrikosov.magnetic_kinetic_current_field_periodic
#print axioms Abrikosov.magnetic_affine_phase_linear_apply
#print axioms Abrikosov.magnetic_affine_phase_hasFDerivAt
#print axioms Abrikosov.magnetic_affine_phase_gradient_components
#print axioms Abrikosov.magnetic_affine_covariant_gradient_translate
#print axioms Abrikosov.magnetic_periodic_current_field_periodic
#print axioms Abrikosov.magnetic_kinetic_current_field_contDiff
#print axioms Abrikosov.magnetic_periodic_current_defect_integral_zero
