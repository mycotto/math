import AbrikosovMagneticCurrentPeriodicity

/-!
# Integrated classical magnetic kinetic identity on an affine cell

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

The imported plane, actual covariant gradient, curl, scalar and potential
magnetic boundary laws, parameter square, affine map and signed determinant
are used unchanged. All integrals below are genuine Bochner set integrals
on the imported closed square in R × R, with ordinary Lebesgue volume and
one common positive Jacobian det(p,q). No physical-cell change of variables
is asserted here. Global C² scalar and C¹ potential regularity suffice.
Continuity on the compact parameter square supplies integrability, and the
previous magnetic current cancellation theorem supplies the zero defect
integral, without assuming ordinary periodicity of the current.

The constant-field lower bound is valid for either sign of b. Equality is
characterized by the actual chiral covariant derivative vanishing almost
 everywhere on the parameter square. No spectral or minimization assertion.
Source-level review only; kernel compilation and axiom audit not run locally.
-/

open MeasureTheory
noncomputable section
namespace Abrikosov

/-- Physical kinetic density, with indices 0,1 for D₁,D₂. -/
def integratedMagneticKineticDensity (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) : ℝ :=
  ‖planarCovariantGradient ψ A x 0‖ ^ 2 + ‖planarCovariantGradient ψ A x 1‖ ^ 2

/-- Actual chiral derivative D₁ + iD₂, with the original sign of D_A. -/
def integratedMagneticChiralDerivative (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) : ℂ :=
  planarCovariantGradient ψ A x 0 + Complex.I * planarCovariantGradient ψ A x 1

def integratedMagneticChiralDensity (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) : ℝ :=
  ‖integratedMagneticChiralDerivative ψ A x‖ ^ 2

def integratedMagneticMassDensity (ψ : PullbackPlane → ℂ) (x : PullbackPlane) : ℝ :=
  ‖ψ x‖ ^ 2

def integratedMagneticCurlMassDensity (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) : ℝ :=
  planarCurl A x * integratedMagneticMassDensity ψ x

def integratedMagneticCurrentDefect (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) : ℝ :=
  planarKineticCurrentPartial ψ A x 0 1 - planarKineticCurrentPartial ψ A x 1 0

/-- A real Bochner integral on the actual affine parameter square.
    For positively oriented cells the weight is the positive Jacobian. -/
def integratedMagneticCellIntegral (x0 p q : PullbackPlane)
    (f : PullbackPlane → ℝ) : ℝ :=
  ∫ z in periodicCurrentSquare,
    magneticPlanarDet p q * f (periodicCurrentCellPoint x0 p q z)

/-- Classical regularity gives continuity of the original covariant components. -/
theorem integrated_magnetic_covariant_component_continuous
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) (i : Fin 2) :
    Continuous (fun x => planarCovariantGradient ψ A x i) := by
  have hgrad : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  let ev : (PullbackPlane →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (kineticCurrentBasis i)
  let coeff : PullbackPlane →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hd : Continuous (fun x => planarComplexGradient ψ x i) :=
    ev.continuous.comp hgrad.continuous
  have ha : Continuous (fun x => (A x i : ℂ)) :=
    coeff.continuous.comp hA.continuous
  exact hd.sub ((continuous_const.mul ha).mul hψ.continuous)

/-- The actual physical curl is continuous for a classical C¹ connection. -/
theorem integrated_magnetic_curl_continuous
    (A : PullbackPlane → PullbackPlane) (hA : ContDiff ℝ 1 A) :
    Continuous (planarCurl A) := by
  have hDA : ContDiff ℝ 0 (fderiv ℝ A) := hA.fderiv_right (by norm_num)
  have hentry (i j : Fin 2) :
      Continuous (fun x => pullbackColumnMatrix (fderiv ℝ A x) i j) := by
    let ev : PullbackCLM →L[ℝ] PullbackPlane :=
      ContinuousLinearMap.apply ℝ PullbackPlane (kineticCurrentBasis j)
    let P : PullbackPlane →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : Continuous (fun x : PullbackPlane => P (ev (fderiv ℝ A x))) :=
      P.continuous.comp (ev.continuous.comp hDA.continuous)
    simpa only [P, ev, ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj,
      kineticCurrentBasis, pullbackColumnMatrix_apply] using hc
  exact (hentry 1 0).sub (hentry 0 1)

/-- No integrability of the physical densities on the entire plane is
    needed. The compact parameter square and continuity suffice. -/
theorem integrated_magnetic_cell_integrable
    (x0 p q : PullbackPlane) (f : PullbackPlane → ℝ) (hf : Continuous f) :
    IntegrableOn (fun z => magneticPlanarDet p q *
      f (periodicCurrentCellPoint x0 p q z)) periodicCurrentSquare
      (volume : Measure (ℝ × ℝ)) := by
  have hc : Continuous (fun z => magneticPlanarDet p q *
      f (periodicCurrentCellPoint x0 p q z)) :=
    continuous_const.mul (hf.comp (periodic_current_cellPoint_continuous x0 p q))
  exact hc.continuousOn.integrableOn_compact periodic_current_square_compact

/-- Real integral linearity, justified by the preceding actual integrability. -/
theorem integrated_magnetic_cell_add
    (x0 p q : PullbackPlane) (f g : PullbackPlane → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    integratedMagneticCellIntegral x0 p q (fun x => f x + g x) =
      integratedMagneticCellIntegral x0 p q f + integratedMagneticCellIntegral x0 p q g := by
  unfold integratedMagneticCellIntegral
  simp only [mul_add]
  exact integral_add (integrated_magnetic_cell_integrable x0 p q f hf)
    (integrated_magnetic_cell_integrable x0 p q g hg)

/-- All three densities and the current defect are continuous. In particular,
    continuity of the defect follows from the previously proved actual
    pointwise identity, without postulating a new derivative formula. -/
theorem integrated_magnetic_densities_continuous
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) :
    Continuous (integratedMagneticKineticDensity ψ A) ∧
      Continuous (integratedMagneticChiralDensity ψ A) ∧
      Continuous (integratedMagneticCurlMassDensity ψ A) ∧
      Continuous (integratedMagneticCurrentDefect ψ A) := by
  have h0 := integrated_magnetic_covariant_component_continuous ψ A hψ hA 0
  have h1 := integrated_magnetic_covariant_component_continuous ψ A hψ hA 1
  have hk : Continuous (integratedMagneticKineticDensity ψ A) :=
    (h0.norm.pow 2).add (h1.norm.pow 2)
  have hl : Continuous (integratedMagneticChiralDensity ψ A) := by
    exact (h0.add (continuous_const.mul h1)).norm.pow 2
  have hm : Continuous (integratedMagneticCurlMassDensity ψ A) :=
    (integrated_magnetic_curl_continuous A hA).mul (hψ.continuous.norm.pow 2)
  have hr : integratedMagneticCurrentDefect ψ A = (fun x =>
      integratedMagneticKineticDensity ψ A x -
        (integratedMagneticChiralDensity ψ A x + integratedMagneticCurlMassDensity ψ A x)) := by
    funext x
    have h := covariant_kinetic_current_identity ψ A x hψ.contDiffAt
      (hA.differentiable (by norm_num) x)
    unfold integratedMagneticCurrentDefect integratedMagneticKineticDensity
      integratedMagneticChiralDensity integratedMagneticChiralDerivative
      integratedMagneticCurlMassDensity integratedMagneticMassDensity
    linarith only [h]
  refine ⟨hk, hl, hm, ?_⟩
  rw [hr]
  exact hk.sub (hl.add hm)

/-- The integrated magnetic kinetic identity. All three integrals retain
    exactly the same determinant factor through integratedMagneticCellIntegral.
    The proof even works with a signed weight; the intended positive cell
    is imposed in the lower-bound and equality statements below. -/
theorem integrated_magnetic_kinetic_identity
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q)) :
    integratedMagneticCellIntegral x0 p q (integratedMagneticKineticDensity ψ A) =
      integratedMagneticCellIntegral x0 p q (integratedMagneticChiralDensity ψ A) +
      integratedMagneticCellIntegral x0 p q (integratedMagneticCurlMassDensity ψ A) := by
  let k := integratedMagneticKineticDensity ψ A
  let l := integratedMagneticChiralDensity ψ A
  let m := integratedMagneticCurlMassDensity ψ A
  let r := integratedMagneticCurrentDefect ψ A
  obtain ⟨hk, hl, hm, hr⟩ := integrated_magnetic_densities_continuous ψ A hψ hA
  have hp (x : PullbackPlane) : k x = (l x + m x) + r x := by
    have h := covariant_kinetic_current_identity ψ A x hψ.contDiffAt
      (hA.differentiable (by norm_num) x)
    dsimp [k, l, m, r, integratedMagneticKineticDensity, integratedMagneticChiralDensity,
      integratedMagneticChiralDerivative, integratedMagneticCurlMassDensity,
      integratedMagneticMassDensity, integratedMagneticCurrentDefect]
    linarith only [h]
  have hz : integratedMagneticCellIntegral x0 p q r = 0 :=
    magnetic_periodic_current_defect_integral_zero ψ A x0 p q b θp θq hψ hA hψlaw hAp hAq
  change integratedMagneticCellIntegral x0 p q k =
    integratedMagneticCellIntegral x0 p q l + integratedMagneticCellIntegral x0 p q m
  calc
    integratedMagneticCellIntegral x0 p q k =
        integratedMagneticCellIntegral x0 p q (fun x => (l x + m x) + r x) := by
      exact congrArg (integratedMagneticCellIntegral x0 p q) (funext hp)
    _ = integratedMagneticCellIntegral x0 p q (fun x => l x + m x) +
          integratedMagneticCellIntegral x0 p q r :=
      integrated_magnetic_cell_add x0 p q _ r (hl.add hm) hr
    _ = integratedMagneticCellIntegral x0 p q l + integratedMagneticCellIntegral x0 p q m := by
      rw [integrated_magnetic_cell_add x0 p q l m hl hm, hz, add_zero]

/-- Explicit version of the single identity in actual weighted set-integral notation. -/
theorem integrated_magnetic_kinetic_identity_setIntegral
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q)) :
    (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
      (‖planarCovariantGradient ψ A (periodicCurrentCellPoint x0 p q z) 0‖ ^ 2 +
        ‖planarCovariantGradient ψ A (periodicCurrentCellPoint x0 p q z) 1‖ ^ 2)) =
      (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
        ‖planarCovariantGradient ψ A (periodicCurrentCellPoint x0 p q z) 0 +
          Complex.I * planarCovariantGradient ψ A (periodicCurrentCellPoint x0 p q z) 1‖ ^ 2) +
      (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
        (planarCurl A (periodicCurrentCellPoint x0 p q z) *
          ‖ψ (periodicCurrentCellPoint x0 p q z)‖ ^ 2)) :=
  integrated_magnetic_kinetic_identity ψ A x0 p q b θp θq hψ hA hψlaw hAp hAq

/-- When the actual curl equals the constant boundary field b, the magnetic
    term is b times the weighted mass, with no sign restriction on b. -/
theorem integrated_magnetic_kinetic_constant_field
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q))
    (hB : ∀ x, planarCurl A x = b) :
    integratedMagneticCellIntegral x0 p q (integratedMagneticKineticDensity ψ A) =
      integratedMagneticCellIntegral x0 p q (integratedMagneticChiralDensity ψ A) +
      b * integratedMagneticCellIntegral x0 p q (integratedMagneticMassDensity ψ) := by
  rw [integrated_magnetic_kinetic_identity ψ A x0 p q b θp θq hψ hA hψlaw hAp hAq]
  have hm : integratedMagneticCellIntegral x0 p q (integratedMagneticCurlMassDensity ψ A) =
      b * integratedMagneticCellIntegral x0 p q (integratedMagneticMassDensity ψ) := by
    unfold integratedMagneticCellIntegral integratedMagneticCurlMassDensity
    simp only [hB]
    calc
      (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
          (b * integratedMagneticMassDensity ψ (periodicCurrentCellPoint x0 p q z))) =
          ∫ z in periodicCurrentSquare, b * (magneticPlanarDet p q *
            integratedMagneticMassDensity ψ (periodicCurrentCellPoint x0 p q z)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by ring)
      _ = _ := integral_const_mul _ _
  rw [hm]

/-- Constant-field kinetic lower bound on a positively oriented cell. -/
theorem integrated_magnetic_kinetic_lower_bound
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q))
    (hB : ∀ x, planarCurl A x = b) :
    b * integratedMagneticCellIntegral x0 p q (integratedMagneticMassDensity ψ) ≤
      integratedMagneticCellIntegral x0 p q (integratedMagneticKineticDensity ψ A) := by
  have hnonneg : 0 ≤ integratedMagneticCellIntegral x0 p q (integratedMagneticChiralDensity ψ A) := by
    unfold integratedMagneticCellIntegral integratedMagneticChiralDensity
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall (fun z => mul_nonneg hdet.le (sq_nonneg _))
  rw [integrated_magnetic_kinetic_constant_field ψ A x0 p q b θp θq hψ hA hψlaw hAp hAq hB]
  linarith

/-- Equality means the actual chiral derivative is zero a.e. for the
    restricted Lebesgue measure on the parameter square. Integrability
    is obtained from smoothness; it is not replaced by a formal zero integral. -/
theorem integrated_magnetic_kinetic_equality_iff
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q))
    (hB : ∀ x, planarCurl A x = b) :
    integratedMagneticCellIntegral x0 p q (integratedMagneticKineticDensity ψ A) =
      b * integratedMagneticCellIntegral x0 p q (integratedMagneticMassDensity ψ) ↔
      ∀ᵐ z ∂((volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare),
        integratedMagneticChiralDerivative ψ A (periodicCurrentCellPoint x0 p q z) = 0 := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare
  let f : (ℝ × ℝ) → ℝ := fun z => magneticPlanarDet p q *
    integratedMagneticChiralDensity ψ A (periodicCurrentCellPoint x0 p q z)
  have hi : Integrable f μ := integrated_magnetic_cell_integrable x0 p q _
    (integrated_magnetic_densities_continuous ψ A hψ hA).2.1
  have hn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun z =>
    mul_nonneg hdet.le (sq_nonneg _)
  have he : (∫ z, f z ∂μ) = 0 ↔ f =ᵐ[μ] 0 :=
    integral_eq_zero_iff_of_nonneg_ae hn hi
  rw [integrated_magnetic_kinetic_constant_field ψ A x0 p q b θp θq hψ hA hψlaw hAp hAq hB]
  change (∫ z, f z ∂μ) + b * integratedMagneticCellIntegral x0 p q
    (integratedMagneticMassDensity ψ) = b * integratedMagneticCellIntegral x0 p q
    (integratedMagneticMassDensity ψ) ↔ ∀ᵐ z ∂μ,
    integratedMagneticChiralDerivative ψ A (periodicCurrentCellPoint x0 p q z) = 0
  constructor
  · intro h
    have hz : (∫ z, f z ∂μ) = 0 := by linarith only [h]
    filter_upwards [he.mp hz] with z hz'
    have hs : magneticPlanarDet p q *
        ‖integratedMagneticChiralDerivative ψ A (periodicCurrentCellPoint x0 p q z)‖ ^ 2 = 0 := hz'
    have hsq := (mul_eq_zero.mp hs).resolve_left hdet.ne'
    by_contra hne
    have hp : 0 < ‖integratedMagneticChiralDerivative ψ A (periodicCurrentCellPoint x0 p q z)‖ :=
      norm_pos_iff.mpr hne
    exact (ne_of_gt (pow_pos hp 2)) hsq
  · intro h
    have hzero : f =ᵐ[μ] 0 := by
      filter_upwards [h] with z hz
      simp [f, integratedMagneticChiralDensity, hz]
    rw [he.mpr hzero, zero_add]

end Abrikosov

#print axioms Abrikosov.covariant_kinetic_current_identity
#print axioms Abrikosov.magnetic_periodic_current_defect_integral_zero
#print axioms Abrikosov.integrated_magnetic_covariant_component_continuous
#print axioms Abrikosov.integrated_magnetic_curl_continuous
#print axioms Abrikosov.integrated_magnetic_cell_integrable
#print axioms Abrikosov.integrated_magnetic_cell_add
#print axioms Abrikosov.integrated_magnetic_densities_continuous
#print axioms Abrikosov.integrated_magnetic_kinetic_identity
#print axioms Abrikosov.integrated_magnetic_kinetic_identity_setIntegral
#print axioms Abrikosov.integrated_magnetic_kinetic_constant_field
#print axioms Abrikosov.integrated_magnetic_kinetic_lower_bound
#print axioms Abrikosov.integrated_magnetic_kinetic_equality_iff
