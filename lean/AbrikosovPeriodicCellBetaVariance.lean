import AbrikosovPeriodicCellMassPositive

/-!
# Variance identity and lower bound for the actual periodic-cell beta

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Keep the original affine parameter square, signed Jacobian, weighted moments
and area-normalized beta. For positive area and nonzero mass the normalized
physical density is rho = (Delta / M2) |psi|^2. The actual restricted Lebesgue
measure on the parameter square has mass one. The variance is its integral
of (rho - 1)^2, i.e. the area-normalized physical variance. No new assumption
of an integral identity, and no Fourier or Poisson argument, is used.

The local environment lacks the target Lean toolchain. The following source
and audit commands require kernel verification in the pinned environment.
-/

open Set MeasureTheory
noncomputable section
namespace Abrikosov

/-- The original closed parameter square has Lebesgue area one. -/
theorem periodic_cell_beta_square_volume :
    (volume : Measure (ℝ × ℝ)) periodicCurrentSquare = 1 := by
  rw [periodicCurrentSquare, Measure.volume_eq_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc]

/-- Integration of a real constant over the actual parameter square. -/
theorem periodic_cell_beta_square_integral_const (c : ℝ) :
    (∫ _z in periodicCurrentSquare, c ∂(volume : Measure (ℝ × ℝ))) = c := by
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ,
    periodic_cell_beta_square_volume] <;> simp

/-- The physical density divided by its cell mean M2 / Delta.
We retain the actual M2, including its original Jacobian factor. -/
def periodicCellNormalizedDensity (x0 p q : PullbackPlane)
    (ψ : PullbackPlane → ℂ) (x : PullbackPlane) : ℝ :=
  (periodicCellMoment x0 p q ψ 2)⁻¹ * (magneticPlanarDet p q * ‖ψ x‖ ^ 2)

/-- The normalized density's variance on the actual unit parameter square.
For positive Delta this is the physical cell integral divided by Delta. -/
def periodicCellBetaVariance (x0 p q : PullbackPlane)
    (ψ : PullbackPlane → ℂ) : ℝ :=
  ∫ z in periodicCurrentSquare,
    (periodicCellNormalizedDensity x0 p q ψ
      (periodicCurrentCellPoint x0 p q z) - 1) ^ 2

/-- The parameter-square variance is precisely the original Jacobian-weighted
cell integral of the squared deviation, divided by the true area. -/
theorem periodic_cell_beta_variance_eq_normalized_cell_integral
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ)
    (hd : magneticPlanarDet p q ≠ 0) :
    periodicCellBetaVariance x0 p q ψ =
      integratedMagneticCellIntegral x0 p q
        (fun x => (periodicCellNormalizedDensity x0 p q ψ x - 1) ^ 2) /
        magneticPlanarDet p q := by
  have h : integratedMagneticCellIntegral x0 p q
      (fun x => (periodicCellNormalizedDensity x0 p q ψ x - 1) ^ 2) =
      magneticPlanarDet p q * periodicCellBetaVariance x0 p q ψ := by
    unfold integratedMagneticCellIntegral periodicCellBetaVariance
    exact integral_const_mul _ _
  rw [h]
  exact (eq_div_iff hd).mpr (by ring)

/-- Continuity of the original field gives continuity of its normalized density. -/
theorem periodic_cell_normalized_density_continuous
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (hψ : Continuous ψ) :
    Continuous (periodicCellNormalizedDensity x0 p q ψ) := by
  unfold periodicCellNormalizedDensity
  exact continuous_const.mul (continuous_const.mul (hψ.norm.pow 2))

/-- The normalized density has mean one (no extra normalization assumption). -/
theorem periodic_cell_normalized_density_integral
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ)
    (hm : periodicCellMoment x0 p q ψ 2 ≠ 0) :
    (∫ z in periodicCurrentSquare, periodicCellNormalizedDensity x0 p q ψ
      (periodicCurrentCellPoint x0 p q z)) = 1 := by
  unfold periodicCellNormalizedDensity
  rw [integral_const_mul]
  change (periodicCellMoment x0 p q ψ 2)⁻¹ * periodicCellMoment x0 p q ψ 2 = 1
  exact inv_mul_cancel₀ hm

/-- The second moment of the normalized density is exactly the original beta. -/
theorem periodic_cell_normalized_density_sq_integral
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ)
    (hm : periodicCellMoment x0 p q ψ 2 ≠ 0) :
    (∫ z in periodicCurrentSquare, (periodicCellNormalizedDensity x0 p q ψ
      (periodicCurrentCellPoint x0 p q z)) ^ 2) = periodicCellBeta x0 p q ψ := by
  let m := periodicCellMoment x0 p q ψ 2
  let d := magneticPlanarDet p q
  have hm' : m ≠ 0 := hm
  calc
    _ = ∫ z in periodicCurrentSquare, (d / m ^ 2) *
        (d * ‖ψ (periodicCurrentCellPoint x0 p q z)‖ ^ 4) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change (m⁻¹ * (d * ‖ψ (periodicCurrentCellPoint x0 p q z)‖ ^ 2)) ^ 2 = _
        field_simp [hm'] <;> ring)
    _ = (d / m ^ 2) * periodicCellMoment x0 p q ψ 4 := integral_const_mul _ _
    _ = periodicCellBeta x0 p q ψ := by
      change (d / m ^ 2) * periodicCellMoment x0 p q ψ 4 =
        d * periodicCellMoment x0 p q ψ 4 / m ^ 2
      ring

/-- Main variance identity. Compactness and continuity justify all the
Bochner integral additions and subtractions used in expanding the square. -/
theorem periodic_cell_beta_sub_one_eq_variance
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (hψ : Continuous ψ)
    (hm : periodicCellMoment x0 p q ψ 2 ≠ 0) :
    periodicCellBeta x0 p q ψ - 1 = periodicCellBetaVariance x0 p q ψ := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare
  let f : ℝ × ℝ → ℝ := fun z => periodicCellNormalizedDensity x0 p q ψ
    (periodicCurrentCellPoint x0 p q z)
  have hf : Continuous f := (periodic_cell_normalized_density_continuous x0 p q ψ hψ).comp
    (periodic_current_cellPoint_continuous x0 p q)
  have hfi : Integrable f μ := hf.continuousOn.integrableOn_compact periodic_current_square_compact
  have hf2i : Integrable (fun z => f z ^ 2) μ :=
    (hf.pow 2).continuousOn.integrableOn_compact periodic_current_square_compact
  have h2fi : Integrable (fun z => (2 : ℝ) * f z) μ := hfi.const_mul 2
  have hci : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μ :=
    continuous_const.continuousOn.integrableOn_compact periodic_current_square_compact
  have hsub : Integrable (fun z => f z ^ 2 - 2 * f z) μ := hf2i.sub h2fi
  have hfirst : (∫ z, f z ∂μ) = 1 := periodic_cell_normalized_density_integral x0 p q ψ hm
  have hsecond : (∫ z, f z ^ 2 ∂μ) = periodicCellBeta x0 p q ψ :=
    periodic_cell_normalized_density_sq_integral x0 p q ψ hm
  have hone : (∫ _z, (1 : ℝ) ∂μ) = 1 := periodic_cell_beta_square_integral_const 1
  change periodicCellBeta x0 p q ψ - 1 = ∫ z, (f z - 1) ^ 2 ∂μ
  symm
  calc
    (∫ z, (f z - 1) ^ 2 ∂μ) = ∫ z, (f z ^ 2 - 2 * f z) + 1 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by ring)
    _ = periodicCellBeta x0 p q ψ - 1 := by
      rw [integral_add hsub hci, integral_sub hf2i h2fi, integral_const_mul,
        hsecond, hfirst, hone] <;> ring

/-- The variance is nonnegative because the actual integrand is a square. -/
theorem periodic_cell_beta_variance_nonneg (x0 p q : PullbackPlane)
    (ψ : PullbackPlane → ℂ) : 0 ≤ periodicCellBetaVariance x0 p q ψ := by
  unfold periodicCellBetaVariance
  exact integral_nonneg_of_ae (Filter.Eventually.of_forall (fun z => sq_nonneg _))

/-- Beta >= 1 on any positive-mass continuous cell. -/
theorem periodic_cell_beta_ge_one_of_mass_pos
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (hψ : Continuous ψ)
    (hm : 0 < periodicCellMoment x0 p q ψ 2) :
    1 ≤ periodicCellBeta x0 p q ψ := by
  apply sub_nonneg.mp
  rw [periodic_cell_beta_sub_one_eq_variance x0 p q ψ hψ hm.ne']
  exact periodic_cell_beta_variance_nonneg x0 p q ψ

/-- Variance formula specialized to the actual nonzero magnetic-periodic
field; the nonzero denominator follows from strict positivity of mass. -/
theorem periodic_cell_magnetic_beta_sub_one_eq_variance
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) (hne : ψ ≠ 0) :
    periodicCellBeta x0 p q ψ - 1 = periodicCellBetaVariance x0 p q ψ :=
  periodic_cell_beta_sub_one_eq_variance x0 p q ψ hψ
    ((periodic_cell_magnetic_mass_pos_iff ψ x0 p q b θp θq hdet hψ hψlaw).mpr hne).ne'

/-- The magnetic-periodic theorem has no independent mass hypothesis:
strictly positive mass is supplied by the imported nonzero-field theorem. -/
theorem periodic_cell_magnetic_beta_ge_one
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) (hne : ψ ≠ 0) :
    1 ≤ periodicCellBeta x0 p q ψ := by
  exact periodic_cell_beta_ge_one_of_mass_pos x0 p q ψ hψ
    ((periodic_cell_magnetic_mass_pos_iff ψ x0 p q b θp θq hdet hψ hψlaw).mpr hne)

/-- Equality is equivalent to the normalized density being one at *every*
point of the closed square, including its boundary. Use the actual
nonnegative integrable square and the imported dense-interior lemma. -/
theorem periodic_cell_beta_eq_one_iff_normalized_density
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (hψ : Continuous ψ)
    (hm : periodicCellMoment x0 p q ψ 2 ≠ 0) :
    periodicCellBeta x0 p q ψ = 1 ↔
      ∀ z ∈ periodicCurrentSquare, periodicCellNormalizedDensity x0 p q ψ
        (periodicCurrentCellPoint x0 p q z) = 1 := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare
  let f : ℝ × ℝ → ℝ := fun z => periodicCellNormalizedDensity x0 p q ψ
    (periodicCurrentCellPoint x0 p q z) - 1
  have hf : Continuous f := ((periodic_cell_normalized_density_continuous x0 p q ψ hψ).comp
    (periodic_current_cellPoint_continuous x0 p q)).sub continuous_const
  have hi : Integrable (fun z => f z ^ 2) μ :=
    (hf.pow 2).continuousOn.integrableOn_compact periodic_current_square_compact
  have hn : 0 ≤ᵐ[μ] (fun z => f z ^ 2) :=
    Filter.Eventually.of_forall (fun z => sq_nonneg (f z))
  have hv : periodicCellBeta x0 p q ψ - 1 = ∫ z, f z ^ 2 ∂μ :=
    periodic_cell_beta_sub_one_eq_variance x0 p q ψ hψ hm
  have hziff : (∫ z, f z ^ 2 ∂μ) = 0 ↔ (fun z => f z ^ 2) =ᵐ[μ] 0 :=
    integral_eq_zero_iff_of_nonneg_ae hn hi
  letI : Measure.IsOpenPosMeasure (volume : Measure (ℝ × ℝ)) := by
    change Measure.IsOpenPosMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  constructor
  · intro heq
    have hzero : (∫ z, f z ^ 2 ∂μ) = 0 := by rw [← hv, heq, sub_self]
    have hae : f =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hziff.mp hzero] with z hz
      change f z = 0
      have hz' : f z ^ 2 = 0 := hz
      by_contra hne
      exact (pow_ne_zero 2 hne) hz'
    have hclosed : Set.EqOn f (fun _ => (0 : ℝ)) periodicCurrentSquare :=
      Measure.eqOn_of_ae_eq (μ := (volume : Measure (ℝ × ℝ))) hae
        hf.continuousOn continuous_const.continuousOn
        (by rw [kinetic_equality_square_closure_interior])
    intro z hz
    have hz' : f z = 0 := hclosed hz
    exact sub_eq_zero.mp hz'
  · intro h
    have hae : (fun z => f z ^ 2) =ᵐ[μ] 0 := by
      exact ae_restrict_of_forall_mem periodic_current_square_compact.measurableSet
        (fun z hz => by simp [f, h z hz])
    exact sub_eq_zero.mp (hv.trans (hziff.mpr hae))

/-- Pointwise unit normalized density means the unnormalized density equals
its actual cell mean. Neither denominator is allowed to be zero. -/
theorem periodic_cell_normalized_density_eq_one_iff
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (x : PullbackPlane)
    (hd : magneticPlanarDet p q ≠ 0) (hm : periodicCellMoment x0 p q ψ 2 ≠ 0) :
    periodicCellNormalizedDensity x0 p q ψ x = 1 ↔
      ‖ψ x‖ ^ 2 = periodicCellMoment x0 p q ψ 2 / magneticPlanarDet p q := by
  unfold periodicCellNormalizedDensity
  constructor
  · intro h
    have hh : magneticPlanarDet p q * ‖ψ x‖ ^ 2 = periodicCellMoment x0 p q ψ 2 := by
      calc
        _ = periodicCellMoment x0 p q ψ 2 * ((periodicCellMoment x0 p q ψ 2)⁻¹ *
            (magneticPlanarDet p q * ‖ψ x‖ ^ 2)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
        _ = _ := by rw [h, mul_one]
    exact (eq_div_iff hd).mpr (by simpa only [mul_comm] using hh)
  · intro h
    have hh := (eq_div_iff hd).mp h
    rw [mul_comm (magneticPlanarDet p q) (‖ψ x‖ ^ 2), hh, inv_mul_cancel₀ hm]

/-- Equality on the physical closed affine cell: the density must equal
its cell mean at every point. The physical cell is the actual set image. -/
theorem periodic_cell_beta_eq_one_iff_mean_density_on_closed_cell
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (hψ : Continuous ψ)
    (hdet : 0 < magneticPlanarDet p q) (hm : 0 < periodicCellMoment x0 p q ψ 2) :
    periodicCellBeta x0 p q ψ = 1 ↔
      ∀ x ∈ periodicCurrentCellPoint x0 p q '' periodicCurrentSquare,
        ‖ψ x‖ ^ 2 = periodicCellMoment x0 p q ψ 2 / magneticPlanarDet p q := by
  rw [periodic_cell_beta_eq_one_iff_normalized_density x0 p q ψ hψ hm.ne']
  constructor
  · intro h x hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact (periodic_cell_normalized_density_eq_one_iff x0 p q ψ _ hdet.ne' hm.ne').mp (h z hz)
  · intro h z hz
    exact (periodic_cell_normalized_density_eq_one_iff x0 p q ψ _ hdet.ne' hm.ne').mpr
      (h _ ⟨z, hz, rfl⟩)

/-- Constant density on the closed physical cell is equivalent to beta=1.
The value of any such constant is forced to be the true mean by integration. -/
theorem periodic_cell_beta_eq_one_iff_constant_on_closed_cell
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (hψ : Continuous ψ)
    (hdet : 0 < magneticPlanarDet p q) (hm : 0 < periodicCellMoment x0 p q ψ 2) :
    periodicCellBeta x0 p q ψ = 1 ↔
      ∃ c : ℝ, ∀ x ∈ periodicCurrentCellPoint x0 p q '' periodicCurrentSquare, ‖ψ x‖ ^ 2 = c := by
  rw [periodic_cell_beta_eq_one_iff_mean_density_on_closed_cell x0 p q ψ hψ hdet hm]
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨c, hc⟩
    have hmc : periodicCellMoment x0 p q ψ 2 = magneticPlanarDet p q * c := by
      unfold periodicCellMoment integratedMagneticCellIntegral
      calc
        _ = ∫ _z in periodicCurrentSquare, magneticPlanarDet p q * c := by
          apply integral_congr_ae
          exact ae_restrict_of_forall_mem periodic_current_square_compact.measurableSet
            (fun z hz => by
              change magneticPlanarDet p q * ‖ψ (periodicCurrentCellPoint x0 p q z)‖ ^ 2 =
                magneticPlanarDet p q * c
              rw [hc _ ⟨z, hz, rfl⟩])
        _ = _ := periodic_cell_beta_square_integral_const _
    have hcmean : c = periodicCellMoment x0 p q ψ 2 / magneticPlanarDet p q :=
      (eq_div_iff hdet.ne').mpr (by rw [hmc, mul_comm])
    intro x hx
    exact (hc x hx).trans hcmean

/-- The equality criterion for nonzero continuous magnetic-periodic fields,
with positive mass derived from the preceding module. -/
theorem periodic_cell_magnetic_beta_eq_one_iff_constant_on_closed_cell
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) (hne : ψ ≠ 0) :
    periodicCellBeta x0 p q ψ = 1 ↔
      ∃ c : ℝ, ∀ x ∈ periodicCurrentCellPoint x0 p q '' periodicCurrentSquare, ‖ψ x‖ ^ 2 = c :=
  periodic_cell_beta_eq_one_iff_constant_on_closed_cell x0 p q ψ hψ hdet
    ((periodic_cell_magnetic_mass_pos_iff ψ x0 p q b θp θq hdet hψ hψlaw).mpr hne)

end Abrikosov

#print axioms Abrikosov.periodic_cell_beta_square_volume
#print axioms Abrikosov.periodic_cell_beta_square_integral_const
#print axioms Abrikosov.periodic_cell_beta_variance_eq_normalized_cell_integral
#print axioms Abrikosov.periodic_cell_normalized_density_continuous
#print axioms Abrikosov.periodic_cell_normalized_density_integral
#print axioms Abrikosov.periodic_cell_normalized_density_sq_integral
#print axioms Abrikosov.periodic_cell_beta_sub_one_eq_variance
#print axioms Abrikosov.periodic_cell_beta_variance_nonneg
#print axioms Abrikosov.periodic_cell_beta_ge_one_of_mass_pos
#print axioms Abrikosov.periodic_cell_magnetic_beta_sub_one_eq_variance
#print axioms Abrikosov.periodic_cell_magnetic_beta_ge_one
#print axioms Abrikosov.periodic_cell_beta_eq_one_iff_normalized_density
#print axioms Abrikosov.periodic_cell_normalized_density_eq_one_iff
#print axioms Abrikosov.periodic_cell_beta_eq_one_iff_mean_density_on_closed_cell
#print axioms Abrikosov.periodic_cell_beta_eq_one_iff_constant_on_closed_cell
#print axioms Abrikosov.periodic_cell_magnetic_beta_eq_one_iff_constant_on_closed_cell
