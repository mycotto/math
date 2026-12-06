import AbrikosovPrismEnergyDecomposition

/-!
# Equality defects for the Abrikosov prism, §10

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Reference: Abrikosov v2, DOI 10.5281/zenodo.24890076, equation (10.2).
This module uses the actual definitions and theorem from the supplied
`AbrikosovPrismEnergyDecomposition.lean`, without replacing the volume,
planar energy, or longitudinal density by abstract placeholders.
The earlier source notes that its comparison manuscript was inspected but
its exact identity with the DOI version was not independently established.

Inputs: positive finite height, positive κ, integrability of both density
parts, the a.e. lower bound on slice energy, and equality of the actual
total prism energy with T * m₂. Equation (10.2) is invoked as a theorem,
not a new hypothesis. The scalar m₂ need not be nonnegative or attained.

Outputs: the two defect integrals vanish, the slice energy equals m₂ a.e.,
and each of the three longitudinal components vanishes a.e. with respect
to the actual restricted product Lebesgue measure (equivalently ambient
volume restricted to D × (0,T)). No Sobolev slicing, weak-derivative
identification, gauge transformation, or classification is claimed.

Validation: independently compiled and axiom-audited with the pinned
Lean / Mathlib toolchain. The checks below can be rerun.
-/

open Set Filter MeasureTheory

noncomputable section

namespace Abrikosov

/-- A sum of the genuine squared longitudinal component magnitudes is zero
exactly when all three components vanish, since κ² is strictly positive. -/
theorem prism_longitudinal_density_eq_zero_iff
    (κ : ℝ) (hκ : 0 < κ) (d₃ : PrismPoint → ℂ)
    (b₁ b₂ : PrismPoint → ℝ) (x : PrismPoint) :
    prismLongitudinalDensity κ d₃ b₁ b₂ x = 0 ↔
      d₃ x = 0 ∧ b₁ x = 0 ∧ b₂ x = 0 := by
  constructor
  · intro hz
    change ‖d₃ x‖ ^ 2 + κ ^ 2 * (b₁ x ^ 2 + b₂ x ^ 2) = 0 at hz
    have hκsq : 0 < κ ^ 2 := pow_pos hκ 2
    have hbnonneg : 0 ≤ b₁ x ^ 2 + b₂ x ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hprodnonneg : 0 ≤ κ ^ 2 * (b₁ x ^ 2 + b₂ x ^ 2) :=
      mul_nonneg hκsq.le hbnonneg
    have hd : ‖d₃ x‖ ^ 2 = 0 := by
      linarith only [hz, hprodnonneg, sq_nonneg ‖d₃ x‖]
    have hprod : κ ^ 2 * (b₁ x ^ 2 + b₂ x ^ 2) = 0 := by
      linarith only [hz, hd]
    have hb : b₁ x ^ 2 + b₂ x ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hκsq)
    have hb₁ : b₁ x ^ 2 = 0 := by
      linarith only [hb, sq_nonneg (b₁ x), sq_nonneg (b₂ x)]
    have hb₂ : b₂ x ^ 2 = 0 := by
      linarith only [hb, sq_nonneg (b₁ x), sq_nonneg (b₂ x)]
    have hd₀ : d₃ x = 0 := by
      apply norm_eq_zero.mp
      simpa only [pow_two, mul_eq_zero, or_self] using hd
    have hb₁₀ : b₁ x = 0 := by
      simpa only [pow_two, mul_eq_zero, or_self] using hb₁
    have hb₂₀ : b₂ x = 0 := by
      simpa only [pow_two, mul_eq_zero, or_self] using hb₂
    exact ⟨hd₀, hb₁₀, hb₂₀⟩
  · rintro ⟨hd, hb₁, hb₂⟩
    simp [prismLongitudinalDensity, hd, hb₁, hb₂]

/-- Equality in the actual GL prism decomposition forces each of the two
nonnegative defect integrals to vanish. The slice gap integrability needed
for the zero-integral criterion is proved in the main theorem below. -/
theorem prism_equality_defect_integrals_zero
    (D : Set PrismPlane) (T : ℝ) (hT : 0 < T)
    (κ h m₂ : ℝ) (ψ d₁ d₂ d₃ : PrismPoint → ℂ) (b₁ b₂ b₃ : PrismPoint → ℝ)
    (hp : Integrable (prismPlanarDensity κ h ψ d₁ d₂ b₃) (prismVolume D T))
    (hl : Integrable (prismLongitudinalDensity κ d₃ b₁ b₂) (prismVolume D T))
    (hslice : ∀ᵐ z ∂(prismHeightVolume T),
      m₂ ≤ prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z)
    (heq : prismEnergy D T (prismTotalDensity κ h ψ d₁ d₂ d₃ b₁ b₂ b₃) = T * m₂) :
    (∫ z, (prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z - m₂)
      ∂(prismHeightVolume T)) = 0 ∧
    prismEnergy D T (prismLongitudinalDensity κ d₃ b₁ b₂) = 0 := by
  obtain ⟨hdecomp, hl_nonneg⟩ :=
    prism_energy_decomposition_gl D T hT κ h m₂ ψ d₁ d₂ d₃ b₁ b₂ b₃ hp hl
  have hs_nonneg : 0 ≤
      ∫ z, (prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z - m₂)
        ∂(prismHeightVolume T) := by
    apply integral_nonneg_of_ae
    filter_upwards [hslice] with z hz
    exact sub_nonneg.mpr hz
  rw [heq, sub_self] at hdecomp
  constructor
  · linarith only [hdecomp, hs_nonneg, hl_nonneg]
  · linarith only [hdecomp, hs_nonneg, hl_nonneg]

/-- The nonnegative, integrable longitudinal density has zero integral only
if each component is zero almost everywhere. This proof needs no separate
integrability of the component squares and no gauge hypotheses. -/
theorem prism_longitudinal_components_ae_zero
    (D : Set PrismPlane) (T κ : ℝ) (hκ : 0 < κ)
    (d₃ : PrismPoint → ℂ) (b₁ b₂ : PrismPoint → ℝ)
    (hl : Integrable (prismLongitudinalDensity κ d₃ b₁ b₂) (prismVolume D T))
    (hz : prismEnergy D T (prismLongitudinalDensity κ d₃ b₁ b₂) = 0) :
    ∀ᵐ x ∂(prismVolume D T), d₃ x = 0 ∧ b₁ x = 0 ∧ b₂ x = 0 := by
  have hn : 0 ≤ᵐ[prismVolume D T] prismLongitudinalDensity κ d₃ b₁ b₂ :=
    Filter.Eventually.of_forall (prism_longitudinal_density_nonneg κ d₃ b₁ b₂)
  have hzero : prismLongitudinalDensity κ d₃ b₁ b₂ =ᵐ[prismVolume D T] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hl).mp hz
  filter_upwards [hzero] with x hx
  exact (prism_longitudinal_density_eq_zero_iff κ hκ d₃ b₁ b₂ x).mp hx

/-- Main equality-defects result of (10.2), using the actual GL densities.
The conclusion separates all four a.e. statements and makes no claim about
admissibility of the slice fields as Sobolev configurations. -/
theorem prism_equality_defects
    (D : Set PrismPlane) (T : ℝ) (hT : 0 < T)
    (κ h m₂ : ℝ) (hκ : 0 < κ)
    (ψ d₁ d₂ d₃ : PrismPoint → ℂ) (b₁ b₂ b₃ : PrismPoint → ℝ)
    (hp : Integrable (prismPlanarDensity κ h ψ d₁ d₂ b₃) (prismVolume D T))
    (hl : Integrable (prismLongitudinalDensity κ d₃ b₁ b₂) (prismVolume D T))
    (hslice : ∀ᵐ z ∂(prismHeightVolume T),
      m₂ ≤ prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z)
    (heq : prismEnergy D T (prismTotalDensity κ h ψ d₁ d₂ d₃ b₁ b₂ b₃) = T * m₂) :
    (∀ᵐ z ∂(prismHeightVolume T),
      prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z = m₂) ∧
    (∀ᵐ x ∂(prismVolume D T), d₃ x = 0) ∧
    (∀ᵐ x ∂(prismVolume D T), b₁ x = 0) ∧
    (∀ᵐ x ∂(prismVolume D T), b₂ x = 0) := by
  obtain ⟨hs_zero, hl_zero⟩ :=
    prism_equality_defect_integrals_zero D T hT κ h m₂ ψ d₁ d₂ d₃ b₁ b₂ b₃
      hp hl hslice heq
  letI : IsFiniteMeasure (prismHeightVolume T) := prismHeightVolume_finite T
  obtain ⟨_, hs_int, _⟩ := prism_slice_fubini D T
    (prismPlanarDensity κ h ψ d₁ d₂ b₃) hp
  have hc : Integrable (fun _ : ℝ => m₂) (prismHeightVolume T) := integrable_const m₂
  have hgap_int : Integrable
      (fun z => prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z - m₂)
      (prismHeightVolume T) := hs_int.sub hc
  have hgap_nonneg : 0 ≤ᵐ[prismHeightVolume T]
      (fun z => prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z - m₂) := by
    filter_upwards [hslice] with z hz
    exact sub_nonneg.mpr hz
  have hgap_zero :
      (fun z => prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z - m₂)
        =ᵐ[prismHeightVolume T] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nonneg hgap_int).mp hs_zero
  have hslice_eq : ∀ᵐ z ∂(prismHeightVolume T),
      prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z = m₂ := by
    filter_upwards [hgap_zero] with z hz
    exact sub_eq_zero.mp hz
  have hcomponents :=
    prism_longitudinal_components_ae_zero D T κ hκ d₃ b₁ b₂ hl hl_zero
  exact ⟨hslice_eq, hcomponents.mono (fun _ hx => hx.1),
    hcomponents.mono (fun _ hx => hx.2.1), hcomponents.mono (fun _ hx => hx.2.2)⟩

/-- The conclusion on the geometric prism with ambient restricted Lebesgue
volume, rather than merely a separately named product measure. -/
theorem prism_equality_defects_restrict
    (D : Set PrismPlane) (T : ℝ) (hT : 0 < T)
    (κ h m₂ : ℝ) (hκ : 0 < κ)
    (ψ d₁ d₂ d₃ : PrismPoint → ℂ) (b₁ b₂ b₃ : PrismPoint → ℝ)
    (hp : Integrable (prismPlanarDensity κ h ψ d₁ d₂ b₃) (prismVolume D T))
    (hl : Integrable (prismLongitudinalDensity κ d₃ b₁ b₂) (prismVolume D T))
    (hslice : ∀ᵐ z ∂(prismHeightVolume T),
      m₂ ≤ prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z)
    (heq : prismEnergy D T (prismTotalDensity κ h ψ d₁ d₂ d₃ b₁ b₂ b₃) = T * m₂) :
    (∀ᵐ z ∂(prismHeightVolume T),
      prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z = m₂) ∧
    (∀ᵐ x ∂((volume : Measure PrismPoint).restrict (D ×ˢ Ioo (0 : ℝ) T)), d₃ x = 0) ∧
    (∀ᵐ x ∂((volume : Measure PrismPoint).restrict (D ×ˢ Ioo (0 : ℝ) T)), b₁ x = 0) ∧
    (∀ᵐ x ∂((volume : Measure PrismPoint).restrict (D ×ˢ Ioo (0 : ℝ) T)), b₂ x = 0) := by
  rw [← prismVolume_eq_restrict D T]
  exact prism_equality_defects D T hT κ h m₂ hκ ψ d₁ d₂ d₃ b₁ b₂ b₃ hp hl hslice heq

end Abrikosov

#print axioms Abrikosov.prism_energy_decomposition_gl
#print axioms Abrikosov.prism_slice_fubini
#print axioms MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
#print axioms Abrikosov.prism_longitudinal_density_eq_zero_iff
#print axioms Abrikosov.prism_equality_defect_integrals_zero
#print axioms Abrikosov.prism_longitudinal_components_ae_zero
#print axioms Abrikosov.prism_equality_defects
#print axioms Abrikosov.prism_equality_defects_restrict
