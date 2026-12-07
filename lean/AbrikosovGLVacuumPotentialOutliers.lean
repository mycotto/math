import AbrikosovGLVacuumPotentialIntegral

/-!
# Abrikosov: measure of radial outliers from the vacuum potential excess

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported local modules first. The original complex GL potential and
its integrated radial-gap estimate are reused without redefining either.
Only the region is assumed to have finite measure. The field is measurable,
and both the potential and the squared radial deviation are integrable on
that region. No estimate for gradient energy or local coercivity is claimed.
Validation: source review only; compilation and kernel audit not run here.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace AbrikosovQuarticPotential

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}

/-- The measurable radial outlier set has real measure, and also actual
extended nonnegative measure, bounded by twice the integrated vacuum
potential excess divided by the square of the positive threshold.

The outlier set includes points with deviation exactly equal to `δ`.
All integrability assumptions concern the original region, and no
nonemptiness or positive-measure assumption is imposed. -/
theorem glPotential_vacuum_outliers_measure (ψ : X → ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hs : MeasurableSet s) (hψ : Measurable ψ)
    (hfin : μ s ≠ ∞)
    (hV : IntegrableOn (fun x => glPotential (ψ x)) s μ)
    (hRad : IntegrableOn (fun x => (‖ψ x‖ - 1) ^ 2) s μ) :
    let T : Set X := s ∩ {x | δ ≤ |‖ψ x‖ - 1|}
    let E : ℝ := (∫ x in s, glPotential (ψ x) ∂μ) + μ.real s / 2
    MeasurableSet T ∧
      μ.real T ≤ (2 / δ ^ 2) * E ∧
      μ T ≤ ENNReal.ofReal ((2 / δ ^ 2) * E) := by
  let T : Set X := s ∩ {x | δ ≤ |‖ψ x‖ - 1|}
  let E : ℝ := (∫ x in s, glPotential (ψ x) ∂μ) + μ.real s / 2
  change MeasurableSet T ∧ μ.real T ≤ (2 / δ ^ 2) * E ∧
    μ T ≤ ENNReal.ofReal ((2 / δ ^ 2) * E)

  -- The true outlier set is measurable, and is contained in the region.
  have hmeas : Measurable (fun x => |‖ψ x‖ - 1|) :=
    (hψ.norm.sub measurable_const).abs
  have hTmeas : MeasurableSet T := hs.inter (measurableSet_le measurable_const hmeas)
  have hsub : T ⊆ s := Set.inter_subset_left
  have hTfin : μ T ≠ ∞ :=
    ne_of_lt ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr hfin))
  letI : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr hTfin

  -- Restrict the integrable squared radial deviation to the outliers.
  have hRadT : IntegrableOn (fun x => (‖ψ x‖ - 1) ^ 2) T μ :=
    hRad.mono_set hsub
  have hc : IntegrableOn (fun _ : X => δ ^ 2) T μ := integrable_const _
  have hpoint : ∀ x ∈ T, δ ^ 2 ≤ (‖ψ x‖ - 1) ^ 2 := by
    intro x hx
    have hx' : δ ≤ |‖ψ x‖ - 1| := hx.2
    have hsq : δ ^ 2 ≤ |‖ψ x‖ - 1| ^ 2 :=
      (sq_le_sq₀ hδ.le (abs_nonneg _)).2 hx'
    simpa only [sq_abs] using hsq

  -- Integrate the constant threshold squared on T, then enlarge to s.
  have hmass : μ.real T * δ ^ 2 ≤ (∫ x in T, (‖ψ x‖ - 1) ^ 2 ∂μ) := by
    have hm : (∫ _ in T, δ ^ 2 ∂μ) ≤
        (∫ x in T, (‖ψ x‖ - 1) ^ 2 ∂μ) :=
      setIntegral_mono_on hc hRadT hTmeas hpoint
    rw [setIntegral_const, smul_eq_mul] at hm
    exact hm
  have hmono : (∫ x in T, (‖ψ x‖ - 1) ^ 2 ∂μ) ≤
      (∫ x in s, (‖ψ x‖ - 1) ^ 2 ∂μ) :=
    integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (ae_of_all _ (fun x => sq_nonneg (‖ψ x‖ - 1))) hRad

  -- Use the already proved integrated vacuum-gap inequality on s.
  have hgap : (∫ x in s, (‖ψ x‖ - 1) ^ 2 ∂μ) / 2 ≤ E :=
    glPotential_vacuum_set_integral_gap_ge_norm ψ hfin hV hRad
  have hprod : μ.real T * δ ^ 2 ≤ 2 * E := by
    linarith only [hmass, hmono, hgap]
  have hδsq : 0 < δ ^ 2 := pow_pos hδ 2
  have hreal : μ.real T ≤ (2 / δ ^ 2) * E := by
    calc
      μ.real T ≤ (2 * E) / δ ^ 2 := (le_div_iff₀ hδsq).2 hprod
      _ = (2 / δ ^ 2) * E := by ring

  -- The ENNReal conversion uses finiteness of T explicitly. In particular,
  -- no infinite measure is discarded by applying ENNReal.toReal.
  have hback : ENNReal.ofReal (μ.real T) = μ T := by
    simp only [measureReal_def, ENNReal.ofReal_toReal hTfin]
  refine ⟨hTmeas, hreal, ?_⟩
  calc
    μ T = ENNReal.ofReal (μ.real T) := hback.symm
    _ ≤ ENNReal.ofReal ((2 / δ ^ 2) * E) := ENNReal.ofReal_le_ofReal hreal

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.glPotential_vacuum_set_integral_gap_ge_norm
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_outliers_measure
