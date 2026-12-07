import AbrikosovGLVacuumPotentialGap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Abrikosov: integrated vacuum potential gap on a finite-measure region

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported local modules first. The actual complex potential and
its pointwise vacuum gap and equality criterion are imported unchanged.
The set integral is the real Bochner integral against `μ.restrict s`.
The finite-measure assumption concerns only the region, not all of X.
No gradient-energy or local coercivity conclusion is asserted.
Validation: source review only; Lean compilation and kernel audit not run.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace AbrikosovQuarticPotential

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}

/-- Integrating the constant vacuum shift over the actual region.
This helper supplies the integrability and integral identity used below. -/
private theorem vacuum_gap_set_integral_data (ψ : X → ℂ)
    (hfin : μ s ≠ ∞)
    (hV : IntegrableOn (fun x => glPotential (ψ x)) s μ) :
    IntegrableOn (fun x => glPotential (ψ x) + 1 / 2) s μ ∧
      (∫ x in s, glPotential (ψ x) + 1 / 2 ∂μ) =
        (∫ x in s, glPotential (ψ x) ∂μ) + μ.real s / 2 := by
  letI : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin
  have hV' : Integrable (fun x => glPotential (ψ x)) (μ.restrict s) := hV
  have hc : Integrable (fun _ : X => (1 / 2 : ℝ)) (μ.restrict s) :=
    integrable_const _
  constructor
  · change Integrable ((fun x : X => glPotential (ψ x)) +
      (fun _ : X => (1 / 2 : ℝ))) (μ.restrict s)
    exact hV'.add hc
  · rw [integral_add hV' hc, setIntegral_const, smul_eq_mul] <;> ring

/-- The actual vacuum potential excess controls half the integral of the
squared radial distance to the unit circle. Both integrability assumptions
are explicit and local to the region. No finite total measure is needed. -/
theorem glPotential_vacuum_set_integral_gap_ge_norm (ψ : X → ℂ)
    (hfin : μ s ≠ ∞)
    (hV : IntegrableOn (fun x => glPotential (ψ x)) s μ)
    (hRad : IntegrableOn (fun x => (‖ψ x‖ - 1) ^ 2) s μ) :
    (∫ x in s, (‖ψ x‖ - 1) ^ 2 ∂μ) / 2 ≤
      (∫ x in s, glPotential (ψ x) ∂μ) + μ.real s / 2 := by
  obtain ⟨hg, hgi⟩ := vacuum_gap_set_integral_data ψ hfin hV
  have hr : Integrable (fun x => (‖ψ x‖ - 1) ^ 2) (μ.restrict s) := hRad
  have hmono : (∫ x in s, (‖ψ x‖ - 1) ^ 2 / 2 ∂μ) ≤
      (∫ x in s, glPotential (ψ x) + 1 / 2 ∂μ) :=
    integral_mono (hr.div_const 2) hg
      (fun x => glPotential_vacuum_gap_ge_norm (ψ x))
  rw [integral_div, hgi] at hmono
  exact hmono

/-- Equality at the integrated vacuum minimum holds exactly when the
actual complex modulus is one almost everywhere in the restricted measure.
Only the potential needs to be integrable for this equivalence. It includes
null regions, for which the almost-everywhere condition is vacuous. -/
theorem glPotential_vacuum_set_integral_eq_iff (ψ : X → ℂ)
    (hfin : μ s ≠ ∞)
    (hV : IntegrableOn (fun x => glPotential (ψ x)) s μ) :
    (∫ x in s, glPotential (ψ x) ∂μ) = -(μ.real s / 2) ↔
      ∀ᵐ x ∂(μ.restrict s), ‖ψ x‖ = 1 := by
  obtain ⟨hg, hgi⟩ := vacuum_gap_set_integral_data ψ hfin hV
  let g : X → ℝ := fun x => glPotential (ψ x) + 1 / 2
  have hg' : Integrable g (μ.restrict s) := hg
  have hgn : 0 ≤ g := by
    intro x
    change 0 ≤ glPotential (ψ x) + 1 / 2
    linarith only [glPotential_vacuum_lower (ψ x)]
  have hzero : (∫ x in s, g x ∂μ) = 0 ↔ g =ᵐ[μ.restrict s] 0 :=
    integral_eq_zero_iff_of_nonneg hgn hg'
  have hval : (∫ x in s, g x ∂μ) =
      (∫ x in s, glPotential (ψ x) ∂μ) + μ.real s / 2 := hgi
  constructor
  · intro heq
    have hi0 : (∫ x in s, g x ∂μ) = 0 := by
      rw [hval, heq] <;> ring
    have hae := hzero.mp hi0
    filter_upwards [hae] with x hx
    change glPotential (ψ x) + 1 / 2 = 0 at hx
    apply (glPotential_vacuum_eq_iff (ψ x)).mp
    linarith only [hx]
  · intro hae
    have hge : g =ᵐ[μ.restrict s] 0 := by
      filter_upwards [hae] with x hx
      change glPotential (ψ x) + 1 / 2 = 0
      have hp := (glPotential_vacuum_eq_iff (ψ x)).mpr hx
      linarith only [hp]
    have hi0 := hzero.mpr hge
    rw [hval] at hi0
    linarith only [hi0]

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.glPotential_vacuum_gap_ge_norm
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_eq_iff
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_set_integral_gap_ge_norm
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_set_integral_eq_iff
