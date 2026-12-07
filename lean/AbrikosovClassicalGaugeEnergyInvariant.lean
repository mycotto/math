import AbrikosovClassicalGaugeCurlInvariance
import AbrikosovClassicalPlanarEnergyPullback

/-!
# Classical gauge invariance of the full planar Ginzburg–Landau energy

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Use the original `classicalPlanarAnisotropicEnergyDensity`, not a new
energy definition. The scalar field is complex-valued, the potential is
real Euclidean-vector-valued, and the existing gradient and curl use
actual real Frechet derivatives. The gauge maps are exactly the imported
`planarGaugeField` and `planarGaugePotential`:

  ψ ↦ exp(iχ) ψ,   A ↦ A + ∇χ.

The kinetic and curl identities are reused from the preceding modules.
The GL potential depends only on the modulus of ψ, which is unchanged.
The coefficients K, κ and h are unchanged; no positivity of K or κ is
needed for this identity. At the point under consideration χ is C^2,
and ψ and A are differentiable. The set-integral results require these
local conditions only almost everywhere for the restricted volume
measure; integrability of the original total density transfers to the
transformed one. Neither Sobolev nor weak derivative statements are made.

Source candidate: not kernel-compiled in the delivery environment.
-/

open MeasureTheory

noncomputable section

namespace Abrikosov

/-- A real gauge changes the scalar field by a unit complex phase. -/
theorem classical_gauge_field_norm
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ) (x : PullbackPlane) :
    ‖planarGaugeField χ ψ x‖ = ‖ψ x‖ := by
  simp only [planarGaugeField, norm_mul, classical_gauge_phase_norm, one_mul]

/-- The actual GL potential -|ψ|² + |ψ|⁴/2 is unchanged.
No differentiability is required for the potential alone. -/
theorem classical_gauge_gl_potential_density
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ) (x : PullbackPlane) :
    classicalPlanarGLPotential (planarGaugeField χ ψ) x =
      classicalPlanarGLPotential ψ x := by
  unfold classicalPlanarGLPotential
  rw [classical_gauge_field_norm χ ψ x]

/-- The actual unweighted magnetic density (curl A - h)^2 is unchanged,
by the classical curl invariance theorem. -/
theorem classical_gauge_magnetic_density
    (χ : PullbackPlane → ℝ) (A : PullbackPlane → PullbackPlane)
    (h : ℝ) (x : PullbackPlane)
    (hχ : ContDiffAt ℝ 2 χ x) (hA : DifferentiableAt ℝ A x) :
    classicalPlanarMagneticDensity (planarGaugePotential χ A) h x =
      classicalPlanarMagneticDensity A h x := by
  unfold classicalPlanarMagneticDensity
  rw [classical_gauge_curl_invariance χ A x hχ hA]

/-- Invariance of the existing full three-term anisotropic energy density,
with the actual kinetic, GL potential and weighted magnetic terms.
The C^2 hypothesis on χ supplies its first derivative and the curl theorem
supplies the vanishing contribution from the second derivative. -/
theorem classical_gauge_energy_density_invariant
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hχ : ContDiffAt ℝ 2 χ x) (hψ : DifferentiableAt ℝ ψ x)
    (hA : DifferentiableAt ℝ A x) :
    classicalPlanarAnisotropicEnergyDensity K κ h
        (planarGaugeField χ ψ) (planarGaugePotential χ A) x =
      classicalPlanarAnisotropicEnergyDensity K κ h ψ A x := by
  have hχdiff : DifferentiableAt ℝ χ x := hχ.differentiableAt (by norm_num)
  unfold classicalPlanarAnisotropicEnergyDensity
  rw [classical_gauge_anisotropic_kinetic_density K χ ψ A x hχdiff hψ,
    classical_gauge_gl_potential_density χ ψ x,
    classical_gauge_magnetic_density χ A h x hχ hA]

/-- Almost-everywhere equality on the actual restricted Lebesgue measure.
The three regularity hypotheses can each hold on their own conull set.
This uses classical derivatives at the relevant points, not weak derivatives. -/
theorem classical_gauge_energy_density_ae_restrict
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (Ω : Set PullbackPlane)
    (hχ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), ContDiffAt ℝ 2 χ x)
    (hψ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ ψ x)
    (hA : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ A x) :
    classicalPlanarAnisotropicEnergyDensity K κ h
        (planarGaugeField χ ψ) (planarGaugePotential χ A)
      =ᵐ[(volume : Measure PullbackPlane).restrict Ω]
        classicalPlanarAnisotropicEnergyDensity K κ h ψ A := by
  filter_upwards [hχ, hψ, hA] with x hxχ hxψ hxA
  exact classical_gauge_energy_density_invariant K κ h χ ψ A x hxχ hxψ hxA

/-- IntegrableOn is equivalent for the original and gauge-transformed
actual total densities. This follows from their a.e. equality. -/
theorem classical_gauge_energy_integrableOn_iff
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (Ω : Set PullbackPlane)
    (hχ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), ContDiffAt ℝ 2 χ x)
    (hψ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ ψ x)
    (hA : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ A x) :
    IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h
        (planarGaugeField χ ψ) (planarGaugePotential χ A)) Ω
        (volume : Measure PullbackPlane) ↔
      IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h ψ A) Ω
        (volume : Measure PullbackPlane) := by
  exact integrable_congr
    (classical_gauge_energy_density_ae_restrict K κ h χ ψ A Ω hχ hψ hA)

/-- Equality of the genuine real Bochner set integrals. Mathlib's Bochner
integral respects a.e. equality even without an integrability premise;
the next theorem states the finite-energy version explicitly. -/
theorem classical_gauge_energy_setIntegral
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (Ω : Set PullbackPlane)
    (hχ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), ContDiffAt ℝ 2 χ x)
    (hψ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ ψ x)
    (hA : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ A x) :
    (∫ x in Ω, classicalPlanarAnisotropicEnergyDensity K κ h
      (planarGaugeField χ ψ) (planarGaugePotential χ A) x
        ∂(volume : Measure PullbackPlane)) =
      (∫ x in Ω, classicalPlanarAnisotropicEnergyDensity K κ h ψ A x
        ∂(volume : Measure PullbackPlane)) := by
  exact integral_congr_ae
    (classical_gauge_energy_density_ae_restrict K κ h χ ψ A Ω hχ hψ hA)

/-- Finite-energy interface: explicit original IntegrableOn assumption,
transformed IntegrableOn conclusion, and equality of total energies.
No new regularity of the transformed fields is assumed. -/
theorem classical_gauge_energy_setIntegral_with_integrability
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (χ : PullbackPlane → ℝ) (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (Ω : Set PullbackPlane)
    (hχ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), ContDiffAt ℝ 2 χ x)
    (hψ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ ψ x)
    (hA : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω), DifferentiableAt ℝ A x)
    (hE : IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h ψ A) Ω
      (volume : Measure PullbackPlane)) :
    IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h
        (planarGaugeField χ ψ) (planarGaugePotential χ A)) Ω
        (volume : Measure PullbackPlane) ∧
      (∫ x in Ω, classicalPlanarAnisotropicEnergyDensity K κ h
        (planarGaugeField χ ψ) (planarGaugePotential χ A) x
          ∂(volume : Measure PullbackPlane)) =
        (∫ x in Ω, classicalPlanarAnisotropicEnergyDensity K κ h ψ A x
          ∂(volume : Measure PullbackPlane)) := by
  exact ⟨(classical_gauge_energy_integrableOn_iff K κ h χ ψ A Ω hχ hψ hA).2 hE,
    classical_gauge_energy_setIntegral K κ h χ ψ A Ω hχ hψ hA⟩

end Abrikosov

#print axioms Abrikosov.classicalPlanarAnisotropicEnergyDensity
#print axioms Abrikosov.classical_gauge_anisotropic_kinetic_density
#print axioms Abrikosov.classical_gauge_curl_invariance
#print axioms Abrikosov.classical_gauge_field_norm
#print axioms Abrikosov.classical_gauge_gl_potential_density
#print axioms Abrikosov.classical_gauge_magnetic_density
#print axioms Abrikosov.classical_gauge_energy_density_invariant
#print axioms Abrikosov.classical_gauge_energy_density_ae_restrict
#print axioms Abrikosov.classical_gauge_energy_integrableOn_iff
#print axioms Abrikosov.classical_gauge_energy_setIntegral
#print axioms Abrikosov.classical_gauge_energy_setIntegral_with_integrability
