import AbrikosovClassicalGaugeAction

/-!
# Classical planar gauge transport of admissible families and minimizers

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Reuse the actual configuration space, gauge equivalence, energy and
minimizer predicate from the imported modules. The new admissibility
predicate records precisely the a.e. classical differentiability and
integrability hypotheses of the imported gauge-energy theorem, on the
restricted Lebesgue measure. It is not an independently assumed action law.

The image family is literally `(classicalPlanarGaugeEquiv χ) '' C`.
No gauge-closedness of C, no existence of a minimum, no lower bound and
no Sobolev regularity are assumed. Equality of the energy value sets
also yields equality of their `sInf`; for nonempty bounded-below sets
this is the usual real infimum. No attainment claim follows from it.

Source candidate: not kernel-compiled in the delivery environment.
-/

open MeasureTheory Set

noncomputable section

namespace Abrikosov

/-- Exactly the regularity and finite-energy hypotheses used in the
    imported classical gauge-energy theorem. All a.e. statements use
    the restriction of the actual planar Lebesgue measure. -/
def classicalPlanarGaugeAdmissible
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ) (Ω : Set PullbackPlane)
    (u : ClassicalPlanarConfiguration) : Prop :=
  (∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω),
    DifferentiableAt ℝ u.1 x) ∧
  (∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω),
    DifferentiableAt ℝ u.2 x) ∧
  IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h u.1 u.2)
    Ω (volume : Measure PullbackPlane)

/-- Membership in the actual image is reflected by the actual bijection. -/
theorem classical_planar_gauge_image_mem_iff
    (χ : ClassicalPlanarC2Gauge) (C : Set ClassicalPlanarConfiguration)
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarGaugeEquiv χ u ∈ (classicalPlanarGaugeEquiv χ) '' C ↔ u ∈ C := by
  constructor
  · rintro ⟨v, hv, heq⟩
    have hvu : v = u := (classicalPlanarGaugeEquiv χ).injective heq
    exact hvu ▸ hv
  · intro hu
    exact ⟨u, hu, rfl⟩

section Configuration

variable (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
variable (Ω : Set PullbackPlane) (χ : ClassicalPlanarC2Gauge)

/-- Transport admissibility rather than requiring it of the image.
    The scalar field uses the proved exponential-product derivative;
    the potential uses differentiability of the actual real gradient
    of a C² gauge. Integrability follows from gauge energy invariance. -/
theorem classical_planar_gauge_admissible_transport
    (u : ClassicalPlanarConfiguration)
    (hu : classicalPlanarGaugeAdmissible K κ h Ω u) :
    classicalPlanarGaugeAdmissible K κ h Ω (classicalPlanarGaugeEquiv χ u) := by
  rcases hu with ⟨hψ, hA, hE⟩
  refine ⟨?_, ?_, (classical_planar_gauge_equiv_energy K κ h Ω χ u hψ hA hE).1⟩
  · filter_upwards [hψ] with x hx
    change DifferentiableAt ℝ (planarGaugeField χ.val u.1) x
    exact (classical_gauge_field_hasFDerivAt χ.val u.1 x
      (classical_planar_c2_gauge_differentiable χ x) hx).differentiableAt
  · filter_upwards [hA] with x hx
    change DifferentiableAt ℝ (planarGaugePotential χ.val u.2) x
    have hgrad : DifferentiableAt ℝ (planarRealGradient χ.val) x :=
      (classical_real_gradient_hasFDerivAt χ.val x
        (classical_planar_c2_gauge_contDiff χ).contDiffAt).differentiableAt
    unfold planarGaugePotential
    exact hx.add hgrad

/-- Admissibility is also reflected, by applying the preceding theorem
    to the actual negative-gauge inverse. -/
theorem classical_planar_gauge_admissible_iff
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarGaugeAdmissible K κ h Ω (classicalPlanarGaugeEquiv χ u) ↔
      classicalPlanarGaugeAdmissible K κ h Ω u := by
  constructor
  · intro hw
    have hback := classical_planar_gauge_admissible_transport K κ h Ω (-χ)
      (classicalPlanarGaugeEquiv χ u) hw
    rw [← classical_planar_gauge_equiv_symm χ,
      Equiv.symm_apply_apply] at hback
    exact hback
  · exact classical_planar_gauge_admissible_transport K κ h Ω χ u

/-- Apply the imported actual energy theorem with no new energy premise. -/
theorem classical_planar_gauge_admissible_energy_eq
    (u : ClassicalPlanarConfiguration)
    (hu : classicalPlanarGaugeAdmissible K κ h Ω u) :
    classicalPlanarConfigurationEnergy K κ h Ω (classicalPlanarGaugeEquiv χ u) =
      classicalPlanarConfigurationEnergy K κ h Ω u := by
  rcases hu with ⟨hψ, hA, hE⟩
  exact (classical_planar_gauge_equiv_energy K κ h Ω χ u hψ hA hE).2

end Configuration

section Families

variable (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
variable (Ω : Set PullbackPlane) (χ : ClassicalPlanarC2Gauge)
variable (C : Set ClassicalPlanarConfiguration)
variable (hC : ∀ u ∈ C, classicalPlanarGaugeAdmissible K κ h Ω u)

include hC

/-- The actual image family is admissible; no invariance of C is needed. -/
theorem classical_planar_gauge_image_admissible :
    ∀ w ∈ (classicalPlanarGaugeEquiv χ) '' C,
      classicalPlanarGaugeAdmissible K κ h Ω w := by
  rintro w ⟨u, hu, rfl⟩
  exact classical_planar_gauge_admissible_transport K κ h Ω χ u (hC u hu)

/-- Energy order is both preserved and reflected within the family. -/
theorem classical_planar_gauge_energy_le_iff
    (u v : ClassicalPlanarConfiguration) (hu : u ∈ C) (hv : v ∈ C) :
    classicalPlanarConfigurationEnergy K κ h Ω u ≤
      classicalPlanarConfigurationEnergy K κ h Ω v ↔
    classicalPlanarConfigurationEnergy K κ h Ω (classicalPlanarGaugeEquiv χ u) ≤
      classicalPlanarConfigurationEnergy K κ h Ω (classicalPlanarGaugeEquiv χ v) := by
  rw [classical_planar_gauge_admissible_energy_eq K κ h Ω χ u (hC u hu),
    classical_planar_gauge_admissible_energy_eq K κ h Ω χ v (hC v hv)]

/-- Minimizer membership is equivalent, even for inputs outside C. -/
theorem classical_planar_gauge_minimizer_iff
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarMinimizer C (classicalPlanarConfigurationEnergy K κ h Ω) u ↔
      classicalPlanarMinimizer ((classicalPlanarGaugeEquiv χ) '' C)
        (classicalPlanarConfigurationEnergy K κ h Ω) (classicalPlanarGaugeEquiv χ u) := by
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro w ⟨v, hv, rfl⟩
    exact (classical_planar_gauge_energy_le_iff K κ h Ω χ C hC u v hu hv).mp
      (hmin v hv)
  · rintro ⟨hw, hmin⟩
    have hu : u ∈ C := (classical_planar_gauge_image_mem_iff χ C u).mp hw
    refine ⟨hu, ?_⟩
    intro v hv
    exact (classical_planar_gauge_energy_le_iff K κ h Ω χ C hC u v hu hv).mpr
      (hmin (classicalPlanarGaugeEquiv χ v) ⟨v, hv, rfl⟩)

/-- Exact equality of the image of the minimizer set with the minimizer
    set of the image family (not an inclusion or a chosen representative). -/
theorem classical_planar_gauge_minimizers_image :
    (classicalPlanarGaugeEquiv χ) ''
      {u | classicalPlanarMinimizer C (classicalPlanarConfigurationEnergy K κ h Ω) u} =
    {w | classicalPlanarMinimizer ((classicalPlanarGaugeEquiv χ) '' C)
      (classicalPlanarConfigurationEnergy K κ h Ω) w} := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (classical_planar_gauge_minimizer_iff K κ h Ω χ C hC u).mp hu
  · intro hw
    change classicalPlanarMinimizer ((classicalPlanarGaugeEquiv χ) '' C)
      (classicalPlanarConfigurationEnergy K κ h Ω) w at hw
    obtain ⟨u, hu, rfl⟩ := hw.1
    exact ⟨u, (classical_planar_gauge_minimizer_iff K κ h Ω χ C hC u).mpr hw, rfl⟩

/-- The same correspondence expressed using the genuine inverse. -/
theorem classical_planar_gauge_minimizer_inverse_iff
    (w : ClassicalPlanarConfiguration) :
    classicalPlanarMinimizer ((classicalPlanarGaugeEquiv χ) '' C)
      (classicalPlanarConfigurationEnergy K κ h Ω) w ↔
    classicalPlanarMinimizer C (classicalPlanarConfigurationEnergy K κ h Ω)
      ((classicalPlanarGaugeEquiv χ).symm w) := by
  have heq := classical_planar_gauge_minimizer_iff K κ h Ω χ C hC
    ((classicalPlanarGaugeEquiv χ).symm w)
  rw [Equiv.apply_symm_apply] at heq
  exact heq.symm

/-- Minimum attainment is equivalent; it need not hold for either family. -/
theorem classical_planar_gauge_minimizer_exists_iff :
    (∃ u, classicalPlanarMinimizer C (classicalPlanarConfigurationEnergy K κ h Ω) u) ↔
    ∃ w, classicalPlanarMinimizer ((classicalPlanarGaugeEquiv χ) '' C)
      (classicalPlanarConfigurationEnergy K κ h Ω) w := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨classicalPlanarGaugeEquiv χ u,
      (classical_planar_gauge_minimizer_iff K κ h Ω χ C hC u).mp hu⟩
  · rintro ⟨w, hw⟩
    exact ⟨(classicalPlanarGaugeEquiv χ).symm w,
      (classical_planar_gauge_minimizer_inverse_iff K κ h Ω χ C hC w).mp hw⟩

/-- Equality of the actual real energy value sets, including all
    nonminimizing configurations. -/
theorem classical_planar_gauge_energy_values_eq :
    classicalPlanarConfigurationEnergy K κ h Ω '' ((classicalPlanarGaugeEquiv χ) '' C) =
      classicalPlanarConfigurationEnergy K κ h Ω '' C := by
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, hu,
      (classical_planar_gauge_admissible_energy_eq K κ h Ω χ u (hC u hu)).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨classicalPlanarGaugeEquiv χ u, ⟨u, hu, rfl⟩,
      classical_planar_gauge_admissible_energy_eq K κ h Ω χ u (hC u hu)⟩

/-- The actual real `sInf` is equal by equality of the energy value sets.
    In particular this gives equality of variational infima whenever the
    energy value set is nonempty and bounded below; no such condition is
    needed for equality of `sInf` itself. -/
theorem classical_planar_gauge_energy_infimum_eq :
    sInf (classicalPlanarConfigurationEnergy K κ h Ω ''
      ((classicalPlanarGaugeEquiv χ) '' C)) =
    sInf (classicalPlanarConfigurationEnergy K κ h Ω '' C) := by
  rw [classical_planar_gauge_energy_values_eq K κ h Ω χ C hC]

end Families

end Abrikosov

#print axioms Abrikosov.classicalPlanarGaugeEquiv
#print axioms Abrikosov.classical_planar_gauge_equiv_energy
#print axioms Abrikosov.classicalPlanarGaugeAdmissible
#print axioms Abrikosov.classical_planar_gauge_image_mem_iff
#print axioms Abrikosov.classical_planar_gauge_admissible_transport
#print axioms Abrikosov.classical_planar_gauge_admissible_iff
#print axioms Abrikosov.classical_planar_gauge_admissible_energy_eq
#print axioms Abrikosov.classical_planar_gauge_image_admissible
#print axioms Abrikosov.classical_planar_gauge_energy_le_iff
#print axioms Abrikosov.classical_planar_gauge_minimizer_iff
#print axioms Abrikosov.classical_planar_gauge_minimizers_image
#print axioms Abrikosov.classical_planar_gauge_minimizer_inverse_iff
#print axioms Abrikosov.classical_planar_gauge_minimizer_exists_iff
#print axioms Abrikosov.classical_planar_gauge_energy_values_eq
#print axioms Abrikosov.classical_planar_gauge_energy_infimum_eq
