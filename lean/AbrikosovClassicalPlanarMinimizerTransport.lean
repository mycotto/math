import AbrikosovClassicalPlanarEnergyPullback
import AbrikosovInverseCurlPullback

/-!
# Transport of classical planar minimizers by the actual linear pullback

Abrikosov v2, Theorem 12.1: classical configuration-family transport only.
Target Lean: 4.33.1.
Target Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474.

A configuration is an actual pair of fields (ψ : ℝ² → ℂ, A : ℝ² → ℝ²),
with the real Euclidean plane of the prerequisite modules. The family C
is arbitrary, subject to the precise differentiability and integrability
hypotheses of classical_planar_energy_pullback for every member. The target
family is exactly the image of C under the actual field pullback
(ψ,A) ↦ (ψ ∘ S, Sᵀ(A ∘ S)). No separate surjectivity or energy identity is
postulated. The scalar factor |det S| is strictly positive for the actual
continuous linear equivalence S, irrespective of its orientation.

This file proves comparison of energies, equivalence of minimizer
membership, equality of the transported minimizer sets, and equivalence
of existence of a minimum. It does not assert that a minimum exists,
that the image is an independently prescribed Sobolev class, or that a
particular configuration is optimal. No weak derivatives are used.
Source candidate: not kernel-compiled in the delivery environment.
-/

open MeasureTheory Set

noncomputable section

namespace Abrikosov

/-- Actual classical scalar field and real vector-potential pair. -/
abbrev ClassicalPlanarConfiguration :=
  (PullbackPlane → ℂ) × (PullbackPlane → PullbackPlane)

/-- Pullback of both physical fields by the same genuine linear equivalence. -/
def classicalPlanarConfigurationPullback (S : PullbackCLE)
    (u : ClassicalPlanarConfiguration) : ClassicalPlanarConfiguration :=
  (fun x : PullbackPlane => u.1 (S x),
    linearPullback S.toContinuousLinearMap u.2)

/-- The exact hypotheses on a configuration in the fixed-energy identity. -/
def classicalPlanarTransportAdmissible
    (K : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) (Ω : Set PullbackPlane)
    (u : ClassicalPlanarConfiguration) : Prop :=
  (∀ y ∈ Ω, DifferentiableAt ℝ u.1 y) ∧
  (∀ y ∈ Ω, DifferentiableAt ℝ u.2 y) ∧
  IntegrableOn (planarAnisotropicKineticDensity K (planarCovariantGradient u.1 u.2))
    Ω (volume : Measure PullbackPlane) ∧
  IntegrableOn (classicalPlanarGLPotential u.1) Ω (volume : Measure PullbackPlane) ∧
  IntegrableOn (classicalPlanarMagneticDensity u.2 h) Ω (volume : Measure PullbackPlane)

/-- Actual physical energy as one Bochner set integral. -/
def classicalPlanarConfigurationEnergy
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ) (Ω : Set PullbackPlane)
    (u : ClassicalPlanarConfiguration) : ℝ :=
  ∫ y in Ω, classicalPlanarAnisotropicEnergyDensity K κ h u.1 u.2 y
    ∂(volume : Measure PullbackPlane)

/-- Actual isotropic energy on the transformed region and at the signed
    effective field d*h and magnetic parameter κ/d. The input is already
    a configuration in the transformed coordinates. -/
def classicalPlanarTransformedEnergy (S : PullbackCLE)
    (κ h : ℝ) (Ω : Set PullbackPlane) (w : ClassicalPlanarConfiguration) : ℝ :=
  let d := (pullbackColumnMatrix S.toContinuousLinearMap).det
  ∫ x in (fun z : PullbackPlane => S z) ⁻¹' Ω,
    classicalPlanarIsotropicEnergyDensity (κ / d) (d * h) w.1 w.2 x
      ∂(volume : Measure PullbackPlane)

/-- A minimizer is a member of its family whose energy is no greater than
    that of every member. No attainment assumption is built into a family. -/
def classicalPlanarMinimizer (C : Set ClassicalPlanarConfiguration)
    (E : ClassicalPlanarConfiguration → ℝ) (u : ClassicalPlanarConfiguration) : Prop :=
  u ∈ C ∧ ∀ v ∈ C, E u ≤ E v

/-- Inverse pullback restores both fields, independently of regularity. -/
theorem classical_planar_configuration_pullback_cancel (S : PullbackCLE)
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarConfigurationPullback S.symm
      (classicalPlanarConfigurationPullback S u) = u := by
  apply Prod.ext
  · change (fun x : PullbackPlane => u.1 (S (S.symm x))) = u.1
    funext x
    rw [S.apply_symm_apply]
  · exact linear_pullback_symm_cancel S u.2

/-- Consequently the actual pullback does not identify distinct pairs. -/
theorem classical_planar_configuration_pullback_injective (S : PullbackCLE) :
    Function.Injective (classicalPlanarConfigurationPullback S) := by
  intro u v huv
  calc
    u = classicalPlanarConfigurationPullback S.symm
        (classicalPlanarConfigurationPullback S u) :=
      (classical_planar_configuration_pullback_cancel S u).symm
    _ = classicalPlanarConfigurationPullback S.symm
        (classicalPlanarConfigurationPullback S v) := by rw [huv]
    _ = v := classical_planar_configuration_pullback_cancel S v

/-- Membership in the exact image, for any original configuration. -/
theorem classical_planar_configuration_pullback_mem_iff
    (S : PullbackCLE) (C : Set ClassicalPlanarConfiguration)
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarConfigurationPullback S u ∈ classicalPlanarConfigurationPullback S '' C ↔
      u ∈ C := by
  constructor
  · rintro ⟨v, hv, heq⟩
    have hvu : v = u := classical_planar_configuration_pullback_injective S heq
    exact hvu ▸ hv
  · intro hu
    exact ⟨u, hu, rfl⟩

section Transport

variable (S : PullbackCLE) (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
variable (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
variable (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
  (pullbackColumnMatrix S.toContinuousLinearMap).transpose)

include hΩ hK

/-- Apply the imported, actual three-term GL set-integral equality to a
    configuration satisfying exactly its assumptions. -/
theorem classical_planar_configuration_energy_pullback
    (u : ClassicalPlanarConfiguration)
    (hu : classicalPlanarTransportAdmissible K h Ω u) :
    classicalPlanarConfigurationEnergy K κ h Ω u =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det| *
        classicalPlanarTransformedEnergy S κ h Ω
          (classicalPlanarConfigurationPullback S u) := by
  rcases hu with ⟨hψ, hA, hKin, hV, hMag⟩
  exact classical_planar_energy_pullback S K κ h u.1 u.2 hK Ω hΩ
    hψ hA hKin hV hMag

variable (C : Set ClassicalPlanarConfiguration)
variable (hC : ∀ u ∈ C, classicalPlanarTransportAdmissible K h Ω u)

include hC

/-- Energy order is preserved and reflected on the entire given family,
    because the Jacobian is strictly positive (not merely nonnegative). -/
theorem classical_planar_configuration_energy_le_iff
    (u v : ClassicalPlanarConfiguration) (hu : u ∈ C) (hv : v ∈ C) :
    classicalPlanarConfigurationEnergy K κ h Ω u ≤
      classicalPlanarConfigurationEnergy K κ h Ω v ↔
    classicalPlanarTransformedEnergy S κ h Ω (classicalPlanarConfigurationPullback S u) ≤
      classicalPlanarTransformedEnergy S κ h Ω (classicalPlanarConfigurationPullback S v) := by
  have hp : 0 < |(pullbackColumnMatrix S.toContinuousLinearMap).det| :=
    abs_pos.mpr (planar_jacobian_det_ne_zero S)
  rw [classical_planar_configuration_energy_pullback S K κ h Ω hΩ hK u (hC u hu),
    classical_planar_configuration_energy_pullback S K κ h Ω hΩ hK v (hC v hv)]
  constructor
  · intro hle
    exact le_of_not_gt (fun hlt => (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hlt hp))
  · intro hle
    exact mul_le_mul_of_nonneg_left hle hp.le

/-- A pair minimizes the original energy if and only if its actual pullback
    minimizes the isotropic energy on the exact image family. This theorem
    includes the membership condition in both directions. -/
theorem classical_planar_minimizer_pullback_iff
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarMinimizer C (classicalPlanarConfigurationEnergy K κ h Ω) u ↔
      classicalPlanarMinimizer (classicalPlanarConfigurationPullback S '' C)
        (classicalPlanarTransformedEnergy S κ h Ω)
        (classicalPlanarConfigurationPullback S u) := by
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro w ⟨v, hv, rfl⟩
    exact (classical_planar_configuration_energy_le_iff S K κ h Ω hΩ hK C hC
      u v hu hv).mp (hmin v hv)
  · rintro ⟨hu', hmin'⟩
    have hu : u ∈ C := (classical_planar_configuration_pullback_mem_iff S C u).mp hu'
    refine ⟨hu, ?_⟩
    intro v hv
    exact (classical_planar_configuration_energy_le_iff S K κ h Ω hΩ hK C hC
      u v hu hv).mpr (hmin' (classicalPlanarConfigurationPullback S v) ⟨v, hv, rfl⟩)

/-- The set of all minimizers of the transformed family is precisely the
    pullback image of the original minimizer set. No additional admissible
    configurations, or unexplained choices of representatives, occur. -/
theorem classical_planar_minimizers_image :
    classicalPlanarConfigurationPullback S ''
      {u | classicalPlanarMinimizer C (classicalPlanarConfigurationEnergy K κ h Ω) u} =
    {w | classicalPlanarMinimizer (classicalPlanarConfigurationPullback S '' C)
      (classicalPlanarTransformedEnergy S κ h Ω) w} := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (classical_planar_minimizer_pullback_iff S K κ h Ω hΩ hK C hC u).mp hu
  · intro hw
    change classicalPlanarMinimizer (classicalPlanarConfigurationPullback S '' C)
      (classicalPlanarTransformedEnergy S κ h Ω) w at hw
    obtain ⟨u, hu, rfl⟩ := hw.1
    exact ⟨u, (classical_planar_minimizer_pullback_iff S K κ h Ω hΩ hK C hC u).mpr hw, rfl⟩

/-- Attainment is equivalent for the two families; neither side is assumed
    to have a minimizer. The result also covers empty families. -/
theorem classical_planar_minimizer_exists_iff :
    (∃ u, classicalPlanarMinimizer C (classicalPlanarConfigurationEnergy K κ h Ω) u) ↔
    ∃ w, classicalPlanarMinimizer (classicalPlanarConfigurationPullback S '' C)
      (classicalPlanarTransformedEnergy S κ h Ω) w := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨classicalPlanarConfigurationPullback S u,
      (classical_planar_minimizer_pullback_iff S K κ h Ω hΩ hK C hC u).mp hu⟩
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu, rfl⟩ := hw.1
    exact ⟨u, (classical_planar_minimizer_pullback_iff S K κ h Ω hΩ hK C hC u).mpr hw⟩

end Transport

end Abrikosov

#print axioms Abrikosov.classical_planar_energy_pullback
#print axioms Abrikosov.linear_pullback_symm_cancel
#print axioms Abrikosov.planar_jacobian_det_ne_zero
#print axioms Abrikosov.classical_planar_configuration_pullback_cancel
#print axioms Abrikosov.classical_planar_configuration_pullback_injective
#print axioms Abrikosov.classical_planar_configuration_pullback_mem_iff
#print axioms Abrikosov.classical_planar_configuration_energy_pullback
#print axioms Abrikosov.classical_planar_configuration_energy_le_iff
#print axioms Abrikosov.classical_planar_minimizer_pullback_iff
#print axioms Abrikosov.classical_planar_minimizers_image
#print axioms Abrikosov.classical_planar_minimizer_exists_iff
