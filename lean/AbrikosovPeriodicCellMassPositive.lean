import AbrikosovPeriodicCellIntegralTranslation
import AbrikosovKineticEqualityPointwise

/-!
# Strictly positive mass on a magnetic-periodic affine cell

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Reuse periodicCellMoment, periodicCellBeta, the actual weighted cell integral,
the closed parameter square, and the original magnetic boundary conditions.
For a continuous scalar field, compactness yields integrability of the
nonnegative mass density. With a positive determinant, zero integral implies
zero field almost everywhere on the parameter square. Its dense interior
and the imported continuity lemma give zero at every closed-square point.
Thus even one nonzero corner value suffices for strictly positive mass.

For a nonzero magnetic-periodic field, choose a nonzero point as a new base
point and use the existing magnetic moment basepoint invariance to return to
any original cell. No choice of integer lattice representatives is required.
The original beta denominator is therefore nonzero precisely for nonzero
fields under the stated assumptions. No Fourier or spectral argument is used.

Local kernel compilation and axiom audit require the target toolchain.
-/

open Set MeasureTheory
noncomputable section
namespace Abrikosov

/-- Nonnegativity of the actual weighted second moment. -/
theorem periodic_cell_moment_two_nonneg
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane)
    (hdet : 0 ≤ magneticPlanarDet p q) :
    0 ≤ periodicCellMoment x0 p q ψ 2 := by
  unfold periodicCellMoment integratedMagneticCellIntegral
  apply integral_nonneg_of_ae
  exact Filter.Eventually.of_forall (fun z => mul_nonneg hdet (sq_nonneg _))

/-- Continuity and positive area imply that zero mass is equivalent to
vanishing at every point of the actual closed parameter square, including
its boundary. This result needs no magnetic-periodicity assumption. -/
theorem periodic_cell_moment_two_eq_zero_iff_closed_square
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ) :
    periodicCellMoment x0 p q ψ 2 = 0 ↔
      ∀ z ∈ periodicCurrentSquare,
        ψ (periodicCurrentCellPoint x0 p q z) = 0 := by
  let μ := (volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare
  let f : ℝ × ℝ → ℂ := fun z => ψ (periodicCurrentCellPoint x0 p q z)
  let g : ℝ × ℝ → ℝ := fun z => magneticPlanarDet p q * ‖f z‖ ^ 2
  have hf : Continuous f :=
    hψ.comp (periodic_current_cellPoint_continuous x0 p q)
  have hi : Integrable g μ :=
    integrated_magnetic_cell_integrable x0 p q (fun x => ‖ψ x‖ ^ 2)
      (hψ.norm.pow 2)
  have hn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall (fun z =>
    mul_nonneg hdet.le (sq_nonneg (‖f z‖)))
  have he : (∫ z, g z ∂μ) = 0 ↔ g =ᵐ[μ] 0 :=
    integral_eq_zero_iff_of_nonneg_ae hn hi
  change (∫ z, g z ∂μ) = 0 ↔ ∀ z ∈ periodicCurrentSquare, f z = 0
  constructor
  · intro hm
    have hfzero : ∀ᵐ z ∂μ, f z = 0 := by
      filter_upwards [he.mp hm] with z hz
      have hp : magneticPlanarDet p q * ‖f z‖ ^ 2 = 0 := hz
      have hsq : ‖f z‖ ^ 2 = 0 := (mul_eq_zero.mp hp).resolve_left hdet.ne'
      by_contra hne
      exact (ne_of_gt (pow_pos (norm_pos_iff.mpr hne) 2)) hsq
    exact (kinetic_equality_ae_iff_pointwise_closed_square f hf.continuousOn).mp hfzero
  · intro hm
    have hfzero : ∀ᵐ z ∂μ, f z = 0 :=
      (kinetic_equality_ae_iff_pointwise_closed_square f hf.continuousOn).mpr hm
    apply he.mpr
    filter_upwards [hfzero] with z hz
    simp [g, hz]

/-- A single nonzero value on the closed parameter square suffices for
strict positivity of the actual second moment. -/
theorem periodic_cell_moment_two_pos_of_nonzero_on_closed_square
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (z : ℝ × ℝ) (hz : z ∈ periodicCurrentSquare)
    (hne : ψ (periodicCurrentCellPoint x0 p q z) ≠ 0) :
    0 < periodicCellMoment x0 p q ψ 2 := by
  have hmass : periodicCellMoment x0 p q ψ 2 ≠ 0 := fun hm =>
    hne ((periodic_cell_moment_two_eq_zero_iff_closed_square ψ x0 p q hdet hψ).mp hm z hz)
  exact lt_of_le_of_ne (periodic_cell_moment_two_nonneg ψ x0 p q hdet.le) hmass.symm

/-- The equivalent statement on the physical closed affine cell, expressed
as the actual set image of the parameter square. -/
theorem periodic_cell_moment_two_pos_of_nonzero_on_closed_cell
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (x : PullbackPlane) (hx : x ∈ periodicCurrentCellPoint x0 p q '' periodicCurrentSquare)
    (hne : ψ x ≠ 0) :
    0 < periodicCellMoment x0 p q ψ 2 := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact periodic_cell_moment_two_pos_of_nonzero_on_closed_square ψ x0 p q hdet hψ z hz hne

/-- Main strict positivity result. The nonzero point may be anywhere in
R². Use it as the new base point and then apply the already proved moment
basepoint invariance for the actual magnetic-periodic boundary laws. -/
theorem periodic_cell_magnetic_mass_positive
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hnonzero : ∃ x : PullbackPlane, ψ x ≠ 0) :
    0 < periodicCellMoment x0 p q ψ 2 := by
  obtain ⟨x, hx⟩ := hnonzero
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ periodicCurrentSquare := by
    norm_num [periodicCurrentSquare, Set.mem_prod, Set.mem_Icc]
  have hne : ψ (periodicCurrentCellPoint x p q (0, 0)) ≠ 0 := by
    simpa [periodicCurrentCellPoint] using hx
  have hm := periodic_cell_moment_two_pos_of_nonzero_on_closed_square
    ψ x p q hdet hψ (0, 0) hz hne
  rw [periodic_cell_magnetic_moment_basepoint_eq ψ x0 x p q b θp θq 2
    hdet hψ hψlaw] at hm
  exact hm

/-- The actual second moment of the identically zero scalar field. -/
theorem periodic_cell_moment_two_zero_field (x0 p q : PullbackPlane) :
    periodicCellMoment x0 p q (0 : PullbackPlane → ℂ) 2 = 0 := by
  simp [periodicCellMoment, integratedMagneticCellIntegral]

/-- On a positive-area magnetic cell, mass is strictly positive exactly
when the continuous field is not identically zero. -/
theorem periodic_cell_magnetic_mass_pos_iff
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) :
    0 < periodicCellMoment x0 p q ψ 2 ↔ ψ ≠ 0 := by
  constructor
  · intro hm hzero
    rw [hzero, periodic_cell_moment_two_zero_field] at hm
    exact (lt_irrefl (0 : ℝ)) hm
  · intro hne
    have hnonzero : ∃ x : PullbackPlane, ψ x ≠ 0 := by
      by_contra! h
      apply hne
      funext x
      exact h x
    exact periodic_cell_magnetic_mass_positive ψ x0 p q b θp θq hdet hψ hψlaw hnonzero

/-- The zero-mass case of the usual Abrikosov-ratio domain. -/
theorem periodic_cell_magnetic_mass_zero_iff
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) :
    periodicCellMoment x0 p q ψ 2 = 0 ↔ ψ = 0 := by
  constructor
  · intro hm
    by_contra hne
    have hp := (periodic_cell_magnetic_mass_pos_iff ψ x0 p q b θp θq
      hdet hψ hψlaw).mpr hne
    exact (ne_of_gt hp) hm
  · intro hzero
    rw [hzero, periodic_cell_moment_two_zero_field]

/-- This is exactly the squared denominator of the imported periodicCellBeta.
No change to the definition of the Abrikosov ratio is made. -/
theorem periodic_cell_magnetic_beta_denominator_ne_zero_iff
    (ψ : PullbackPlane → ℂ) (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) :
    (periodicCellMoment x0 p q ψ 2) ^ 2 ≠ 0 ↔ ψ ≠ 0 := by
  constructor
  · intro h hzero
    apply h
    rw [hzero, periodic_cell_moment_two_zero_field] <;> norm_num
  · intro hne
    exact ne_of_gt (pow_pos ((periodic_cell_magnetic_mass_pos_iff ψ x0 p q b θp θq
      hdet hψ hψlaw).mpr hne) 2)

end Abrikosov

#print axioms Abrikosov.periodic_cell_moment_two_nonneg
#print axioms Abrikosov.periodic_cell_moment_two_eq_zero_iff_closed_square
#print axioms Abrikosov.periodic_cell_moment_two_pos_of_nonzero_on_closed_square
#print axioms Abrikosov.periodic_cell_moment_two_pos_of_nonzero_on_closed_cell
#print axioms Abrikosov.periodic_cell_magnetic_mass_positive
#print axioms Abrikosov.periodic_cell_moment_two_zero_field
#print axioms Abrikosov.periodic_cell_magnetic_mass_pos_iff
#print axioms Abrikosov.periodic_cell_magnetic_mass_zero_iff
#print axioms Abrikosov.periodic_cell_magnetic_beta_denominator_ne_zero_iff
