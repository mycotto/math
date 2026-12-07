import AbrikosovIntegratedMagneticKineticIdentity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Classical constant-field kinetic equality: pointwise on the closed cell

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

The previous integrated equality theorem supplies vanishing almost everywhere
of the actual chiral covariant derivative, on the restricted Lebesgue measure
of the original parameter square. We use the original positive Jacobian,
regularity assumptions and magnetic boundary conditions unchanged.

The ambient Lebesgue product measure is positive on nonempty open sets.
Mathlib's `Measure.eqOn_of_ae_eq` gives equality on a set contained in the
closure of its interior. The actual closed parameter square has this property.
Thus all interior points, edges and corners are covered, without assuming
pointwise vanishing or using a spectral description of the chiral equation.

No new energy, derivative, boundary condition or measure is introduced.
The local toolchain is unavailable; kernel compilation and audit remain pending.
-/

open Set MeasureTheory

noncomputable section
namespace Abrikosov

/-- The closed square has dense interior, including its four corners. -/
theorem kinetic_equality_square_closure_interior :
    closure (interior periodicCurrentSquare) = periodicCurrentSquare := by
  unfold periodicCurrentSquare
  simp only [interior_prod_eq, closure_prod_eq,
    closure_interior_Icc (by norm_num : (0 : ℝ) ≠ 1)]

/-- Continuity and zero almost everywhere imply zero at every point of the
    actual closed parameter square. The measure is the original restricted
    Lebesgue volume, not a postulated full-support measure on the cell. -/
theorem kinetic_equality_ae_iff_pointwise_closed_square
    (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f periodicCurrentSquare) :
    (∀ᵐ z ∂((volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare), f z = 0) ↔
      ∀ z ∈ periodicCurrentSquare, f z = 0 := by
  letI : Measure.IsOpenPosMeasure (volume : Measure (ℝ × ℝ)) := by
    change Measure.IsOpenPosMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  constructor
  · intro h
    have hAE : f =ᵐ[((volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare)]
        (fun _ => (0 : ℂ)) := h
    have hEq : Set.EqOn f (fun _ => (0 : ℂ)) periodicCurrentSquare :=
      Measure.eqOn_of_ae_eq hAE hf continuous_const.continuousOn
        (by rw [kinetic_equality_square_closure_interior])
    intro z hz
    exact hEq hz
  · intro h
    exact ae_restrict_of_forall_mem periodic_current_square_compact.measurableSet h

/-- Continuity of the actual chiral derivative follows from continuity of both
    actual covariant components proved in the imported module. -/
theorem kinetic_equality_chiral_derivative_continuous
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) :
    Continuous (integratedMagneticChiralDerivative ψ A) := by
  unfold integratedMagneticChiralDerivative
  exact (integrated_magnetic_covariant_component_continuous ψ A hψ hA 0).add
    (continuous_const.mul (integrated_magnetic_covariant_component_continuous ψ A hψ hA 1))

/-- The old a.e. equality criterion is now an exact pointwise equivalence
    on the full closed parameter square. In particular, the boundary and
    corners are included; no positivity of b is assumed. -/
theorem kinetic_equality_pointwise_iff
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
      ∀ z ∈ periodicCurrentSquare,
        integratedMagneticChiralDerivative ψ A (periodicCurrentCellPoint x0 p q z) = 0 := by
  have hc : Continuous (fun z =>
      integratedMagneticChiralDerivative ψ A (periodicCurrentCellPoint x0 p q z)) :=
    (kinetic_equality_chiral_derivative_continuous ψ A hψ hA).comp
      (periodic_current_cellPoint_continuous x0 p q)
  exact (integrated_magnetic_kinetic_equality_iff ψ A x0 p q b θp θq
    hdet hψ hA hψlaw hAp hAq hB).trans
      (kinetic_equality_ae_iff_pointwise_closed_square _ hc.continuousOn)

/-- Express the conclusion directly at physical points of the closed affine
    parallelogram, using its true set image. No new integral change of
    variables is required for this pointwise reformulation. -/
theorem kinetic_equality_pointwise_closed_cell_iff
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
      ∀ x ∈ periodicCurrentCellPoint x0 p q '' periodicCurrentSquare,
        integratedMagneticChiralDerivative ψ A x = 0 := by
  rw [kinetic_equality_pointwise_iff ψ A x0 p q b θp θq hdet hψ hA hψlaw hAp hAq hB]
  constructor
  · intro h x hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact h z hz
  · intro h z hz
    exact h _ ⟨z, hz, rfl⟩

/-- In particular, equality implies the chiral equation at every point of
    the open affine cell. Its inclusion into the closed cell is explicit. -/
theorem kinetic_equality_pointwise_open_cell
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq)
    (hAp : MagneticPotentialTranslationLaw A p (magneticBoundaryPhase b θp p))
    (hAq : MagneticPotentialTranslationLaw A q (magneticBoundaryPhase b θq q))
    (hB : ∀ x, planarCurl A x = b)
    (heq : integratedMagneticCellIntegral x0 p q (integratedMagneticKineticDensity ψ A) =
      b * integratedMagneticCellIntegral x0 p q (integratedMagneticMassDensity ψ)) :
    ∀ x ∈ periodicCurrentCellPoint x0 p q ''
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1),
      integratedMagneticChiralDerivative ψ A x = 0 := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' : z ∈ periodicCurrentSquare := by
    exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  exact (kinetic_equality_pointwise_iff ψ A x0 p q b θp θq
    hdet hψ hA hψlaw hAp hAq hB).mp heq z hz'

end Abrikosov

#print axioms Abrikosov.integrated_magnetic_kinetic_equality_iff
#print axioms Abrikosov.kinetic_equality_square_closure_interior
#print axioms Abrikosov.kinetic_equality_ae_iff_pointwise_closed_square
#print axioms Abrikosov.kinetic_equality_chiral_derivative_continuous
#print axioms Abrikosov.kinetic_equality_pointwise_iff
#print axioms Abrikosov.kinetic_equality_pointwise_closed_cell_iff
#print axioms Abrikosov.kinetic_equality_pointwise_open_cell
