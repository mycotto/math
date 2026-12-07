import AbrikosovPeriodicCellIntegralTranslation

/-!
# Amplitude invariance of the actual periodic-cell Abrikosov ratio

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

The existing periodicCellMoment and periodicCellBeta are used unchanged,
including the common oriented Jacobian in integratedMagneticCellIntegral.
The moment formula holds for every natural exponent, including 2 and 4.
No periodicity or differentiability hypothesis is needed for the algebraic
scaling law. The formulas are identities of total Bochner integrals; for the
usual finite-energy interpretation one takes a positive-area cell and
integrable densities. The usual ratio additionally requires nonzero mass.

The main beta identity holds for every nonzero complex constant, even in
Lean's zero-denominator convention. The separate mass lemma checks that
the nondegenerate domain of the usual ratio is preserved.

No Fourier, Poisson summation, or optimality result is used.
-/

open Set MeasureTheory
noncomputable section
namespace Abrikosov

/-- Exact scaling of the original weighted cell moment, for any natural
exponent. The constant comes out of the actual restricted Lebesgue integral. -/
theorem periodic_cell_moment_amplitude
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ)
    (c : ℂ) (n : ℕ) :
    periodicCellMoment x0 p q (fun x => c * ψ x) n =
      ‖c‖ ^ n * periodicCellMoment x0 p q ψ n := by
  unfold periodicCellMoment integratedMagneticCellIntegral
  calc
    (∫ z in periodicCurrentSquare,
        magneticPlanarDet p q * ‖c * ψ (periodicCurrentCellPoint x0 p q z)‖ ^ n) =
        ∫ z in periodicCurrentSquare, ‖c‖ ^ n *
          (magneticPlanarDet p q * ‖ψ (periodicCurrentCellPoint x0 p q z)‖ ^ n) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        change magneticPlanarDet p q * ‖c * ψ (periodicCurrentCellPoint x0 p q z)‖ ^ n =
          ‖c‖ ^ n * (magneticPlanarDet p q * ‖ψ (periodicCurrentCellPoint x0 p q z)‖ ^ n)
        rw [norm_mul, mul_pow]
        ring)
    _ = _ := integral_const_mul _ _

/-- The second moment scales by the squared modulus of the amplitude. -/
theorem periodic_cell_moment_two_amplitude
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (c : ℂ) :
    periodicCellMoment x0 p q (fun x => c * ψ x) 2 =
      ‖c‖ ^ 2 * periodicCellMoment x0 p q ψ 2 :=
  periodic_cell_moment_amplitude x0 p q ψ c 2

/-- The fourth moment scales by the fourth power of the amplitude modulus. -/
theorem periodic_cell_moment_four_amplitude
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (c : ℂ) :
    periodicCellMoment x0 p q (fun x => c * ψ x) 4 =
      ‖c‖ ^ 4 * periodicCellMoment x0 p q ψ 4 :=
  periodic_cell_moment_amplitude x0 p q ψ c 4

/-- Nonzero amplitude preserves precisely the nonzero-mass condition. -/
theorem periodic_cell_moment_two_amplitude_ne_zero_iff
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (c : ℂ) (hc : c ≠ 0) :
    periodicCellMoment x0 p q (fun x => c * ψ x) 2 ≠ 0 ↔
      periodicCellMoment x0 p q ψ 2 ≠ 0 := by
  have hnorm : ‖c‖ ≠ 0 := fun h => hc (norm_eq_zero.mp h)
  rw [periodic_cell_moment_two_amplitude]
  constructor
  · intro h hzero
    apply h
    simp [hzero]
  · intro h
    exact mul_ne_zero (pow_ne_zero 2 hnorm) h

/-- Main result: the actual area-normalized beta is invariant under
multiplication of the field by any nonzero complex constant. The zero-mass
branch is handled explicitly because division in Lean is total. -/
theorem periodic_cell_beta_amplitude
    (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (c : ℂ) (hc : c ≠ 0) :
    periodicCellBeta x0 p q (fun x => c * ψ x) = periodicCellBeta x0 p q ψ := by
  unfold periodicCellBeta
  rw [periodic_cell_moment_four_amplitude, periodic_cell_moment_two_amplitude]
  by_cases hm : periodicCellMoment x0 p q ψ 2 = 0
  · simp [hm]
  · have hnorm : ‖c‖ ≠ 0 := fun h => hc (norm_eq_zero.mp h)
    field_simp [hnorm, hm]

end Abrikosov

#print axioms Abrikosov.periodic_cell_moment_amplitude
#print axioms Abrikosov.periodic_cell_moment_two_amplitude
#print axioms Abrikosov.periodic_cell_moment_four_amplitude
#print axioms Abrikosov.periodic_cell_moment_two_amplitude_ne_zero_iff
#print axioms Abrikosov.periodic_cell_beta_amplitude
