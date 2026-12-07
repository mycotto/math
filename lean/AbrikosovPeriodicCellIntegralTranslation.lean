import AbrikosovIntegratedMagneticKineticIdentity

/-!
# Translation invariance of periodic affine-cell integrals

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Reuse the actual parameter square, Lebesgue measure, affine cell point,
ordered determinant and weighted cell integral from the preceding modules.
The one-dimensional argument uses genuine Lebesgue interval translation
and additivity for oriented intervals, so the translation is any real number
(including negative numbers). Fubini gives the result in two coordinates.
No global integrability of a periodic density is required.

Positive determinant makes the existing weight the positive Jacobian and
ensures that arbitrary physical translations have real p,q coordinates.
The last corollaries treat the actual magnetic boundary laws, L²/L⁴ moments
and the area-normalized Abrikosov ratio. That ratio is a total real-valued
Lean expression; its usual interpretation requires a nonzero L² moment.
No Fourier, LLL, weak-derivative, or optimality claim is made.
-/

open Set MeasureTheory
noncomputable section
namespace Abrikosov

/-- A continuous 1-periodic real function has the same closed-unit-interval
integral after every real translation. Oriented interval additivity works
without a sign or size condition on a. -/
theorem periodic_cell_unit_interval_translate
    (f : ℝ → ℝ) (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) (a : ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, f (x + a)) =
      ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  have hwrap : (∫ x in (1 : ℝ)..(a + 1), f x) = ∫ x in (0 : ℝ)..a, f x := by
    calc
      _ = ∫ x in (0 : ℝ)..a, f (x + 1) := by
        simpa only [zero_add] using
          (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := a) f 1).symm
      _ = _ := by simp only [hp]
  have hleft :
      (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..(a + 1), f x) =
        ∫ x in (0 : ℝ)..(a + 1), f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 a)
      (hf.intervalIntegrable (μ := volume) a (a + 1))
  have hright :
      (∫ x in (0 : ℝ)..1, f x) + (∫ x in (1 : ℝ)..(a + 1), f x) =
        ∫ x in (0 : ℝ)..(a + 1), f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 1)
      (hf.intervalIntegrable (μ := volume) 1 (a + 1))
  rw [hwrap] at hright
  have hperiod : (∫ x in a..(a + 1), f x) = ∫ x in (0 : ℝ)..1, f x := by
    linarith only [hleft, hright]
  calc
    (∫ x in Set.Icc (0 : ℝ) 1, f (x + a)) = ∫ x in (0 : ℝ)..1, f (x + a) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc]
    _ = ∫ x in a..(a + 1), f x := by
      simpa only [zero_add, add_comm (1 : ℝ) a] using
        (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) f a)
    _ = ∫ x in (0 : ℝ)..1, f x := hperiod
    _ = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc]

/-- Compactness proves integrability for the actual restricted product
Lebesgue measure. -/
theorem periodic_cell_square_integrable (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    Integrable F (periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure) := by
  rw [← periodic_current_square_measure]
  exact hF.continuousOn.integrableOn_compact periodic_current_square_compact

/-- Fubini in both orders, using unit-periodicity separately in the two
coordinates. The two arbitrary real shifts need not be integers. -/
theorem periodic_cell_square_integral_translate
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hp : ∀ s t : ℝ, F (s + 1,t) = F (s,t))
    (hq : ∀ s t : ℝ, F (s,t + 1) = F (s,t)) (a c : ℝ) :
    (∫ z in periodicCurrentSquare, F (z.1 + a,z.2 + c)) =
      ∫ z in periodicCurrentSquare, F z := by
  let G : ℝ × ℝ → ℝ := fun z => F (z.1 + a,z.2 + c)
  let H : ℝ × ℝ → ℝ := fun z => F (z.1,z.2 + c)
  have hG : Continuous G := hF.comp
    (show Continuous (fun z : ℝ × ℝ => (z.1 + a,z.2 + c)) by fun_prop)
  have hH : Continuous H := hF.comp
    (show Continuous (fun z : ℝ × ℝ => (z.1,z.2 + c)) by fun_prop)
  have hGi := periodic_cell_square_integrable G hG
  have hHi := periodic_cell_square_integrable H hH
  have hFi := periodic_cell_square_integrable F hF
  have hs (t : ℝ) :
      (∫ s, G (s,t) ∂periodicCurrentIntervalMeasure) =
        ∫ s, H (s,t) ∂periodicCurrentIntervalMeasure := by
    change (∫ s in Set.Icc (0 : ℝ) 1, F (s + a,t + c)) =
      ∫ s in Set.Icc (0 : ℝ) 1, F (s,t + c)
    exact periodic_cell_unit_interval_translate (fun s => F (s,t + c))
      (hF.comp (show Continuous (fun s : ℝ => (s,t + c)) by fun_prop))
      (fun s => hp s (t + c)) a
  have ht (s : ℝ) :
      (∫ t, H (s,t) ∂periodicCurrentIntervalMeasure) =
        ∫ t, F (s,t) ∂periodicCurrentIntervalMeasure := by
    change (∫ t in Set.Icc (0 : ℝ) 1, F (s,t + c)) =
      ∫ t in Set.Icc (0 : ℝ) 1, F (s,t)
    exact periodic_cell_unit_interval_translate (fun t => F (s,t))
      (hF.comp (show Continuous (fun t : ℝ => (s,t)) by fun_prop))
      (hq s) c
  change (∫ z in periodicCurrentSquare, G z) = ∫ z in periodicCurrentSquare, F z
  rw [periodic_current_square_measure]
  calc
    (∫ z, G z ∂(periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure)) =
        ∫ t, (∫ s, G (s,t) ∂periodicCurrentIntervalMeasure)
          ∂periodicCurrentIntervalMeasure := integral_prod_symm G hGi
    _ = ∫ t, (∫ s, H (s,t) ∂periodicCurrentIntervalMeasure)
          ∂periodicCurrentIntervalMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall hs)
    _ = ∫ z, H z ∂(periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure) :=
      (integral_prod_symm H hHi).symm
    _ = ∫ s, (∫ t, H (s,t) ∂periodicCurrentIntervalMeasure)
          ∂periodicCurrentIntervalMeasure := integral_prod H hHi
    _ = ∫ s, (∫ t, F (s,t) ∂periodicCurrentIntervalMeasure)
          ∂periodicCurrentIntervalMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall ht)
    _ = ∫ z, F z ∂(periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure) :=
      (integral_prod F hFi).symm

/-- The actual affine parameterization sends a shift in the two coordinates
exactly to the corresponding change of base point. -/
theorem periodic_cell_point_translate (x0 p q : PullbackPlane)
    (a c : ℝ) (z : ℝ × ℝ) :
    periodicCurrentCellPoint (x0 + a • p + c • q) p q z =
      periodicCurrentCellPoint x0 p q (z.1 + a,z.2 + c) := by
  simp only [periodicCurrentCellPoint, add_smul] <;> abel

/-- MAIN theorem for arbitrary real coordinate shifts. The original common
Jacobian factor is retained, not replaced by an abstract integral. This
identity holds even for signed determinants; positive determinants are the
geometrically intended case. -/
theorem periodic_cell_integral_translate
    (f : PullbackPlane → ℝ) (x0 p q : PullbackPlane)
    (hf : Continuous f) (hp : ∀ x, f (x + p) = f x)
    (hq : ∀ x, f (x + q) = f x) (a c : ℝ) :
    integratedMagneticCellIntegral (x0 + a • p + c • q) p q f =
      integratedMagneticCellIntegral x0 p q f := by
  let F : ℝ × ℝ → ℝ := fun z =>
    magneticPlanarDet p q * f (periodicCurrentCellPoint x0 p q z)
  have hF : Continuous F :=
    continuous_const.mul (hf.comp (periodic_current_cellPoint_continuous x0 p q))
  have hFp (s t : ℝ) : F (s + 1,t) = F (s,t) := by
    have hX : periodicCurrentCellPoint x0 p q (s + 1,t) =
        periodicCurrentCellPoint x0 p q (s,t) + p := by
      simp only [periodicCurrentCellPoint, add_smul, one_smul] <;> abel
    dsimp only [F]
    rw [hX, hp]
  have hFq (s t : ℝ) : F (s,t + 1) = F (s,t) := by
    have hX : periodicCurrentCellPoint x0 p q (s,t + 1) =
        periodicCurrentCellPoint x0 p q (s,t) + q := by
      simp only [periodicCurrentCellPoint, add_smul, one_smul] <;> abel
    dsimp only [F]
    rw [hX, hq]
  unfold integratedMagneticCellIntegral
  calc
    (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
        f (periodicCurrentCellPoint (x0 + a • p + c • q) p q z)) =
        ∫ z in periodicCurrentSquare, F (z.1 + a,z.2 + c) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        dsimp only [F]
        rw [periodic_cell_point_translate x0 p q a c z])
    _ = ∫ z in periodicCurrentSquare, F z :=
      periodic_cell_square_integral_translate F hF hFp hFq a c

/-- The two ordered nondegenerate period vectors span the actual Euclidean
plane. Explicit Cramer coefficients, with no appeal to an assumed span. -/
theorem periodic_cell_span_of_det_ne_zero (p q w : PullbackPlane)
    (hd : magneticPlanarDet p q ≠ 0) :
    w = (magneticPlanarDet w q / magneticPlanarDet p q) • p +
      (magneticPlanarDet p w / magneticPlanarDet p q) • q := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  change w i = (magneticPlanarDet w q / magneticPlanarDet p q) * p i +
    (magneticPlanarDet p w / magneticPlanarDet p q) * q i
  have hd' : p 0 * q 1 - p 1 * q 0 ≠ 0 := hd
  have hcoord (j : Fin 2) (hj : j = 0 ∨ j = 1) :
      w j = (magneticPlanarDet w q / magneticPlanarDet p q) * p j +
        (magneticPlanarDet p w / magneticPlanarDet p q) * q j := by
    rcases hj with rfl | rfl <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd] <;>
      simp only [magneticPlanarDet] <;> ring
  exact hcoord i (by fin_cases i <;> simp)

/-- Positive determinant permits completely arbitrary physical base points.
No integer-lattice condition is imposed on their difference. -/
theorem periodic_cell_integral_basepoint_eq
    (f : PullbackPlane → ℝ) (x0 x1 p q : PullbackPlane)
    (hdet : 0 < magneticPlanarDet p q) (hf : Continuous f)
    (hp : ∀ x, f (x + p) = f x) (hq : ∀ x, f (x + q) = f x) :
    integratedMagneticCellIntegral x1 p q f = integratedMagneticCellIntegral x0 p q f := by
  let a := magneticPlanarDet (x1 - x0) q / magneticPlanarDet p q
  let c := magneticPlanarDet p (x1 - x0) / magneticPlanarDet p q
  have hw : x1 - x0 = a • p + c • q :=
    periodic_cell_span_of_det_ne_zero p q (x1 - x0) (ne_of_gt hdet)
  have hx : x1 = x0 + a • p + c • q := by
    calc
      x1 = x0 + (x1 - x0) := by abel
      _ = x0 + (a • p + c • q) := by rw [← hw]
      _ = _ := by rw [add_assoc]
  calc
    integratedMagneticCellIntegral x1 p q f =
        integratedMagneticCellIntegral (x0 + a • p + c • q) p q f := by rw [← hx]
    _ = _ := periodic_cell_integral_translate f x0 p q hf hp hq a c

/-- Unit modulus of the original magnetic phase; reuse the original gauge
phase theorem rather than postulate a new property of the complex field. -/
theorem periodic_cell_magnetic_phase_norm (r : ℝ) : ‖magneticPhaseExp r‖ = 1 := by
  simpa only [magneticPhaseExp, planarGaugePhase] using
    classical_gauge_phase_norm (fun _ : PullbackPlane => r) 0

/-- The actual magnetic boundary law implies ordinary periodicity of |ψ|. -/
theorem periodic_cell_magnetic_norm_periodic (ψ : PullbackPlane → ℂ)
    (s : PullbackPlane) (α : PullbackPlane → ℝ)
    (h : MagneticTranslationLaw ψ s α) (x : PullbackPlane) :
    ‖ψ (x + s)‖ = ‖ψ x‖ := by
  rw [h x, norm_mul, periodic_cell_magnetic_phase_norm, one_mul]

/-- The original weighted integral of the n-th power of the modulus.
In particular n=2 is precisely the preceding mass-density integral. -/
def periodicCellMoment (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) (n : ℕ) : ℝ :=
  integratedMagneticCellIntegral x0 p q (fun x => ‖ψ x‖ ^ n)

theorem periodic_cell_moment_two (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) :
    periodicCellMoment x0 p q ψ 2 =
      integratedMagneticCellIntegral x0 p q (integratedMagneticMassDensity ψ) := rfl

/-- All continuous periodic modulus-power densities, including the second
and fourth moments, have basepoint-independent actual integrals. -/
theorem periodic_cell_moment_basepoint_eq
    (ψ : PullbackPlane → ℂ) (x0 x1 p q : PullbackPlane) (n : ℕ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hp : ∀ x, ‖ψ (x + p)‖ = ‖ψ x‖) (hq : ∀ x, ‖ψ (x + q)‖ = ‖ψ x‖) :
    periodicCellMoment x1 p q ψ n = periodicCellMoment x0 p q ψ n := by
  unfold periodicCellMoment
  exact periodic_cell_integral_basepoint_eq (fun x => ‖ψ x‖ ^ n) x0 x1 p q
    hdet (hψ.norm.pow n) (fun x => by rw [hp x]) (fun x => by rw [hq x])

/-- Specialization to the actual pair of magnetic-periodic boundary laws,
with no differentiability, LLL or flux-quantization hypothesis. -/
theorem periodic_cell_magnetic_moment_basepoint_eq
    (ψ : PullbackPlane → ℂ) (x0 x1 p q : PullbackPlane) (b θp θq : ℝ) (n : ℕ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq) :
    periodicCellMoment x1 p q ψ n = periodicCellMoment x0 p q ψ n :=
  periodic_cell_moment_basepoint_eq ψ x0 x1 p q n hdet hψ
    (periodic_cell_magnetic_norm_periodic ψ p (magneticBoundaryPhase b θp p) h.1)
    (periodic_cell_magnetic_norm_periodic ψ q (magneticBoundaryPhase b θq q) h.2)

/-- The two moments used for the Abrikosov ratio are simultaneously invariant. -/
theorem periodic_cell_magnetic_L2_L4_basepoint_eq
    (ψ : PullbackPlane → ℂ) (x0 x1 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq) :
    periodicCellMoment x1 p q ψ 2 = periodicCellMoment x0 p q ψ 2 ∧
      periodicCellMoment x1 p q ψ 4 = periodicCellMoment x0 p q ψ 4 :=
  ⟨periodic_cell_magnetic_moment_basepoint_eq ψ x0 x1 p q b θp θq 2 hdet hψ h,
    periodic_cell_magnetic_moment_basepoint_eq ψ x0 x1 p q b θp θq 4 hdet hψ h⟩

/-- Area-normalized Abrikosov ratio: mean(|ψ|⁴)/mean(|ψ|²)^2.
For a positive cell and nonzero mass this is the usual ratio. -/
def periodicCellBeta (x0 p q : PullbackPlane) (ψ : PullbackPlane → ℂ) : ℝ :=
  magneticPlanarDet p q * periodicCellMoment x0 p q ψ 4 /
    (periodicCellMoment x0 p q ψ 2) ^ 2

/-- The ordinary periodic-modulus version of basepoint invariance. -/
theorem periodic_cell_beta_basepoint_eq
    (ψ : PullbackPlane → ℂ) (x0 x1 p q : PullbackPlane)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (hp : ∀ x, ‖ψ (x + p)‖ = ‖ψ x‖) (hq : ∀ x, ‖ψ (x + q)‖ = ‖ψ x‖) :
    periodicCellBeta x1 p q ψ = periodicCellBeta x0 p q ψ := by
  unfold periodicCellBeta
  rw [periodic_cell_moment_basepoint_eq ψ x0 x1 p q 2 hdet hψ hp hq,
      periodic_cell_moment_basepoint_eq ψ x0 x1 p q 4 hdet hψ hp hq]

/-- The actual magnetic-periodic version, including preservation of the
nonzero-mass condition for the usual (nondegenerate) Abrikosov ratio. -/
theorem periodic_cell_magnetic_beta_basepoint_eq
    (ψ : PullbackPlane → ℂ) (x0 x1 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hψ : Continuous ψ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq) :
    periodicCellBeta x1 p q ψ = periodicCellBeta x0 p q ψ ∧
      (periodicCellMoment x1 p q ψ 2 ≠ 0 ↔ periodicCellMoment x0 p q ψ 2 ≠ 0) := by
  obtain ⟨h2, h4⟩ := periodic_cell_magnetic_L2_L4_basepoint_eq
    ψ x0 x1 p q b θp θq hdet hψ h
  constructor
  · unfold periodicCellBeta
    rw [h2, h4]
  · rw [h2]

end Abrikosov

#print axioms Abrikosov.periodic_cell_unit_interval_translate
#print axioms Abrikosov.periodic_cell_square_integrable
#print axioms Abrikosov.periodic_cell_square_integral_translate
#print axioms Abrikosov.periodic_cell_point_translate
#print axioms Abrikosov.periodic_cell_integral_translate
#print axioms Abrikosov.periodic_cell_span_of_det_ne_zero
#print axioms Abrikosov.periodic_cell_integral_basepoint_eq
#print axioms Abrikosov.periodic_cell_magnetic_phase_norm
#print axioms Abrikosov.periodic_cell_magnetic_norm_periodic
#print axioms Abrikosov.periodic_cell_moment_two
#print axioms Abrikosov.periodic_cell_moment_basepoint_eq
#print axioms Abrikosov.periodic_cell_magnetic_moment_basepoint_eq
#print axioms Abrikosov.periodic_cell_magnetic_L2_L4_basepoint_eq
#print axioms Abrikosov.periodic_cell_beta_basepoint_eq
#print axioms Abrikosov.periodic_cell_magnetic_beta_basepoint_eq
