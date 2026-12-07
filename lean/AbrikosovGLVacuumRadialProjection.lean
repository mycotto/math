import AbrikosovGLVacuumPotentialIntegral

/-!
# Abrikosov: radial projection onto the complex vacuum circle

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The local prerequisite must be built before this module.
The projection uses the genuine complex modulus, with value 1 at zero;
no argument function or choice of a phase branch is used.
The nearest-point property is metric, and the integral statement is only
an application of the imported vacuum potential estimate.
Validation: source review only; not compiled or kernel-audited here.
-/

open MeasureTheory
open scoped ENNReal

namespace AbrikosovQuarticPotential

noncomputable section

/-- A concrete radial selection of a point on the unit circle.
At the origin, all points on the circle are nearest points; select 1. -/
def vacuumRadialProjection (z : ℂ) : ℂ := by
  classical
  exact if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- The selection is Borel measurable, including its separately defined
value at the origin. Division is measurable even at a zero denominator. -/
theorem measurable_vacuumRadialProjection : Measurable vacuumRadialProjection := by
  classical
  unfold vacuumRadialProjection
  apply Measurable.ite
  · exact measurableSet_singleton (0 : ℂ)
  · exact measurable_const
  · have hden : Measurable (fun z : ℂ => (‖z‖ : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable)
    exact (measurable_id : Measurable (id : ℂ → ℂ)).div hden

/-- The image is contained in the genuine complex unit circle. -/
theorem vacuumRadialProjection_norm (z : ℂ) : ‖vacuumRadialProjection z‖ = 1 := by
  classical
  by_cases hz : z = 0
  · simp [vacuumRadialProjection, hz]
  · have hn : ‖z‖ ≠ 0 := fun h => hz (norm_eq_zero.mp h)
    rw [vacuumRadialProjection, if_neg hz, Complex.norm_div,
      Complex.norm_of_nonneg (norm_nonneg z), div_self hn]

/-- The original complex number is its nonnegative modulus times its
selected radial direction. This identity also holds when z = 0. -/
private theorem vacuumRadialProjection_factor (z : ℂ) :
    z = (‖z‖ : ℂ) * vacuumRadialProjection z := by
  classical
  by_cases hz : z = 0
  · simp [hz, vacuumRadialProjection]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by
      intro h
      apply hz
      apply norm_eq_zero.mp
      simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re h
    rw [vacuumRadialProjection, if_neg hz,
      mul_comm (‖z‖ : ℂ) (z / (‖z‖ : ℂ)), div_mul_cancel₀ _ hn]

/-- Distance to the selected point is exactly the absolute radial defect. -/
theorem vacuumRadialProjection_dist (z : ℂ) :
    dist z (vacuumRadialProjection z) = |‖z‖ - 1| := by
  have hfactor : z - vacuumRadialProjection z =
      ((‖z‖ - 1 : ℝ) : ℂ) * vacuumRadialProjection z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
      ← vacuumRadialProjection_factor z]
  rw [dist_eq_norm, hfactor, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs, vacuumRadialProjection_norm, mul_one]

/-- The reverse triangle inequality gives the global nearest-point
property for every point u on the complex unit circle. -/
theorem vacuumRadialProjection_dist_le (z u : ℂ) (hu : ‖u‖ = 1) :
    dist z (vacuumRadialProjection z) ≤ dist z u := by
  rw [vacuumRadialProjection_dist, ← hu, dist_eq_norm]
  exact abs_norm_sub_norm_le z u

/-- The distance to the unit circle is an attained minimum, not just an
infimum. No uniqueness of nearest points at the origin is asserted. -/
theorem vacuumRadialProjection_isLeast (z : ℂ) :
    IsLeast ((fun u : ℂ => dist z u) '' {u : ℂ | ‖u‖ = 1})
      (dist z (vacuumRadialProjection z)) := by
  refine ⟨⟨vacuumRadialProjection z, vacuumRadialProjection_norm z, rfl⟩, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  exact vacuumRadialProjection_dist_le z u hu

/-- Rewrite the imported vacuum potential bound as control of squared
metric distance to the actual projected complex field. Integrability and
finite measure are hypotheses on the region, just as in the original bound. -/
theorem glPotential_vacuum_set_integral_gap_ge_projection_dist
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (ψ : X → ℂ) (hfin : μ s ≠ ∞)
    (hV : IntegrableOn (fun x => glPotential (ψ x)) s μ)
    (hDist : IntegrableOn
      (fun x => (dist (ψ x) (vacuumRadialProjection (ψ x))) ^ 2) s μ) :
    (∫ x in s, (dist (ψ x) (vacuumRadialProjection (ψ x))) ^ 2 ∂μ) / 2 ≤
      (∫ x in s, glPotential (ψ x) ∂μ) + μ.real s / 2 := by
  have hRad : IntegrableOn (fun x => (‖ψ x‖ - 1) ^ 2) s μ := by
    simpa only [vacuumRadialProjection_dist, sq_abs] using hDist
  simpa only [vacuumRadialProjection_dist, sq_abs] using
    (glPotential_vacuum_set_integral_gap_ge_norm ψ hfin hV hRad)

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.measurable_vacuumRadialProjection
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_norm
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_dist
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_dist_le
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_isLeast
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_set_integral_gap_ge_projection_dist
