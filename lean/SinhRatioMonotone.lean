import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit false

open Set MeasureTheory

namespace Zenodo24819496

/-- The prescribed extension at zero; the negative half-line is immaterial. -/
noncomputable def F (t z : ℝ) : ℝ :=
  if z = 0 then t else Real.sinh (z * t) / z

@[simp] theorem F_zero (t : ℝ) : F t 0 = t := by
  simp [F]

theorem F_of_pos (t z : ℝ) (hz : 0 < z) :
    F t z = Real.sinh (z * t) / z := by
  simp [F, ne_of_gt hz]

private theorem continuous_integrand (z : ℝ) :
    Continuous (fun s : ℝ => Real.cosh (z * s)) :=
  Real.continuous_cosh.comp (continuous_const.mul continuous_id)

/-- The integral identity is proved, not assumed. It holds even for arbitrary
real endpoints and real parameters, with the stated convention at zero. -/
theorem F_eq_integral (t z : ℝ) :
    F t z = ∫ s in (0 : ℝ)..t, Real.cosh (z * s) := by
  by_cases hz : z = 0
  · subst z
    simp [F]
  · have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ => Real.sinh (z * s) / z)
          (Real.cosh (z * u)) u := by
      intro u _hu
      have hlin : HasDerivAt (fun s : ℝ => z * s) z u :=
        hasDerivAt_const_mul z
      have h : HasDerivAt (fun s : ℝ => Real.sinh (z * s) / z)
          (Real.cosh (z * u) * z / z) u :=
        hlin.sinh.div_const z
      have hcanc : Real.cosh (z * u) * z / z = Real.cosh (z * u) := by
        field_simp [hz]
      rw [hcanc] at h
      exact h
    have hi : (∫ s in (0 : ℝ)..t, Real.cosh (z * s)) =
        Real.sinh (z * t) / z := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_integrand z).intervalIntegrable 0 t)
    simpa [F, hz] using hi.symm

/-- The requested scalar lemma, including the endpoint z = 0. -/
theorem F_monotoneOn (t : ℝ) (ht : 0 ≤ t) :
    MonotoneOn (F t) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rw [F_eq_integral t x, F_eq_integral t y]
  apply intervalIntegral.integral_mono_on ht
    ((continuous_integrand x).intervalIntegrable 0 t)
    ((continuous_integrand y).intervalIntegrable 0 t)
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  have hx0 : 0 ≤ x * s := mul_nonneg hx hs0
  have hy0 : 0 ≤ y * s := mul_nonneg hy hs0
  apply Real.cosh_le_cosh.mpr
  simpa only [abs_of_nonneg hx0, abs_of_nonneg hy0] using
    (mul_le_mul_of_nonneg_right hxy hs0)

/-- Equivalent pointwise formulation using only 0 ≤ x ≤ y. -/
theorem F_le_F (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hxy : x ≤ y) : F t x ≤ F t y :=
  F_monotoneOn t ht hx (hx.trans hxy) hxy

end Zenodo24819496

#print axioms Zenodo24819496.F_zero
#print axioms Zenodo24819496.F_of_pos
#print axioms Zenodo24819496.F_eq_integral
#print axioms Zenodo24819496.F_monotoneOn
#print axioms Zenodo24819496.F_le_F
