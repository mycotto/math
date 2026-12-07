import AbrikosovGLPotentialRemainder

/-!
# Abrikosov v2, §13: uniform lower bound for the full potential remainder

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Direct prerequisite: AbrikosovGLPotentialRemainder and its existing imports.
Build those modules first and place their .olean files on LEAN_PATH.

The full potential and its real first variation are the imported ones.
Only a scalar completed square and the imported sharp quartic bound and
its equality classification are used. The finite-measure corollary assumes
integrability of the actual remainder. No local coercivity is asserted.
Validation: source reviewed, not compiled here; kernel audit pending.
-/

open MeasureTheory

namespace AbrikosovQuarticPotential

noncomputable section

/-- Exact splitting of the gap above the uniform lower bound. -/
theorem gl_potential_remainder_uniform_gap (z w : ℂ) :
    glPotentialRemainder z w + 3 / 2 =
      (quarticRemainder z w - Complex.normSq w ^ 2 / 6) +
        (Complex.normSq w - 3) ^ 2 / 6 := by
  rw [gl_potential_remainder_exact z w]
  ring

/-- The full GL remainder is bounded below uniformly in both complex inputs. -/
theorem gl_potential_remainder_uniform_lower (z w : ℂ) :
    -(3 / 2 : ℝ) ≤ glPotentialRemainder z w := by
  have hQ : Complex.normSq w ^ 2 / 6 ≤ quarticRemainder z w :=
    quartic_potential_remainder_sharp_bound z w
  have hG := gl_potential_remainder_uniform_gap z w
  linarith only [hQ, hG, sq_nonneg (Complex.normSq w - 3)]

/-- Exact equality classification for the uniform lower bound.
The zero increment cannot attain the negative uniform minimum. -/
theorem gl_potential_remainder_uniform_eq_iff (z w : ℂ) :
    glPotentialRemainder z w = -(3 / 2 : ℝ) ↔
      Complex.normSq w = 3 ∧ 3 * z + w = 0 := by
  constructor
  · intro heq
    have hQ : Complex.normSq w ^ 2 / 6 ≤ quarticRemainder z w :=
      quartic_potential_remainder_sharp_bound z w
    have hG := gl_potential_remainder_uniform_gap z w
    rw [heq] at hG
    have hs : (Complex.normSq w - 3) ^ 2 = 0 := by
      linarith only [hQ, hG, sq_nonneg (Complex.normSq w - 3)]
    have hw3 : Complex.normSq w = 3 := by
      rw [pow_two] at hs
      rcases mul_eq_zero.mp hs with h | h <;> exact sub_eq_zero.mp h
    have hQeq : quarticRemainder z w = Complex.normSq w ^ 2 / 6 := by
      linarith only [hG, hs]
    have hw : w ≠ 0 := by
      intro h
      rw [h] at hw3
      norm_num [Complex.normSq_apply] at hw3
    exact ⟨hw3, ((quarticRemainder_sharp_eq_iff z w).mp hQeq).resolve_left hw⟩
  · rintro ⟨hw3, hzw⟩
    have hQeq : quarticRemainder z w = Complex.normSq w ^ 2 / 6 :=
      (quarticRemainder_sharp_eq_iff z w).mpr (Or.inr hzw)
    rw [gl_potential_remainder_exact z w, hQeq, hw3]
    norm_num

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The pointwise uniform lower bound integrated over a finite measure
space. The integrability hypothesis excludes totalized nonintegrable
Bochner integrals. `μ.real Set.univ` is the real total mass. -/
theorem integral_gl_potential_remainder_uniform_lower [IsFiniteMeasure μ]
    (z w : X → ℂ)
    (hGL : Integrable (fun x => glPotentialRemainder (z x) (w x)) μ) :
    -(3 / 2 : ℝ) * μ.real Set.univ ≤
      ∫ x, glPotentialRemainder (z x) (w x) ∂μ := by
  have hc : Integrable (fun _ : X => -(3 / 2 : ℝ)) μ :=
    integrable_const _
  calc
    -(3 / 2 : ℝ) * μ.real Set.univ = ∫ _ : X, -(3 / 2 : ℝ) ∂μ := by
      rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x, glPotentialRemainder (z x) (w x) ∂μ :=
      integral_mono hc hGL (fun x => gl_potential_remainder_uniform_lower (z x) (w x))

/-- Use the imported sufficient integrability condition for the full
remainder when its quartic and quadratic constituents are integrable. -/
theorem integral_gl_potential_remainder_uniform_lower_of_constituents
    [IsFiniteMeasure μ] (z w : X → ℂ)
    (hR : Integrable (fun x => quarticRemainder (z x) (w x)) μ)
    (hW2 : Integrable (fun x => Complex.normSq (w x)) μ) :
    -(3 / 2 : ℝ) * μ.real Set.univ ≤
      ∫ x, glPotentialRemainder (z x) (w x) ∂μ :=
  integral_gl_potential_remainder_uniform_lower z w
    (integrable_glPotentialRemainder z w hR hW2)

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.gl_potential_remainder_uniform_gap
#print axioms AbrikosovQuarticPotential.gl_potential_remainder_uniform_lower
#print axioms AbrikosovQuarticPotential.gl_potential_remainder_uniform_eq_iff
#print axioms AbrikosovQuarticPotential.integral_gl_potential_remainder_uniform_lower
#print axioms AbrikosovQuarticPotential.integral_gl_potential_remainder_uniform_lower_of_constituents
