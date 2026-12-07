import AbrikosovQuarticRemainderIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Abrikosov v2, §13: remainder of the full GL potential

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the existing quartic remainder, sharp bound and integral modules first.
The pointwise and integral quartic lower bounds are imported, not reproved.
The full potential is the actual function on ℂ. Its first variation is
real-linear and is verified by differentiation along each real line.
All integrals in the conclusion are real Bochner integrals of integrable
functions. No fixed-disc coercivity assertion is made.
Status: not compiled in this delivery environment; axiom reports pending.
-/

open MeasureTheory

namespace AbrikosovQuarticPotential

noncomputable section

/-- Full Ginzburg--Landau potential, with the requested normalization. -/
def glPotential (z : ℂ) : ℝ :=
  Complex.normSq z ^ 2 / 2 - Complex.normSq z

/-- The first variation of the full potential, linear over ℝ in w. -/
def glPotentialFirstVariation (z w : ℂ) : ℝ :=
  2 * (Complex.normSq z - 1) * (star z * w).re

/-- The full remainder after subtracting the value and first variation. -/
def glPotentialRemainder (z w : ℂ) : ℝ :=
  glPotential (z + w) - glPotential z - glPotentialFirstVariation z w

/-- Additivity in the increment. -/
theorem glPotentialFirstVariation_add (z u v : ℂ) :
    glPotentialFirstVariation z (u + v) =
      glPotentialFirstVariation z u + glPotentialFirstVariation z v := by
  simp only [glPotentialFirstVariation, mul_add, Complex.add_re]

/-- Homogeneity for actual real scalars acting on complex increments. -/
theorem glPotentialFirstVariation_real_mul (z w : ℂ) (t : ℝ) :
    glPotentialFirstVariation z ((t : ℂ) * w) =
      t * glPotentialFirstVariation z w := by
  simp only [glPotentialFirstVariation, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- The first variation is the actual derivative along every real line,
not just a formally chosen expression. -/
theorem glPotential_hasDerivAt_real_line (z w : ℂ) :
    HasDerivAt (fun t : ℝ => glPotential (z + (t : ℂ) * w))
      (glPotentialFirstVariation z w) 0 := by
  let r : ℝ → ℝ := fun t => z.re + t * w.re
  let i : ℝ → ℝ := fun t => z.im + t * w.im
  let Q : ℝ → ℝ := fun t => r t ^ 2 + i t ^ 2
  have hId : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' 0
  have hr : HasDerivAt r w.re 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t * w.re) (w.re) 0 := by
      simpa only [one_mul] using hId.mul_const w.re
    exact (hasDerivAt_const_add_iff z.re).2 hlin
  have hi : HasDerivAt i w.im 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t * w.im) (w.im) 0 := by
      simpa only [one_mul] using hId.mul_const w.im
    exact (hasDerivAt_const_add_iff z.im).2 hlin
  have hQ : HasDerivAt Q (2 * (star z * w).re) 0 := by
    have h : HasDerivAt Q
        (((2 : ℕ) : ℝ) * r 0 ^ (2 - 1 : ℕ) * w.re +
          ((2 : ℕ) : ℝ) * i 0 ^ (2 - 1 : ℕ) * w.im) 0 :=
      (hr.pow 2).add (hi.pow 2)
    have he : ((2 : ℕ) : ℝ) * r 0 ^ (2 - 1 : ℕ) * w.re +
        ((2 : ℕ) : ℝ) * i 0 ^ (2 - 1 : ℕ) * w.im =
          2 * (star z * w).re := by
      norm_num [r, i, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im] <;> ring
    rw [he] at h
    exact h
  have hq0 : Q 0 = Complex.normSq z := by
    simp only [Q, r, i, zero_mul, add_zero, Complex.normSq_apply, pow_two]
  have hfun : (fun t : ℝ => glPotential (z + (t : ℂ) * w)) =
      (fun t : ℝ => Q t ^ 2 / 2 - Q t) := by
    funext t
    simp only [glPotential, Q, r, i, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  rw [hfun]
  have h : HasDerivAt (fun t : ℝ => Q t ^ 2 / 2 - Q t)
      ((((2 : ℕ) : ℝ) * Q 0 ^ (2 - 1 : ℕ) * (2 * (star z * w).re)) / 2 -
        2 * (star z * w).re) 0 :=
    ((hQ.pow 2).div_const (2 : ℝ)).sub hQ
  have he : (((2 : ℕ) : ℝ) * Q 0 ^ (2 - 1 : ℕ) * (2 * (star z * w).re)) / 2 -
        2 * (star z * w).re = glPotentialFirstVariation z w := by
    rw [hq0]
    norm_num [glPotentialFirstVariation] <;> ring
  rw [he] at h
  exact h

/-- Exact remainder of the quadratic term, in real coordinates of ℂ. -/
theorem gl_normSq_increment (z w : ℂ) :
    Complex.normSq (z + w) - Complex.normSq z - 2 * (star z * w).re =
      Complex.normSq w := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Subtracting the genuine first variation leaves the imported quartic
remainder minus the squared norm of the increment. -/
theorem gl_potential_remainder_exact (z w : ℂ) :
    glPotentialRemainder z w = quarticRemainder z w - Complex.normSq w := by
  calc
    glPotentialRemainder z w = quarticRemainder z w -
        (Complex.normSq (z + w) - Complex.normSq z - 2 * (star z * w).re) := by
      unfold glPotentialRemainder glPotential glPotentialFirstVariation quarticRemainder
      ring
    _ = _ := by rw [gl_normSq_increment z w]

/-- The full potential need not have a nonnegative remainder; the lower
bound retains the negative quadratic term. -/
theorem gl_potential_remainder_sharp_bound (z w : ℂ) :
    Complex.normSq w ^ 2 / 6 - Complex.normSq w ≤ glPotentialRemainder z w := by
  rw [gl_potential_remainder_exact]
  exact sub_le_sub_right (quartic_potential_remainder_sharp_bound z w) _

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The actual full remainder is integrable when its two constituents are.
No separate integrability of the individual potential values is needed. -/
theorem integrable_glPotentialRemainder
    (z w : X → ℂ)
    (hR : Integrable (fun x => quarticRemainder (z x) (w x)) μ)
    (hW2 : Integrable (fun x => Complex.normSq (w x)) μ) :
    Integrable (fun x => glPotentialRemainder (z x) (w x)) μ := by
  simp_rw [gl_potential_remainder_exact]
  exact hR.sub' hW2

/-- The exact integral identity uses integrability, not the totalized
Bochner integral value for a nonintegrable function. -/
theorem integral_gl_potential_remainder_exact
    (z w : X → ℂ)
    (hR : Integrable (fun x => quarticRemainder (z x) (w x)) μ)
    (hW2 : Integrable (fun x => Complex.normSq (w x)) μ) :
    (∫ x, glPotentialRemainder (z x) (w x) ∂μ) =
      (∫ x, quarticRemainder (z x) (w x) ∂μ) -
        (∫ x, Complex.normSq (w x) ∂μ) := by
  simp_rw [gl_potential_remainder_exact]
  exact integral_sub hR hW2

/-- Integrated lower bound, directly from the previously verified integral
quartic bound. The square and fourth power of |w| are both integrable. -/
theorem integral_gl_potential_remainder_sharp_bound
    (z w : X → ℂ)
    (hR : Integrable (fun x => quarticRemainder (z x) (w x)) μ)
    (hW4 : Integrable (fun x => Complex.normSq (w x) ^ 2) μ)
    (hW2 : Integrable (fun x => Complex.normSq (w x)) μ) :
    (1 / 6 : ℝ) * (∫ x, Complex.normSq (w x) ^ 2 ∂μ) -
      (∫ x, Complex.normSq (w x) ∂μ) ≤
        ∫ x, glPotentialRemainder (z x) (w x) ∂μ := by
  rw [integral_gl_potential_remainder_exact z w hR hW2]
  exact sub_le_sub_right (integral_quartic_remainder_sharp_bound z w hR hW4) _

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.glPotentialFirstVariation_add
#print axioms AbrikosovQuarticPotential.glPotentialFirstVariation_real_mul
#print axioms AbrikosovQuarticPotential.glPotential_hasDerivAt_real_line
#print axioms AbrikosovQuarticPotential.gl_normSq_increment
#print axioms AbrikosovQuarticPotential.gl_potential_remainder_exact
#print axioms AbrikosovQuarticPotential.gl_potential_remainder_sharp_bound
#print axioms AbrikosovQuarticPotential.integrable_glPotentialRemainder
#print axioms AbrikosovQuarticPotential.integral_gl_potential_remainder_exact
#print axioms AbrikosovQuarticPotential.integral_gl_potential_remainder_sharp_bound
