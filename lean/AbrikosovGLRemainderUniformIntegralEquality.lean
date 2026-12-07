import AbrikosovGLRemainderUniformLower

/-!
# Equality in the integrated uniform GL remainder bound

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported local modules before checking this file.
The existing full potential remainder and its pointwise sharp bound and
classification of equality are reused, without redefinition.
The measure is finite and the actual remainder is Bochner integrable;
no separate measurability or integrability of the individual potential
terms is required. The conclusion is an almost-everywhere assertion.
Validation: source reviewed; not compiled in this environment. The kernel
axiom audit command below has not been executed.
-/

open MeasureTheory Filter

namespace AbrikosovQuarticPotential

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Equality in the integrated uniform lower bound holds exactly when the
pointwise minimizer conditions hold almost everywhere. This also covers
zero measures. No local coercivity is asserted. -/
theorem integral_gl_potential_remainder_uniform_eq_iff
    [IsFiniteMeasure μ] (z w : X → ℂ)
    (hGL : Integrable (fun x => glPotentialRemainder (z x) (w x)) μ) :
    (∫ x, glPotentialRemainder (z x) (w x) ∂μ) =
        -(3 / 2 : ℝ) * μ.real Set.univ ↔
      ∀ᵐ x ∂μ, Complex.normSq (w x) = 3 ∧ 3 * z x + w x = 0 := by
  let g : X → ℝ := fun x => glPotentialRemainder (z x) (w x) - (-(3 / 2 : ℝ))
  have hc : Integrable (fun _ : X => -(3 / 2 : ℝ)) μ :=
    integrable_const _
  have hg : Integrable g μ := hGL.sub' hc
  have hgn : 0 ≤ g := by
    intro x
    change 0 ≤ glPotentialRemainder (z x) (w x) - (-(3 / 2 : ℝ))
    exact sub_nonneg.mpr (gl_potential_remainder_uniform_lower (z x) (w x))
  have hgi : (∫ x, g x ∂μ) =
      (∫ x, glPotentialRemainder (z x) (w x) ∂μ) -
        (-(3 / 2 : ℝ) * μ.real Set.univ) := by
    change (∫ x, glPotentialRemainder (z x) (w x) - (-(3 / 2 : ℝ)) ∂μ) = _
    rw [integral_sub hGL hc, integral_const, smul_eq_mul]
    rw [mul_comm (μ.real Set.univ) (-(3 / 2 : ℝ))]
  -- Use the genuine Bochner zero-integral theorem on the nonnegative gap.
  have hzero : (∫ x, g x ∂μ) = 0 ↔ g =ᵐ[μ] 0 :=
    integral_eq_zero_iff_of_nonneg hgn hg
  constructor
  · intro heq
    have hi0 : (∫ x, g x ∂μ) = 0 := by
      rw [hgi, heq, sub_self]
    have hae := hzero.mp hi0
    filter_upwards [hae] with x hx
    change glPotentialRemainder (z x) (w x) - (-(3 / 2 : ℝ)) = 0 at hx
    exact (gl_potential_remainder_uniform_eq_iff (z x) (w x)).mp
      (sub_eq_zero.mp hx)
  · intro hae
    have hge : g =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      change glPotentialRemainder (z x) (w x) - (-(3 / 2 : ℝ)) = 0
      exact sub_eq_zero.mpr
        ((gl_potential_remainder_uniform_eq_iff (z x) (w x)).mpr hx)
    have hi0 := hzero.mpr hge
    rw [hgi] at hi0
    exact sub_eq_zero.mp hi0

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.integral_gl_potential_remainder_uniform_eq_iff
