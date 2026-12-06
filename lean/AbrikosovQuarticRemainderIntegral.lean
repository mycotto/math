import AbrikosovQuarticPotentialSharpBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Abrikosov v2, §13: integrated sharp quartic remainder

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Local prerequisites: AbrikosovQuarticPotentialRemainder.lean and
AbrikosovQuarticPotentialSharpBound.lean, built in that order.

The functions are genuinely complex-valued on an arbitrary measurable
space with a measure. The integrals are real Bochner integrals.
Both integrability hypotheses are explicit in the main results.
The equality assertion is pointwise disjunction almost everywhere, not a
choice of one global alternative. No fixed-disc coercivity is asserted.
Kernel audit commands are included below.
-/

open MeasureTheory Filter

namespace AbrikosovQuarticPotential

noncomputable section

/-- The actual pointwise remainder, with the original normalization. -/
def quarticRemainder (z w : ℂ) : ℝ :=
  Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
    2 * Complex.normSq z * (star z * w).re

/-- The equality set of the imported sharp bound, without division in the
complex equation. The zero-increment alternative is retained. -/
theorem quarticRemainder_sharp_eq_iff (z w : ℂ) :
    quarticRemainder z w = Complex.normSq w ^ 2 / 6 ↔
      w = 0 ∨ 3 * z + w = 0 := by
  change (Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
    2 * Complex.normSq z * (star z * w).re = Complex.normSq w ^ 2 / 6) ↔ _
  rw [quartic_potential_remainder_sharp_eq_iff z w]
  constructor
  · rintro (hw | hz)
    · exact Or.inl hw
    · right
      have hz3 : z * 3 = -w :=
        (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).mp hz
      calc
        3 * z + w = z * 3 + w := by ring
        _ = 0 := by rw [hz3, neg_add_cancel]
  · rintro (hw | hz)
    · exact Or.inl hw
    · right
      apply (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).2
      calc
        z * 3 = (3 * z + w) - w := by ring
        _ = -w := by rw [hz, zero_sub]

/-- A simple integrable majorant when both fourth moments are integrable.
This auxiliary scalar estimate is not a coercivity statement. -/
private theorem quarticRemainder_le_fourth_majorant (z w : ℂ) :
    quarticRemainder z w ≤
      4 * (Complex.normSq z ^ 2 + Complex.normSq w ^ 2) := by
  let Z : ℝ := Complex.normSq z
  let W : ℝ := Complex.normSq w
  let c : ℝ := (star z * w).re
  have hc : c ^ 2 ≤ Z * W := by
    dsimp only [c, Z, W]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    nlinarith only [sq_nonneg (z.re * w.im - z.im * w.re)]
  have hs : (2 * c + W) ^ 2 ≤ 8 * c ^ 2 + 2 * W ^ 2 := by
    nlinarith only [sq_nonneg (2 * c - W)]
  have hzw : 2 * (Z * W) ≤ Z ^ 2 + W ^ 2 := by
    nlinarith only [sq_nonneg (Z - W)]
  have hR : quarticRemainder z w = Z * W + (2 * c + W) ^ 2 / 2 :=
    quartic_potential_remainder_exact z w
  change quarticRemainder z w ≤ 4 * (Z ^ 2 + W ^ 2)
  nlinarith only [hR, hs, hzw, hc, sq_nonneg Z, sq_nonneg W]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrating the already proved sharp pointwise bound. The hypotheses
ensure these Bochner integrals are integrals of integrable functions,
not the totalized value assigned to a nonintegrable function. -/
theorem integral_quartic_remainder_sharp_bound
    (z w : X → ℂ)
    (hR : Integrable (fun x => quarticRemainder (z x) (w x)) μ)
    (hW : Integrable (fun x => Complex.normSq (w x) ^ 2) μ) :
    (1 / 6 : ℝ) * (∫ x, Complex.normSq (w x) ^ 2 ∂μ) ≤
      ∫ x, quarticRemainder (z x) (w x) ∂μ := by
  have hQ : Integrable (fun x => Complex.normSq (w x) ^ 2 / 6) μ :=
    hW.div_const 6
  calc
    (1 / 6 : ℝ) * (∫ x, Complex.normSq (w x) ^ 2 ∂μ) =
        ∫ x, Complex.normSq (w x) ^ 2 / 6 ∂μ := by
      rw [integral_div]
      ring
    _ ≤ ∫ x, quarticRemainder (z x) (w x) ∂μ :=
      integral_mono hQ hR (fun x =>
        quartic_potential_remainder_sharp_bound (z x) (w x))

/-- Equality holds precisely when the pointwise equality condition holds
almost everywhere. The difference of the two densities is integrable and
nonnegative, so the zero-integral criterion applies to that difference. -/
theorem integral_quartic_remainder_sharp_eq_iff
    (z w : X → ℂ)
    (hR : Integrable (fun x => quarticRemainder (z x) (w x)) μ)
    (hW : Integrable (fun x => Complex.normSq (w x) ^ 2) μ) :
    ((∫ x, quarticRemainder (z x) (w x) ∂μ) =
      (1 / 6 : ℝ) * (∫ x, Complex.normSq (w x) ^ 2 ∂μ)) ↔
      ∀ᵐ x ∂μ, w x = 0 ∨ 3 * z x + w x = 0 := by
  have hQ : Integrable (fun x => Complex.normSq (w x) ^ 2 / 6) μ :=
    hW.div_const 6
  let gap : X → ℝ := fun x =>
    quarticRemainder (z x) (w x) - Complex.normSq (w x) ^ 2 / 6
  have hgap : Integrable gap μ := hR.sub' hQ
  have hnonneg : 0 ≤ gap := by
    intro x
    exact sub_nonneg.mpr (quartic_potential_remainder_sharp_bound (z x) (w x))
  have hInt : (∫ x, gap x ∂μ) =
      (∫ x, quarticRemainder (z x) (w x) ∂μ) -
        (1 / 6 : ℝ) * (∫ x, Complex.normSq (w x) ^ 2 ∂μ) := by
    dsimp only [gap]
    rw [integral_sub hR hQ, integral_div]
    ring
  have hzero := integral_eq_zero_iff_of_nonneg hnonneg hgap
  rw [hInt, sub_eq_zero] at hzero
  constructor
  · intro heq
    have hAE : gap =ᵐ[μ] 0 := hzero.mp heq
    filter_upwards [hAE] with x hx
    have hx' : quarticRemainder (z x) (w x) - Complex.normSq (w x) ^ 2 / 6 = 0 := hx
    exact (quarticRemainder_sharp_eq_iff (z x) (w x)).mp (sub_eq_zero.mp hx')
  · intro hAE
    apply hzero.mpr
    filter_upwards [hAE] with x hx
    change quarticRemainder (z x) (w x) - Complex.normSq (w x) ^ 2 / 6 = 0
    exact sub_eq_zero.mpr ((quarticRemainder_sharp_eq_iff (z x) (w x)).mpr hx)

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_sharp_bound
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_sharp_eq_iff
#print axioms AbrikosovQuarticPotential.quarticRemainder_sharp_eq_iff
#print axioms AbrikosovQuarticPotential.integral_quartic_remainder_sharp_bound
#print axioms AbrikosovQuarticPotential.integral_quartic_remainder_sharp_eq_iff
