import AbrikosovQuarticPotentialRemainder

/-!
# Abrikosov v2, §13: sharp pointwise quartic remainder bound

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Direct prerequisite: AbrikosovQuarticPotentialRemainder.lean.
Build that module first and put its .olean on the Lean module search path.

This module uses the exact remainder from the preceding module and the
actual complex conjugation and Complex.normSq. It proves the sharp scalar
bound, with its full equality classification (including w = 0).
No fixed-disc coercivity or other analytical conclusion is asserted.
Kernel audit commands are included below.
-/

namespace AbrikosovQuarticPotential

/-- A completed-square identity for the excess above the sharp bound.
The factor 9 lets us use 3*z+w without complex division in the algebra. -/
theorem quartic_potential_remainder_sharp_identity (z w : ℂ) :
    (Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
      2 * Complex.normSq z * (star z * w).re) - Complex.normSq w ^ 2 / 6 =
      (Complex.normSq w * Complex.normSq (3 * z + w) +
        2 * (3 * (star z * w).re + Complex.normSq w) ^ 2) / 9 := by
  rw [quartic_potential_remainder_exact z w]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The universal lower bound, with no nonzero hypothesis on either input. -/
theorem quartic_potential_remainder_sharp_bound (z w : ℂ) :
    Complex.normSq w ^ 2 / 6 ≤
      Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
        2 * Complex.normSq z * (star z * w).re := by
  have hid := quartic_potential_remainder_sharp_identity z w
  have hp : 0 ≤ Complex.normSq w * Complex.normSq (3 * z + w) :=
    mul_nonneg (Complex.normSq_nonneg w) (Complex.normSq_nonneg _)
  have hq : 0 ≤ 2 * (3 * (star z * w).re + Complex.normSq w) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hn := div_nonneg (add_nonneg hp hq) (by norm_num : (0 : ℝ) ≤ 9)
  linarith only [hid, hn]

/-- Full equality classification: if w vanishes, every z gives equality;
otherwise the unique equality point is z = -w/3. -/
theorem quartic_potential_remainder_sharp_eq_iff (z w : ℂ) :
    (Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
      2 * Complex.normSq z * (star z * w).re = Complex.normSq w ^ 2 / 6) ↔
        w = 0 ∨ z = -w / 3 := by
  have hid := quartic_potential_remainder_sharp_identity z w
  constructor
  · intro heq
    by_cases hw : w = 0
    · exact Or.inl hw
    · right
      have hp : 0 ≤ Complex.normSq w * Complex.normSq (3 * z + w) :=
        mul_nonneg (Complex.normSq_nonneg w) (Complex.normSq_nonneg _)
      have hq : 0 ≤ 2 * (3 * (star z * w).re + Complex.normSq w) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      have hprod : Complex.normSq w * Complex.normSq (3 * z + w) = 0 := by
        linarith only [hid, heq, hp, hq]
      have hwSq : Complex.normSq w ≠ 0 :=
        fun h => hw (Complex.normSq_eq_zero.mp h)
      have hz : 3 * z + w = 0 := Complex.normSq_eq_zero.mp
        ((mul_eq_zero.mp hprod).resolve_left hwSq)
      apply (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).2
      calc
        z * 3 = (3 * z + w) - w := by ring
        _ = -w := by rw [hz, zero_sub]
  · rintro (hw | hz)
    · subst w
      simp [Complex.normSq_apply]
    · have hzmul : z * 3 = -w :=
        (eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)).1 hz
      have hz0 : 3 * z + w = 0 := by
        rw [mul_comm (3 : ℂ) z, hzmul, neg_add_cancel]
      -- Both squares vanish; the second is a real part of the first
      -- vector equation paired with w.
      have ht : (star (3 * z + w) * w).re =
          3 * (star z * w).re + Complex.normSq w := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      simp only [hz0, star_zero, zero_mul, Complex.zero_re] at ht
      have hright :
          (Complex.normSq w * Complex.normSq (3 * z + w) +
            2 * (3 * (star z * w).re + Complex.normSq w) ^ 2) / 9 = 0 := by
        rw [hz0, ← ht]
        simp [Complex.normSq_apply]
      exact sub_eq_zero.mp (hid.trans hright)

/-- Nonzero increments have exactly one equality point. -/
theorem quartic_potential_remainder_sharp_eq_iff_of_ne_zero
    (z w : ℂ) (hw : w ≠ 0) :
    (Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
      2 * Complex.normSq z * (star z * w).re = Complex.normSq w ^ 2 / 6) ↔
        z = -w / 3 := by
  simpa only [hw, false_or] using quartic_potential_remainder_sharp_eq_iff z w

/-- Any proposed larger coefficient fails on the same nonzero increment,
at the explicitly determined equality point. This proves sharpness. -/
theorem quartic_potential_remainder_sharp_optimal (w : ℂ) (hw : w ≠ 0)
    (c : ℝ) (hc : (1 / 6 : ℝ) < c) :
    let z : ℂ := -w / 3
    Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
      2 * Complex.normSq z * (star z * w).re < c * Complex.normSq w ^ 2 := by
  dsimp only
  rw [(quartic_potential_remainder_sharp_eq_iff_of_ne_zero (-w / 3) w hw).2 rfl]
  have hwpos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have h := mul_lt_mul_of_pos_right hc (pow_pos hwpos 2)
  calc
    Complex.normSq w ^ 2 / 6 = (1 / 6 : ℝ) * Complex.normSq w ^ 2 := by ring
    _ < c * Complex.normSq w ^ 2 := h

end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_exact
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_sharp_identity
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_sharp_bound
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_sharp_eq_iff
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_sharp_eq_iff_of_ne_zero
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_sharp_optimal
