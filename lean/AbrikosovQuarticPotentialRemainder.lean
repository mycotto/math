import Mathlib

/-!
# Abrikosov v2, §13: quartic potential remainder

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The identity is taken exactly from the requested formula. This is a
pointwise complex-algebra result, not a fixed-disc coercivity theorem.
No real-coordinate representation of the complex numbers is assumed:
`Complex.normSq` and the actual complex conjugation (`star`) are used.
The commands at the end audit the three declarations.
-/

namespace AbrikosovQuarticPotential

/-- Exact remainder of the first-order expansion of |z|^4/2.
Here `star z` is complex conjugation and `Complex.normSq z` is |z|^2. -/
theorem quartic_potential_remainder_exact (z w : ℂ) :
    Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
        2 * Complex.normSq z * (star z * w).re =
      Complex.normSq z * Complex.normSq w +
        (2 * (star z * w).re + Complex.normSq w) ^ 2 / 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Both terms in the exact remainder are nonnegative. -/
theorem quartic_potential_remainder_nonneg (z w : ℂ) :
    0 ≤ Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
      2 * Complex.normSq z * (star z * w).re := by
  rw [quartic_potential_remainder_exact]
  exact add_nonneg
    (mul_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg w))
    (div_nonneg (sq_nonneg _) (by norm_num))

/-- Equality occurs exactly when the increment w vanishes, even at z = 0.
The zero-product case z = 0 must also use the second square. -/
theorem quartic_potential_remainder_eq_zero_iff (z w : ℂ) :
    (Complex.normSq (z + w) ^ 2 / 2 - Complex.normSq z ^ 2 / 2 -
        2 * Complex.normSq z * (star z * w).re = 0) ↔ w = 0 := by
  rw [quartic_potential_remainder_exact]
  constructor
  · intro h
    have hp : 0 ≤ Complex.normSq z * Complex.normSq w :=
      mul_nonneg (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)
    have hq : 0 ≤ (2 * (star z * w).re + Complex.normSq w) ^ 2 / 2 :=
      div_nonneg (sq_nonneg _) (by norm_num)
    have hprod : Complex.normSq z * Complex.normSq w = 0 := by
      linarith only [h, hp, hq]
    have hsquare : (2 * (star z * w).re + Complex.normSq w) ^ 2 = 0 := by
      linarith only [h, hp, hq]
    rcases mul_eq_zero.mp hprod with hz | hw
    · have hz0 : z = 0 := Complex.normSq_eq_zero.mp hz
      subst z
      have hwsq : Complex.normSq w ^ 2 = 0 := by
        simpa only [star_zero, zero_mul, Complex.zero_re, mul_zero, zero_add]
          using hsquare
      rw [pow_two] at hwsq
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hwsq).elim id id)
    · exact Complex.normSq_eq_zero.mp hw
  · intro hw
    subst w
    simp [Complex.normSq_apply]

end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_exact
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_nonneg
#print axioms AbrikosovQuarticPotential.quartic_potential_remainder_eq_zero_iff
