import AudenaertP6SharpScalarABD

/-!
# Audenaert p = 6: strictness and equality for real PSD scalar blocks

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Import the existing `scalarBlock`, `scalarSixthExcess`, and `h` from
`AudenaertP6SharpScalarABD`. The earlier trace computations specialize the
entries to a=d=1 or a=-d=1; their matrix-power helper is private. Here the
same actual 2-by-2 trace calculation is performed with arbitrary a,b,d.
No replacement excess, abstract scalar trace hypothesis, or general matrix
claim is used. The real scalar PSD constraints are a,d >= 0 and b^2 <= ad.

Validation: source review and independent exact symbolic expansion only.
Lean/Lake is not installed in the delivery environment; kernel compilation
and the following dependency audits have not been executed successfully.
-/

open scoped BigOperators Matrix

namespace AudenaertP6PSDScalarEquality

noncomputable section

open AudenaertP6SharpScalarABD (scalarBlock scalarSixthExcess h)

set_option maxHeartbeats 2000000 in
/-- Exact sixth-trace excess of the imported real symmetric 2-by-2 matrix,
    with no restriction on its three entries. -/
theorem scalarSixthExcess_exact (a b d : ℝ) :
    scalarSixthExcess a b d =
      6 * b^2 * h a d + 3 * b^4 * (3*a^2 + 4*a*d + 3*d^2) := by
  let H := scalarBlock a b d
  have hpow : H^6 = H*H*H*H*H*H := by
    calc
      H^6 = H^5 * H := pow_succ H 5
      _ = _ := by rw [pow_succ H 4, pow_succ H 3, pow_succ H 2, pow_two]
  change Matrix.trace (H^6) - a^6 - d^6 - 2*b^6 =
    6*b^2*h a d + 3*b^4*(3*a^2+4*a*d+3*d^2)
  rw [hpow, Matrix.trace_fin_two]
  dsimp only [H]
  norm_num [scalarBlock, h, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The exact nonnegative decomposition on PSD scalar blocks. The identity
    itself holds for every real a,b,d. -/
theorem scalarSixthExcess_residual_sos (a b d : ℝ) :
    scalarSixthExcess a b d - 30*a^2*b^2*d^2 =
      6*b^2*((a^2-d^2)^2 + a*d*(a-d)^2) +
      3*b^4*(3*(a-d)^2 + 10*a*d) := by
  rw [scalarSixthExcess_exact]
  unfold h
  ring

/-- Both summands in the residual are nonnegative whenever a,d >= 0.
    The determinant constraint is not needed for this non-strict bound. -/
theorem scalarSixthExcess_residual_nonneg (a b d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ scalarSixthExcess a b d - 30*a^2*b^2*d^2 := by
  rw [scalarSixthExcess_residual_sos]
  positivity

/-- On the actual scalar PSD parameter region, nonzero b forces ad > 0.
    Consequently the fourth-order term is strictly positive. -/
theorem scalarSixthExcess_residual_pos (a b d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hPSD : b^2 ≤ a*d) (hb : b ≠ 0) :
    0 < scalarSixthExcess a b d - 30*a^2*b^2*d^2 := by
  rw [scalarSixthExcess_residual_sos]
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  have had : 0 < a*d := hb2.trans_le hPSD
  have hb4 : 0 < b^4 := by
    rw [show b^4 = b^2*b^2 by ring]
    exact mul_pos hb2 hb2
  have hfirst : 0 ≤ 6*b^2*((a^2-d^2)^2+a*d*(a-d)^2) := by
    positivity
  have hfactor : 0 < 3*(a-d)^2+10*a*d := by
    nlinarith only [sq_nonneg (a-d), had]
  have hsecond : 0 < 3*b^4*(3*(a-d)^2+10*a*d) :=
    mul_pos (mul_pos (by norm_num) hb4) hfactor
  linarith only [hfirst, hsecond]

/-- The requested scalar equality criterion includes the degenerate PSD
    cases a=0 or d=0, where the determinant constraint forces b=0. -/
theorem scalarSixthExcess_residual_eq_zero_iff (a b d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hPSD : b^2 ≤ a*d) :
    scalarSixthExcess a b d - 30*a^2*b^2*d^2 = 0 ↔ b = 0 := by
  constructor
  · intro heq
    by_contra hb
    have hp := scalarSixthExcess_residual_pos a b d ha hd hPSD hb
    rw [heq] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  · intro hb
    rw [scalarSixthExcess_residual_sos, hb]
    norm_num

/-- Equivalently, equality in the sharp scalar 30 bound occurs precisely
    when the off-diagonal entry vanishes. -/
theorem scalarSixthExcess_eq_thirty_iff (a b d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hPSD : b^2 ≤ a*d) :
    scalarSixthExcess a b d = 30*a^2*b^2*d^2 ↔ b = 0 := by
  rw [← sub_eq_zero]
  exact scalarSixthExcess_residual_eq_zero_iff a b d ha hd hPSD

end
end AudenaertP6PSDScalarEquality

#print axioms AudenaertP6PSDScalarEquality.scalarSixthExcess_exact
#print axioms AudenaertP6PSDScalarEquality.scalarSixthExcess_residual_sos
#print axioms AudenaertP6PSDScalarEquality.scalarSixthExcess_residual_nonneg
#print axioms AudenaertP6PSDScalarEquality.scalarSixthExcess_residual_pos
#print axioms AudenaertP6PSDScalarEquality.scalarSixthExcess_residual_eq_zero_iff
#print axioms AudenaertP6PSDScalarEquality.scalarSixthExcess_eq_thirty_iff
