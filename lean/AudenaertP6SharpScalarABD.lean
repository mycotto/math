import Mathlib

/-!
# Audenaert p = 6: scalar polynomial bounds and sharpness witnesses

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This module uses actual real 2-by-2 matrices. Its scalar excess is
`trace(H^6) - a^6 - d^6 - 2*b^6`, where H = [[a,b],[b,d]].
The numerator in the witness is `(a*b*d)^2`.
The two examples prove arbitrarily close ratios from below, not a
matrix inequality or a claim about other Schatten exponents.
Status: source-level proof; Lean and the kernel audit have not been run.
-/

open scoped BigOperators Matrix

namespace AudenaertP6SharpScalarABD

noncomputable section

/-- The actual fourth-degree scalar polynomial. -/
def h (s t : ℝ) : ℝ := s^4 + s^3*t + s^2*t^2 + s*t^3 + t^4

/-- Hermitian-sign scalar bound, via an exact sum of squares. -/
theorem h_ge_sq_product (s t : ℝ) : s^2*t^2 ≤ h s t := by
  have hid : h s t - s^2*t^2 =
      (s+t)^2 * ((s-t/2)^2 + 3*t^2/4) := by
    unfold h
    ring
  have hn : 0 ≤ (s+t)^2 * ((s-t/2)^2 + 3*t^2/4) := by positivity
  linarith only [hid, hn]

/-- Nonnegative-sign scalar bound, with the additional four copies. -/
theorem h_ge_five_sq_product (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    5*s^2*t^2 ≤ h s t := by
  have hid : h s t - 5*s^2*t^2 =
      (s^2-t^2)^2 + (s*t)*(s-t)^2 := by
    unfold h
    ring
  have hn : 0 ≤ (s^2-t^2)^2 + (s*t)*(s-t)^2 := by positivity
  linarith only [hid, hn]

/-- Real scalar blocks assembled into an actual two-by-two matrix. -/
def scalarBlock (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then b else d)

/-- Remove the diagonal sixth powers and both off-diagonal sixth powers. -/
def scalarSixthExcess (a b d : ℝ) : ℝ :=
  Matrix.trace (scalarBlock a b d ^ 6) - a^6 - d^6 - 2*b^6

theorem scalarBlock_hermitian (a b d : ℝ) : (scalarBlock a b d).IsHermitian := by
  change (scalarBlock a b d)ᴴ = scalarBlock a b d
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scalarBlock, Matrix.conjTranspose_apply]

private theorem pow_six_eq (H : Matrix (Fin 2) (Fin 2) ℝ) :
    H^6 = H*H*H*H*H*H := by
  calc
    H^6 = H^5 * H := pow_succ H 5
    _ = _ := by rw [pow_succ H 4, pow_succ H 3, pow_succ H 2, pow_two]

set_option maxHeartbeats 1500000 in
/-- Actual matrix sixth trace, with D = -1. -/
theorem scalarSixthExcess_minus (e : ℝ) :
    scalarSixthExcess 1 e (-1) = 6*e^2*(1+e^2) := by
  unfold scalarSixthExcess
  rw [pow_six_eq, Matrix.trace_fin_two]
  norm_num [scalarBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

set_option maxHeartbeats 1500000 in
/-- Actual matrix sixth trace, with D = 1. -/
theorem scalarSixthExcess_plus (e : ℝ) :
    scalarSixthExcess 1 e 1 = 30*e^2*(1+e^2) := by
  unfold scalarSixthExcess
  rw [pow_six_eq, Matrix.trace_fin_two]
  norm_num [scalarBlock, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The second family really is PSD for 0 <= e <= 1, by an actual Gram factor. -/
theorem scalarBlock_plus_psd (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (scalarBlock 1 e 1).PosSemidef := by
  have hr : 0 ≤ 1-e^2 := by
    nlinarith only [he1, mul_nonneg he0 (sub_nonneg.mpr he1)]
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => if i = 0 then (if j = 0 then 1 else e)
      else (if j = 0 then 0 else Real.sqrt (1-e^2))
  have hs : Real.sqrt (1-e^2) * Real.sqrt (1-e^2) = 1-e^2 := by
    simpa only [pow_two] using Real.sq_sqrt hr
  have hC : Cᴴ * C = scalarBlock 1 e 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, star_trivial]
    fin_cases i <;> fin_cases j <;> norm_num [C, scalarBlock, hs] <;> nlinarith [hs]
  rw [← hC]
  exact Matrix.posSemidef_conjTranspose_mul_self C

/-- Choose a strictly positive e < 1 for every proposed smaller coefficient.
The right inequality also shows that each ratio approaches from below. -/
private theorem scalar_family_approach (N c : ℝ) (hN : 0 < N)
    (hc : c < 1/N) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      c*(N*e^2*(1+e^2)) < e^2 ∧
      e^2 < (1/N)*(N*e^2*(1+e^2)) := by
  have hcn : c*N < 1 := (lt_div_iff₀ hN).mp hc
  let e : ℝ := min (1/2) ((1-c*N)/2)
  have he : 0 < e := lt_min (by norm_num) (by linarith only [hcn])
  have hehalf : e ≤ 1/2 := min_le_left _ _
  have hegap : e ≤ (1-c*N)/2 := min_le_right _ _
  have he1 : e < 1 := by linarith only [hehalf]
  have hesq_le : e^2 ≤ e := by
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he1.le)]
  have hesq_gap : e^2 < 1-c*N := by
    linarith only [hesq_le, hegap, hcn]
  have hmul : c*N*e^2 ≤ e^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcn.le (sq_nonneg e)
  have hprod : c*N*(1+e^2) < 1 := by
    nlinarith only [hmul, hesq_gap]
  have hesq : 0 < e^2 := pow_pos he 2
  refine ⟨e, he, he1, ?_, ?_⟩
  · calc
      c*(N*e^2*(1+e^2)) = (c*N*(1+e^2))*e^2 := by ring
      _ < 1*e^2 := mul_lt_mul_of_pos_right hprod hesq
      _ = e^2 := one_mul _
  · calc
      e^2 = e^2*1 := by ring
      _ < e^2*(1+e^2) := mul_lt_mul_of_pos_left (by linarith only [hesq]) hesq
      _ = (1/N)*(N*e^2*(1+e^2)) := by
        field_simp [ne_of_gt hN] <;> ring

/-- For every c < 1/6 the actual Hermitian family has a ratio strictly
between c and 1/6, with a positive denominator. -/
theorem scalar_minus_approaches_one_sixth (c : ℝ) (hc : c < 1/6) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ (scalarBlock 1 e (-1)).IsHermitian ∧
      0 < scalarSixthExcess 1 e (-1) ∧
      c < (1*e*(-1))^2 / scalarSixthExcess 1 e (-1) ∧
      (1*e*(-1))^2 / scalarSixthExcess 1 e (-1) < 1/6 := by
  obtain ⟨e, he, he1, hlow, hupp⟩ := scalar_family_approach 6 c (by norm_num) hc
  have hE : 0 < scalarSixthExcess 1 e (-1) := by
    rw [scalarSixthExcess_minus]
    positivity
  have hnum : (1*e*(-1))^2 = e^2 := by ring
  refine ⟨e, he, he1, scalarBlock_hermitian 1 e (-1), hE, ?_, ?_⟩
  · apply (lt_div_iff₀ hE).2
    rw [scalarSixthExcess_minus, hnum]
    exact hlow
  · apply (div_lt_iff₀ hE).2
    rw [scalarSixthExcess_minus, hnum]
    exact hupp

/-- For every c < 1/30 the actual PSD family has a ratio strictly
between c and 1/30, with a positive denominator. -/
theorem scalar_plus_approaches_one_thirtieth (c : ℝ) (hc : c < 1/30) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ (scalarBlock 1 e 1).PosSemidef ∧
      0 < scalarSixthExcess 1 e 1 ∧
      c < (1*e*1)^2 / scalarSixthExcess 1 e 1 ∧
      (1*e*1)^2 / scalarSixthExcess 1 e 1 < 1/30 := by
  obtain ⟨e, he, he1, hlow, hupp⟩ := scalar_family_approach 30 c (by norm_num) hc
  have hE : 0 < scalarSixthExcess 1 e 1 := by
    rw [scalarSixthExcess_plus]
    positivity
  have hnum : (1*e*1)^2 = e^2 := by ring
  refine ⟨e, he, he1, scalarBlock_plus_psd e he.le he1.le, hE, ?_, ?_⟩
  · apply (lt_div_iff₀ hE).2
    rw [scalarSixthExcess_plus, hnum]
    exact hlow
  · apply (div_lt_iff₀ hE).2
    rw [scalarSixthExcess_plus, hnum]
    exact hupp

end
end AudenaertP6SharpScalarABD

#print axioms AudenaertP6SharpScalarABD.h_ge_sq_product
#print axioms AudenaertP6SharpScalarABD.h_ge_five_sq_product
#print axioms AudenaertP6SharpScalarABD.scalarBlock_hermitian
#print axioms AudenaertP6SharpScalarABD.scalarSixthExcess_minus
#print axioms AudenaertP6SharpScalarABD.scalarSixthExcess_plus
#print axioms AudenaertP6SharpScalarABD.scalarBlock_plus_psd
#print axioms AudenaertP6SharpScalarABD.scalar_minus_approaches_one_sixth
#print axioms AudenaertP6SharpScalarABD.scalar_plus_approaches_one_thirtieth
