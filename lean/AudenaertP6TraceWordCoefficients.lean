import Mathlib

/-!
# Audenaert p = 6: two- and four-letter trace word coefficients

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The indeterminate is a genuine central scalar polynomial variable. We form a
matrix over `Polynomial ℂ`, so its trace is the actual scalar polynomial
whose evaluation at s is `trace ((X + s • Y)^6)`. No commutation of X and Y
is assumed. The coefficient recurrence appends either X or Y on the right;
there are exactly fifteen words with two Y's. Cyclicity is used only inside
trace. The fourth coefficient follows by exchanging X and Y.

Scope: finite square complex matrices, including empty index types. No
Hermiticity, positivity, Schatten bound, or low-exponent claim is needed.
Validation: source-level proof; no Lean/Lake executable is available in this
session. The kernel audit commands at the end have not been executed.
-/

open scoped BigOperators Matrix

namespace AudenaertP6TraceWordCoefficients

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genuine matrix with polynomial entries, representing X + sY. -/
def traceWordPencil (X Y : Matrix ι ι ℂ) : Matrix ι ι (Polynomial ℂ) :=
  fun i j => Polynomial.C (X i j) + Polynomial.C (Y i j) * Polynomial.X

/-- The actual polynomial trace, not a formal list of proposed coefficients. -/
def traceSixPolynomial (X Y : Matrix ι ι ℂ) : Polynomial ℂ :=
  Matrix.trace ((traceWordPencil X Y) ^ 6)

/-- Evaluating the polynomial really gives the sixth trace of X + sY. -/
theorem traceSixPolynomial_eval (X Y : Matrix ι ι ℂ) (s : ℂ) :
    (traceSixPolynomial X Y).eval s = Matrix.trace ((X + s • Y) ^ 6) := by
  have hp : (traceWordPencil X Y).map (Polynomial.evalRingHom s) = X + s • Y := by
    apply Matrix.ext
    intro i j
    change (Polynomial.C (X i j) + Polynomial.C (Y i j) * Polynomial.X).eval s =
      X i j + s * Y i j
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_C_mul,
      Polynomial.eval_X]
    rw [mul_comm (Y i j) s]
  calc
    (traceSixPolynomial X Y).eval s =
        Matrix.trace (((traceWordPencil X Y) ^ 6).map (Polynomial.evalRingHom s)) := by
      change (Polynomial.evalRingHom s) (Matrix.trace ((traceWordPencil X Y) ^ 6)) = _
      exact AddMonoidHom.map_trace (Polynomial.evalRingHom s) _
    _ = _ := by rw [Matrix.map_pow, hp]

/-- Extract an actual coefficient in every matrix entry. -/
private def coeffMatrix (P : Matrix ι ι (Polynomial ℂ)) (k : ℕ) : Matrix ι ι ℂ :=
  fun i j => (P i j).coeff k

private theorem trace_coeffMatrix (P : Matrix ι ι (Polynomial ℂ)) (k : ℕ) :
    (Matrix.trace P).coeff k = Matrix.trace (coeffMatrix P k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Polynomial.finsetSum_coeff, coeffMatrix]

private theorem coeffMatrix_one_zero :
    coeffMatrix (1 : Matrix ι ι (Polynomial ℂ)) 0 = (1 : Matrix ι ι ℂ) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [coeffMatrix, Matrix.one_apply, hij]

private theorem coeffMatrix_one_succ (k : ℕ) :
    coeffMatrix (1 : Matrix ι ι (Polynomial ℂ)) (k + 1) = (0 : Matrix ι ι ℂ) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [coeffMatrix, Matrix.one_apply, hij, Polynomial.coeff_one]

/-- Appending the last letter X preserves the constant coefficient; a final
Y contributes a positive power of the central indeterminate. -/
private theorem coeffMatrix_mul_pencil_zero
    (P : Matrix ι ι (Polynomial ℂ)) (X Y : Matrix ι ι ℂ) :
    coeffMatrix (P * traceWordPencil X Y) 0 = coeffMatrix P 0 * X := by
  apply Matrix.ext
  intro i j
  simp only [coeffMatrix, traceWordPencil, Matrix.mul_apply,
    Polynomial.finsetSum_coeff, mul_add, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C, add_zero]

/-- The exact last-letter coefficient recurrence, using the actual matrix
product and polynomial coefficient rules. Matrix order is preserved. -/
private theorem coeffMatrix_mul_pencil_succ
    (P : Matrix ι ι (Polynomial ℂ)) (X Y : Matrix ι ι ℂ) (k : ℕ) :
    coeffMatrix (P * traceWordPencil X Y) (k + 1) =
      coeffMatrix P (k + 1) * X + coeffMatrix P k * Y := by
  apply Matrix.ext
  intro i j
  simp only [coeffMatrix, traceWordPencil, Matrix.mul_apply, Matrix.add_apply,
    Polynomial.finsetSum_coeff, mul_add, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Finset.sum_add_distrib]

/-- Word sum with d letters and k occurrences of Y, given by appending a
last letter. The empty word is the identity; impossible counts are zero. -/
private def wordCoefficient (X Y : Matrix ι ι ℂ) : ℕ → ℕ → Matrix ι ι ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, 0 => wordCoefficient X Y d 0 * X
  | d + 1, k + 1 => wordCoefficient X Y d (k + 1) * X + wordCoefficient X Y d k * Y

/-- The recursive word sum is proved to be the true coefficient. -/
private theorem coeffMatrix_pow_eq_words (X Y : Matrix ι ι ℂ) (d k : ℕ) :
    coeffMatrix ((traceWordPencil X Y) ^ d) k = wordCoefficient X Y d k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero =>
      simpa only [pow_zero, wordCoefficient] using (coeffMatrix_one_zero (ι := ι))
    | succ k =>
      simpa only [pow_zero, wordCoefficient] using (coeffMatrix_one_succ (ι := ι) k)
  | succ d ih =>
    cases k with
    | zero =>
      rw [pow_succ, coeffMatrix_mul_pencil_zero, ih 0, wordCoefficient]
    | succ k =>
      rw [pow_succ, coeffMatrix_mul_pencil_succ, ih (k + 1), ih k, wordCoefficient]

set_option maxHeartbeats 2000000 in
/-- The fifteen distinct words, indexed by the three X-run lengths with
sum four. Grouped by the middle run length j = 0,1,2,3,4. -/
private theorem wordCoefficient_six_two (X Y : Matrix ι ι ℂ) :
    wordCoefficient X Y 6 2 =
      (X^0 * Y * X^0 * Y * X^4) +
      (X^1 * Y * X^0 * Y * X^3) +
      (X^2 * Y * X^0 * Y * X^2) +
      (X^3 * Y * X^0 * Y * X^1) +
      (X^4 * Y * X^0 * Y * X^0) +
      (X^0 * Y * X^1 * Y * X^3) +
      (X^1 * Y * X^1 * Y * X^2) +
      (X^2 * Y * X^1 * Y * X^1) +
      (X^3 * Y * X^1 * Y * X^0) +
      (X^0 * Y * X^2 * Y * X^2) +
      (X^1 * Y * X^2 * Y * X^1) +
      (X^2 * Y * X^2 * Y * X^0) +
      (X^0 * Y * X^3 * Y * X^1) +
      (X^1 * Y * X^3 * Y * X^0) +
      (X^0 * Y * X^4 * Y * X^0) := by
  simp only [wordCoefficient, zero_mul, one_mul, add_zero, zero_add]
  noncomm_ring

set_option maxHeartbeats 2000000 in
/-- Exchanging the letters exchanges the counts two and four. This checks
only the finite word enumeration, not a second trace expansion. -/
private theorem wordCoefficient_six_four_swap (X Y : Matrix ι ι ℂ) :
    wordCoefficient X Y 6 4 = wordCoefficient Y X 6 2 := by
  simp only [wordCoefficient, zero_mul, one_mul, add_zero, zero_add]
  noncomm_ring

/-- Move the initial X-run to the end by rectangular trace cyclicity. -/
private theorem trace_two_Y_word (X Y : Matrix ι ι ℂ) (i j k : ℕ) :
    Matrix.trace (X ^ i * Y * X ^ j * Y * X ^ k) =
      Matrix.trace (Y * X ^ j * Y * X ^ (k + i)) := by
  calc
    _ = Matrix.trace (X ^ i * ((Y * X ^ j * Y) * X ^ k)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((Y * X ^ j * Y) * X ^ k) * X ^ i) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Y * X ^ j * Y) * X ^ (k + i)) := by
      rw [Matrix.mul_assoc (Y * X ^ j * Y) (X ^ k) (X ^ i), ← pow_add]

/-- Cyclic exchange of the two Y-starting runs. -/
private theorem trace_two_Y_cycle (X Y : Matrix ι ι ℂ) (j k : ℕ) :
    Matrix.trace (Y * X ^ j * Y * X ^ k) =
      Matrix.trace (Y * X ^ k * Y * X ^ j) := by
  calc
    _ = Matrix.trace ((Y * X ^ j) * (Y * X ^ k)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Y * X ^ k) * (Y * X ^ j)) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

set_option maxHeartbeats 2000000 in
/-- Coefficient of s^2 in the actual sixth-trace polynomial. The fifteen
words first give multiplicities 5,4,3,2,1; the equalities for complementary
middle lengths make these equivalent to three copies of all five traces. -/
theorem trace_six_coeff_two (X Y : Matrix ι ι ℂ) :
    (traceSixPolynomial X Y).coeff 2 =
      3 * ∑ j ∈ Finset.range 5, Matrix.trace (Y * X ^ j * Y * X ^ (4 - j)) := by
  rw [traceSixPolynomial, trace_coeffMatrix, coeffMatrix_pow_eq_words,
    wordCoefficient_six_two]
  simp only [Matrix.trace_add, trace_two_Y_word]
  have h04 := trace_two_Y_cycle X Y 0 4
  have h13 := trace_two_Y_cycle X Y 1 3
  norm_num [Finset.sum_range_succ] at h04 h13 ⊢
  simp only [h04, h13]
  ring

/-- Coefficient of s^4, obtained from the two-letter result with X,Y
exchanged. This retains the original noncommutative matrix products. -/
theorem trace_six_coeff_four (X Y : Matrix ι ι ℂ) :
    (traceSixPolynomial X Y).coeff 4 =
      3 * ∑ j ∈ Finset.range 5, Matrix.trace (X * Y ^ j * X * Y ^ (4 - j)) := by
  calc
    (traceSixPolynomial X Y).coeff 4 = (traceSixPolynomial Y X).coeff 2 := by
      simp only [traceSixPolynomial, trace_coeffMatrix, coeffMatrix_pow_eq_words,
        wordCoefficient_six_four_swap]
    _ = _ := trace_six_coeff_two Y X

end

end AudenaertP6TraceWordCoefficients

#print axioms AudenaertP6TraceWordCoefficients.traceSixPolynomial_eval
#print axioms AudenaertP6TraceWordCoefficients.trace_six_coeff_two
#print axioms AudenaertP6TraceWordCoefficients.trace_six_coeff_four
