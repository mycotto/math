import AudenaertP4DiagonalBlocks

/-!
# Audenaert p = 6: Frobenius sum of squares for commuting left/right multiplication

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: `AudenaertP4DiagonalBlocks` (mycotto/math, blob
 d1414d86cbde137d1e596b265368bb72dad404f9), using its actual
 `frobeniusSq` and `re_trace_mul_adjoint`.

For Hermitian Y and arbitrary complex X, L and R mean actual left and
right multiplication by Y. Their compositions give the three squares.
No Hermiticity assumption is made on X. All trace rotations are made
inside trace; no commutation between X and Y is used.

Validation: see the pinned local compilation and axiom audit.
This module establishes only the stated Gram/SOS identity.
-/

open scoped BigOperators Matrix

namespace AudenaertP6CommutingGramSOS

noncomputable section

open AudenaertP4 (frobeniusSq re_trace_mul_adjoint)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual left and right multiplication by the same matrix. -/
def leftMul (Y X : Matrix ι ι ℂ) : Matrix ι ι ℂ := Y * X

def rightMul (Y X : Matrix ι ι ℂ) : Matrix ι ι ℂ := X * Y

def leftPlusRight (Y X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  leftMul Y X + rightMul Y X

def leftMinusRight (Y X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  leftMul Y X - rightMul Y X

/-- Commutation is associativity, not commutation of X and Y. -/
theorem left_right_commute (Y X : Matrix ι ι ℂ) :
    leftMul Y (rightMul Y X) = rightMul Y (leftMul Y X) := by
  exact (Matrix.mul_assoc Y X Y).symm

/-- The real Frobenius pairing, using the actual complex trace. -/
def gramPair (U V : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (Uᴴ * V)).re

private theorem gramPair_self (U : Matrix ι ι ℂ) :
    gramPair U U = frobeniusSq U := by
  calc
    gramPair U U = (Matrix.trace (U * Uᴴ)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm Uᴴ U)
    _ = frobeniusSq U := re_trace_mul_adjoint U

private theorem gramPair_symm (U V : Matrix ι ι ℂ) :
    gramPair U V = gramPair V U := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (Uᴴ * V))
  simpa only [gramPair, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_re]
    using h.symm

private theorem gramPair_add_left (U V W : Matrix ι ι ℂ) :
    gramPair (U + V) W = gramPair U W + gramPair V W := by
  simp only [gramPair, Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.trace_add, Complex.add_re]

private theorem gramPair_add_right (U V W : Matrix ι ι ℂ) :
    gramPair U (V + W) = gramPair U V + gramPair U W := by
  simp only [gramPair, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private theorem gramPair_sub_left (U V W : Matrix ι ι ℂ) :
    gramPair (U - V) W = gramPair U W - gramPair V W := by
  simp only [gramPair, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re]

private theorem gramPair_sub_right (U V W : Matrix ι ι ℂ) :
    gramPair U (V - W) = gramPair U V - gramPair U W := by
  simp only [gramPair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- Actual trace pairing for two words of the form Y^a X Y^b.
    The leading Y^b is moved to the end by rectangular trace cyclicity. -/
theorem gramPair_powers (X Y : Matrix ι ι ℂ) (hY : Y.IsHermitian)
    (a b c d : ℕ) :
    gramPair (Y^a * X * Y^b) (Y^c * X * Y^d) =
      (Matrix.trace (Xᴴ * Y^(a+c) * X * Y^(d+b))).re := by
  calc
    gramPair (Y^a * X * Y^b) (Y^c * X * Y^d) =
        (Matrix.trace (Y^b * (Xᴴ * (Y^a * Y^c) * X * Y^d))).re := by
      simp only [gramPair, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_pow, hY.eq, Matrix.mul_assoc]
    _ = (Matrix.trace ((Xᴴ * (Y^a * Y^c) * X * Y^d) * Y^b)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm (Y^b)
        (Xᴴ * (Y^a * Y^c) * X * Y^d))
    _ = (Matrix.trace (Xᴴ * Y^(a+c) * X * Y^(d+b))).re := by
      simp only [pow_add, Matrix.mul_assoc]

/-- Expand the three actual Frobenius squares via the symmetric real pairing.
    Writing V + V rather than a scalar multiple avoids an extra scalar lemma. -/
private theorem three_squares_expand (U V W : Matrix ι ι ℂ) :
    5 * frobeniusSq (U + V + V + W) +
      10 * frobeniusSq (U - W) + frobeniusSq (U - V - V + W) =
      16 * gramPair U U + 24 * gramPair V V + 16 * gramPair W W +
        16 * gramPair U V + 16 * gramPair V W - 8 * gramPair U W := by
  have hvu : gramPair V U = gramPair U V := gramPair_symm V U
  have hwu : gramPair W U = gramPair U W := gramPair_symm W U
  have hwv : gramPair W V = gramPair V W := gramPair_symm W V
  simp only [← gramPair_self, gramPair_add_left, gramPair_add_right,
    gramPair_sub_left, gramPair_sub_right, hvu, hwu, hwv] <;> ring

/-- The requested SOS identity for actual square complex matrices.
    The three arguments on the right are, respectively,
    (L+R)^2 X, (L+R)(L-R) X, and (L-R)^2 X, where L/R are the
    explicitly defined multiplication functions above. -/
theorem trace_fourth_word_gram_sos (X Y : Matrix ι ι ℂ)
    (hY : Y.IsHermitian) :
    ((3 : ℂ) * ∑ j ∈ Finset.range 5,
      Matrix.trace (Xᴴ * Y^j * X * Y^(4-j))).re =
      (3 / 16 : ℝ) *
        (5 * frobeniusSq (leftPlusRight Y (leftPlusRight Y X)) +
          10 * frobeniusSq (leftPlusRight Y (leftMinusRight Y X)) +
          frobeniusSq (leftMinusRight Y (leftMinusRight Y X))) := by
  let U : Matrix ι ι ℂ := Y^2 * X
  let V : Matrix ι ι ℂ := Y * X * Y
  let W : Matrix ι ι ℂ := X * Y^2
  let t : ℕ → ℝ := fun j => (Matrix.trace (Xᴴ * Y^j * X * Y^(4-j))).re

  have hp : leftPlusRight Y (leftPlusRight Y X) = U + V + V + W := by
    simp only [leftPlusRight, leftMul, rightMul, U, V, W, pow_two,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] <;> abel
  have hm : leftPlusRight Y (leftMinusRight Y X) = U - W := by
    simp only [leftPlusRight, leftMinusRight, leftMul, rightMul, U, V, W,
      pow_two, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] <;> abel
  have hn : leftMinusRight Y (leftMinusRight Y X) = U - V - V + W := by
    simp only [leftMinusRight, leftMul, rightMul, U, V, W, pow_two,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    <;> abel

  -- The six actual real pairings give the five word traces; the middle
  -- pairing occurs twice, since <U,W> = <V,V>.
  have huu : gramPair U U = t 4 := by
    simpa [U, t] using gramPair_powers X Y hY 2 0 2 0
  have hvv : gramPair V V = t 2 := by
    simpa [V, t] using gramPair_powers X Y hY 1 1 1 1
  have hww : gramPair W W = t 0 := by
    simpa [W, t] using gramPair_powers X Y hY 0 2 0 2
  have huv : gramPair U V = t 3 := by
    simpa [U, V, t] using gramPair_powers X Y hY 2 0 1 1
  have hvw : gramPair V W = t 1 := by
    simpa [V, W, t] using gramPair_powers X Y hY 1 1 0 2
  have huw : gramPair U W = t 2 := by
    simpa [U, W, t] using gramPair_powers X Y hY 2 0 0 2

  have hsos := three_squares_expand U V W
  rw [huu, hvv, hww, huv, hvw, huw] at hsos
  have hsum :
      (∑ j ∈ Finset.range 5, Matrix.trace (Xᴴ * Y^j * X * Y^(4-j))).re =
        t 0 + t 1 + t 2 + t 3 + t 4 := by
    simp only [Complex.add_re, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, t]
  have htrace : ((3 : ℂ) * ∑ j ∈ Finset.range 5,
      Matrix.trace (Xᴴ * Y^j * X * Y^(4-j))).re =
        3 * (t 0 + t 1 + t 2 + t 3 + t 4) := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, hsum]
  rw [htrace, hp, hm, hn]
  linarith only [hsos]

end
end AudenaertP6CommutingGramSOS

#print axioms AudenaertP4.re_trace_mul_adjoint
#print axioms AudenaertP6CommutingGramSOS.left_right_commute
#print axioms AudenaertP6CommutingGramSOS.gramPair_powers
#print axioms AudenaertP6CommutingGramSOS.trace_fourth_word_gram_sos
