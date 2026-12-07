import AudenaertP4DiagonalBlocks

/-!
# Audenaert p = 6: rectangular Hermitian residual identity

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: AudenaertP4DiagonalBlocks.lean (mycotto/math, blob
 d1414d86cbde137d1e596b265368bb72dad404f9).
Use the existing `frobeniusSq` and `re_trace_mul_adjoint` definitions/lemma.
The previous square-matrix pairing argument is extended to two independent
Hermitian blocks and arbitrary rectangular B. No PSD factorization, spectral
hypothesis, or nonemptiness assumption is used.

Status: uncompiled source-level proof. Lean/Lake is not installed locally;
the kernel audit commands at the end have not been executed here.
-/

open scoped BigOperators Matrix

namespace AudenaertP6RectangularHermitianResidual

noncomputable section

open AudenaertP4 (frobeniusSq re_trace_mul_adjoint)

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The real Frobenius pairing on rectangular complex matrices. -/
def rectPair (U V : Matrix m n ℂ) : ℝ :=
  (Matrix.trace (Uᴴ * V)).re

private theorem rectPair_self (U : Matrix m n ℂ) :
    rectPair U U = frobeniusSq U := by
  calc
    rectPair U U = (Matrix.trace (U * Uᴴ)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm Uᴴ U)
    _ = frobeniusSq U := re_trace_mul_adjoint U

private theorem rectPair_symm (U V : Matrix m n ℂ) :
    rectPair U V = rectPair V U := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (Uᴴ * V))
  simpa only [rectPair, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_re]
    using h.symm

private theorem rectPair_add_left (U V T : Matrix m n ℂ) :
    rectPair (U + V) T = rectPair U T + rectPair V T := by
  simp only [rectPair, Matrix.conjTranspose_add, Matrix.add_mul,
    Matrix.trace_add, Complex.add_re]

private theorem rectPair_add_right (U V T : Matrix m n ℂ) :
    rectPair U (V + T) = rectPair U V + rectPair U T := by
  simp only [rectPair, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private theorem rectPair_sub_left (U V T : Matrix m n ℂ) :
    rectPair (U - V) T = rectPair U T - rectPair V T := by
  simp only [rectPair, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re]

private theorem rectPair_sub_right (U V T : Matrix m n ℂ) :
    rectPair U (V - T) = rectPair U V - rectPair U T := by
  simp only [rectPair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- Pair two actual rectangular products. The leading D^b can be moved
inside the trace to the end; powers of the same block combine. Neither
A nor D is commuted through B. -/
theorem rectPair_powers [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian)
    (a b c d : ℕ) :
    rectPair (A^a * B * D^b) (A^c * B * D^d) =
      (Matrix.trace (Bᴴ * A^(a+c) * B * D^(d+b))).re := by
  calc
    rectPair (A^a * B * D^b) (A^c * B * D^d) =
        (Matrix.trace (D^b * (Bᴴ * (A^a * A^c) * B * D^d))).re := by
      simp only [rectPair, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_pow, hA.eq, hD.eq, Matrix.mul_assoc]
    _ = (Matrix.trace ((Bᴴ * (A^a * A^c) * B * D^d) * D^b)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm (D^b)
        (Bᴴ * (A^a * A^c) * B * D^d))
    _ = (Matrix.trace (Bᴴ * A^(a+c) * B * D^(d+b))).re := by
      simp only [pow_add, Matrix.mul_assoc]

/-- Expand the three squares that occur in the residual identity. -/
private theorem residual_three_squares (U V T : Matrix m n ℂ) :
    frobeniusSq (U + V) + frobeniusSq (V + T) + frobeniusSq (U - T) =
      2 * (rectPair U U + rectPair V V + rectPair T T +
        rectPair U V + rectPair V T - rectPair U T) := by
  have hvu : rectPair V U = rectPair U V := rectPair_symm V U
  have htu : rectPair T U = rectPair U T := rectPair_symm T U
  have htv : rectPair T V = rectPair V T := rectPair_symm T V
  simp only [← rectPair_self, rectPair_add_left, rectPair_add_right,
    rectPair_sub_left, rectPair_sub_right, hvu, htu, htv] <;> ring

/-- The requested exact identity with W = AB + BD and
Phi = 6 Re(sum_{j=0}^4 tr(B^H A^j B D^(4-j))). All matrices and norms
are actual Mathlib matrices and the original Frobenius-square definition. -/
theorem rectangular_hermitian_residual [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    let W := A * B + B * D
    6 * (∑ j ∈ Finset.range 5,
      Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re -
      6 * frobeniusSq (A * B * D) =
      3 * (frobeniusSq (A * W) + frobeniusSq (W * D) +
        frobeniusSq (A^2 * B - B * D^2)) := by
  let W : Matrix m n ℂ := A * B + B * D
  let U : Matrix m n ℂ := A^2 * B
  let V : Matrix m n ℂ := A * B * D
  let T : Matrix m n ℂ := B * D^2
  let t : ℕ → ℝ := fun j => (Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re
  change 6 * (∑ j ∈ Finset.range 5,
    Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re - 6 * frobeniusSq V =
      3 * (frobeniusSq (A * W) + frobeniusSq (W * D) +
        frobeniusSq (U - T))

  have hAW : A * W = U + V := by
    simp only [W, U, V, pow_two, Matrix.mul_add, Matrix.mul_assoc]
  have hWD : W * D = V + T := by
    simp only [W, V, T, pow_two, Matrix.add_mul, Matrix.mul_assoc]

  -- These are six pairings, but only five distinct word traces.
  have huu : rectPair U U = t 4 := by
    simpa [U, t] using rectPair_powers A B D hA hD 2 0 2 0
  have hvv : rectPair V V = t 2 := by
    simpa [V, t] using rectPair_powers A B D hA hD 1 1 1 1
  have htt : rectPair T T = t 0 := by
    simpa [T, t] using rectPair_powers A B D hA hD 0 2 0 2
  have huv : rectPair U V = t 3 := by
    simpa [U, V, t] using rectPair_powers A B D hA hD 2 0 1 1
  have hvt : rectPair V T = t 1 := by
    simpa [V, T, t] using rectPair_powers A B D hA hD 1 1 0 2
  have hut : rectPair U T = t 2 := by
    simpa [U, T, t] using rectPair_powers A B D hA hD 2 0 0 2

  have hV : frobeniusSq V = t 2 := (rectPair_self V).symm.trans hvv
  have hres := residual_three_squares U V T
  rw [huu, hvv, htt, huv, hvt, hut] at hres
  have hsum :
      (∑ j ∈ Finset.range 5, Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re =
        t 0 + t 1 + t 2 + t 3 + t 4 := by
    simp only [Complex.add_re, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, t]
  rw [hsum, hV, hAW, hWD]
  linarith only [hres]

end
end AudenaertP6RectangularHermitianResidual

#print axioms AudenaertP4.re_trace_mul_adjoint
#print axioms AudenaertP6RectangularHermitianResidual.rectPair_powers
#print axioms AudenaertP6RectangularHermitianResidual.rectangular_hermitian_residual
