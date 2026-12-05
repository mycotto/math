import Mathlib

/-!
# Audenaert: the Hermitian diagonal-block inequality at p = 4

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Status: source-level construction; not yet compiled in the target environment.

The proof establishes an exact Frobenius-square expansion, not the general
Schatten norm compression conjecture. All trace nonnegativity used below
is derived from sums of complex absolute squares.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- The squared Frobenius norm, defined for arbitrary rectangular matrices. -/
def frobeniusSq (X : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, Complex.normSq (X i j)

/-- Nonnegativity follows entrywise from the absolute square. -/
theorem frobeniusSq_nonneg (X : Matrix m n ℂ) : 0 ≤ frobeniusSq X := by
  unfold frobeniusSq
  exact Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (X i j)))

/-- The real trace of XX* equals the sum of the absolute squares of all entries. -/
theorem re_trace_mul_adjoint (X : Matrix m n ℂ) :
    (Matrix.trace (X * Xᴴ)).re = frobeniusSq X := by
  classical
  unfold frobeniusSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply] <;> ring

/-- The Frobenius square is invariant under conjugate transpose. -/
theorem frobeniusSq_adjoint (X : Matrix m n ℂ) :
    frobeniusSq Xᴴ = frobeniusSq X := by
  calc
    frobeniusSq Xᴴ = (Matrix.trace (Xᴴ * Xᴴᴴ)).re :=
      (re_trace_mul_adjoint Xᴴ).symm
    _ = (Matrix.trace (Xᴴ * X)).re := by
      rw [Matrix.conjTranspose_conjTranspose]
    _ = (Matrix.trace (X * Xᴴ)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm Xᴴ X)
    _ = frobeniusSq X := re_trace_mul_adjoint X

/-- Splitting both finite index sums gives the four-block Frobenius identity. -/
theorem frobeniusSq_fromBlocks
    (A : Matrix m p ℂ) (B : Matrix m q ℂ)
    (C : Matrix n p ℂ) (D : Matrix n q ℂ) :
    frobeniusSq (Matrix.fromBlocks A B C D) =
      frobeniusSq A + frobeniusSq B + frobeniusSq C + frobeniusSq D := by
  classical
  unfold frobeniusSq
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib] <;> ring

/-- For Hermitian M, the fourth-power trace is the Frobenius square of M². -/
theorem re_trace_four_eq_frobeniusSq [DecidableEq m]
    (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    (Matrix.trace (M ^ 4)).re = frobeniusSq (M * M) := by
  have hsq : (M * M)ᴴ = M * M := by
    simp only [Matrix.conjTranspose_mul, hM.eq]
  have hpow : M ^ 4 = (M * M) * (M * M) := by
    calc
      M ^ 4 = M ^ 2 * M ^ 2 := pow_add M 2 2
      _ = (M * M) * (M * M) := by rw [pow_two]
  calc
    (Matrix.trace (M ^ 4)).re =
        (Matrix.trace ((M * M) * (M * M))).re := by rw [hpow]
    _ = (Matrix.trace ((M * M) * (M * M)ᴴ)).re := by rw [hsq]
    _ = frobeniusSq (M * M) := re_trace_mul_adjoint (M * M)

/-- Exact Frobenius-square expansion for a sum of two Hermitian matrices. -/
theorem frobeniusSq_add_hermitian (X Y : Matrix m m ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    frobeniusSq (X + Y) = frobeniusSq X + frobeniusSq Y +
      2 * (Matrix.trace (X * Y)).re := by
  have hx : (Matrix.trace (X * X)).re = frobeniusSq X := by
    simpa only [hX.eq] using re_trace_mul_adjoint X
  have hy : (Matrix.trace (Y * Y)).re = frobeniusSq Y := by
    simpa only [hY.eq] using re_trace_mul_adjoint Y
  have hyx : Matrix.trace (Y * X) = Matrix.trace (X * Y) :=
    Matrix.trace_mul_comm Y X
  calc
    frobeniusSq (X + Y) = (Matrix.trace ((X + Y) * (X + Y))).re := by
      simpa only [Matrix.conjTranspose_add, hX.eq, hY.eq] using
        (re_trace_mul_adjoint (X + Y)).symm
    _ = frobeniusSq X + frobeniusSq Y + 2 * (Matrix.trace (X * Y)).re := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
        Complex.add_re, hx, hy, hyx] <;> ring

/-- The mixed trace is exactly a squared Frobenius norm, by cyclicity. -/
theorem mixed_trace_eq_frobeniusSq (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (hA : A.IsHermitian) :
    (Matrix.trace ((A * A) * (B * Bᴴ))).re = frobeniusSq (A * B) := by
  calc
    (Matrix.trace ((A * A) * (B * Bᴴ))).re =
        (Matrix.trace (A * (A * (B * Bᴴ)))).re := by
      rw [Matrix.mul_assoc A A (B * Bᴴ)]
    _ = (Matrix.trace ((A * (B * Bᴴ)) * A)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm A (A * (B * Bᴴ)))
    _ = (Matrix.trace ((A * B) * (Bᴴ * A))).re := by
      simp only [Matrix.mul_assoc]
    _ = (Matrix.trace ((A * B) * (A * B)ᴴ)).re := by
      simp only [Matrix.conjTranspose_mul, hA.eq]
    _ = frobeniusSq (A * B) := re_trace_mul_adjoint (A * B)

/-- In particular, the mixed trace is nonnegative; no positivity hypothesis. -/
theorem mixed_trace_nonneg (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (hA : A.IsHermitian) : 0 ≤ (Matrix.trace ((A * A) * (B * Bᴴ))).re := by
  rw [mixed_trace_eq_frobeniusSq A B hA]
  exact frobeniusSq_nonneg (A * B)

/-- Expansion of one diagonal block of the square of a Hermitian block matrix. -/
theorem frobeniusSq_square_add_gram (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (hA : A.IsHermitian) :
    frobeniusSq (A * A + B * Bᴴ) =
      frobeniusSq (A * A) + frobeniusSq (B * Bᴴ) + 2 * frobeniusSq (A * B) := by
  have haa : (A * A).IsHermitian := by
    change (A * A)ᴴ = A * A
    simp only [Matrix.conjTranspose_mul, hA.eq]
  have hbb : (B * Bᴴ).IsHermitian := by
    change (B * Bᴴ)ᴴ = B * Bᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [frobeniusSq_add_hermitian (A * A) (B * Bᴴ) haa hbb,
    mixed_trace_eq_frobeniusSq A B hA]

/-- The exact fourth-power trace expansion. The five correction terms
are squared Frobenius norms with positive coefficients. -/
theorem diagonal_block_exact [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re =
      (Matrix.trace (A ^ 4)).re + (Matrix.trace (D ^ 4)).re +
      frobeniusSq (B * Bᴴ) + frobeniusSq (Bᴴ * B) +
      2 * frobeniusSq (A * B) + 2 * frobeniusSq (B * D) +
      2 * frobeniusSq (A * B + B * D) := by
  have hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hA rfl hD
  have hbottom := frobeniusSq_square_add_gram D Bᴴ hD
  rw [Matrix.conjTranspose_conjTranspose] at hbottom
  rw [add_comm (D * D) (Bᴴ * B)] at hbottom
  have hoff : (A * B + B * D)ᴴ = Bᴴ * A + D * Bᴴ := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hA.eq, hD.eq]
  have hbd : frobeniusSq (D * Bᴴ) = frobeniusSq (B * D) := by
    calc
      frobeniusSq (D * Bᴴ) = frobeniusSq ((B * D)ᴴ) := by
        simp only [Matrix.conjTranspose_mul, hD.eq]
      _ = frobeniusSq (B * D) := frobeniusSq_adjoint (B * D)
  rw [re_trace_four_eq_frobeniusSq (Matrix.fromBlocks A B Bᴴ D) hH,
    re_trace_four_eq_frobeniusSq A hA, re_trace_four_eq_frobeniusSq D hD,
    Matrix.fromBlocks_multiply, frobeniusSq_fromBlocks,
    frobeniusSq_square_add_gram A B hA, hbottom,
    ← hoff, frobeniusSq_adjoint (A * B + B * D), hbd]
  ring

/-- The diagonal-block inequality with Hermitian diagonal blocks. -/
theorem diagonal_block_le [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (Matrix.trace (A ^ 4)).re + (Matrix.trace (D ^ 4)).re ≤
      (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re := by
  rw [diagonal_block_exact A B D hA hD]
  linarith only [frobeniusSq_nonneg (B * Bᴴ), frobeniusSq_nonneg (Bᴴ * B),
    frobeniusSq_nonneg (A * B), frobeniusSq_nonneg (B * D),
    frobeniusSq_nonneg (A * B + B * D)]

/-- Main theorem, with the sole structural hypothesis that the full block
matrix H is Hermitian. Hermitian diagonal blocks are deduced, not assumed. -/
theorem audenaert_p4_diagonal_blocks [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    (Matrix.trace (A ^ 4)).re + (Matrix.trace (D ^ 4)).re ≤
      (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re := by
  obtain ⟨hA, _hBC, _hCB, hD⟩ := Matrix.isHermitian_fromBlocks_iff.mp hH
  exact diagonal_block_le A B D hA hD

/-- Same result stated for an explicitly named full matrix H. -/
theorem audenaert_p4_diagonal_blocks_of_eq [DecidableEq m] [DecidableEq n]
    (H : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : H.IsHermitian) (hblock : H = Matrix.fromBlocks A B Bᴴ D) :
    (Matrix.trace (A ^ 4)).re + (Matrix.trace (D ^ 4)).re ≤ (Matrix.trace (H ^ 4)).re := by
  rw [hblock] at hH ⊢
  exact audenaert_p4_diagonal_blocks A B D hH

end
end AudenaertP4

-- Kernel dependency audit: commands to run in the target environment.
#print axioms AudenaertP4.frobeniusSq_nonneg
#print axioms AudenaertP4.re_trace_mul_adjoint
#print axioms AudenaertP4.frobeniusSq_adjoint
#print axioms AudenaertP4.frobeniusSq_fromBlocks
#print axioms AudenaertP4.re_trace_four_eq_frobeniusSq
#print axioms AudenaertP4.frobeniusSq_add_hermitian
#print axioms AudenaertP4.mixed_trace_eq_frobeniusSq
#print axioms AudenaertP4.mixed_trace_nonneg
#print axioms AudenaertP4.frobeniusSq_square_add_gram
#print axioms AudenaertP4.diagonal_block_exact
#print axioms AudenaertP4.diagonal_block_le
#print axioms AudenaertP4.audenaert_p4_diagonal_blocks
#print axioms AudenaertP4.audenaert_p4_diagonal_blocks_of_eq
