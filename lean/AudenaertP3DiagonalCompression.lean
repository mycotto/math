import Mathlib

/-!
# Audenaert p = 3: PSD diagonal-block compression

Target: Lean v4.33.1
Mathlib revision: 0df444a360eaa60ab8c11dca51a86af692955474
Status: UNCOMPILED. No Lean/Lake executable is available here.
The audit commands below have not been executed.

Standalone consolidation: the original recovered BlockTrace proof is retained;
the MixedTrace lemmas are reconstructed using their previous interface and
Mathlib's actual PSD congruence and trace lemmas. The final theorem uses both.
No external positivity premise is introduced. This is only the p = 3 PSD
principal-block compression statement, not the full norm compression conjecture.
-/

open scoped Matrix ComplexOrder

set_option autoImplicit false

namespace AudenaertP3

universe u v

section BlockTrace

variable {m : Type u} {n : Type v}
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Splitting the actual diagonal sum along the two summands of the index type. -/
private theorem trace_blocks_aux
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    Matrix.trace (Matrix.fromBlocks A B C D) =
      Matrix.trace A + Matrix.trace D := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- Left-associated multiplication agrees with the third matrix power. -/
private theorem cube_eq_mul_mul {i : Type*} [Fintype i] [DecidableEq i]
    (M : Matrix i i ℂ) : M ^ 3 = M * M * M := by
  calc
    M ^ 3 = M ^ 2 * M := pow_succ M 2
    _ = M * M * M := by rw [pow_two]

/-- Stronger algebraic identity: the lower-left block is arbitrary.
No Hermitian, positivity, nonempty-index, or equal-dimension hypothesis. -/
theorem trace_fromBlocks_cube
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    Matrix.trace ((Matrix.fromBlocks A B C D) ^ 3) =
      Matrix.trace (A ^ 3) + Matrix.trace (D ^ 3) +
        3 * Matrix.trace (A * B * C) + 3 * Matrix.trace (D * C * B) := by
  have h₁ : Matrix.trace (B * C * A) = Matrix.trace (A * B * C) :=
    Matrix.trace_mul_cycle B C A
  have h₂ : Matrix.trace (C * A * B) = Matrix.trace (A * B * C) :=
    (Matrix.trace_mul_cycle A B C).symm
  have h₃ : Matrix.trace (B * D * C) = Matrix.trace (D * C * B) :=
    (Matrix.trace_mul_cycle D C B).symm
  have h₄ : Matrix.trace (C * B * D) = Matrix.trace (D * C * B) :=
    Matrix.trace_mul_cycle C B D
  -- Mathlib's proved block multiplication lemma is applied twice.
  -- All multiplication of rectangular blocks uses genuine Matrix multiplication.
  simp only [cube_eq_mul_mul, Matrix.fromBlocks_multiply, trace_blocks_aux,
    Matrix.add_mul, Matrix.trace_add]
  rw [h₁, h₂, h₃, h₄]
  -- Only scalar arithmetic in ℂ remains; no commutation of matrices is used.
  ring

/-- The requested identity with the genuine complex conjugate transpose. -/
theorem audenaert_p3_block_trace
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) (B : Matrix m n ℂ) :
    Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 3) =
      Matrix.trace (A ^ 3) + Matrix.trace (D ^ 3) +
        3 * Matrix.trace (A * B * Bᴴ) +
        3 * Matrix.trace (D * Bᴴ * B) := by
  exact trace_fromBlocks_cube A B Bᴴ D

end BlockTrace

section MixedTrace

variable {n : Type u} {m : Type v} [Fintype n] [Fintype m]

/-- Rectangular congruence preserves positive semidefiniteness. -/
theorem conjTranspose_mul_mul_posSemidef
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (B : Matrix n m ℂ) :
    (Bᴴ * A * B).PosSemidef :=
  hA.conjTranspose_mul_mul_same B

/-- The real part of the mixed trace is nonnegative by rectangular cyclicity. -/
theorem trace_mul_mul_conjTranspose_re_nonneg
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (B : Matrix n m ℂ) :
    0 ≤ (Matrix.trace (A * B * Bᴴ)).re := by
  rw [Matrix.trace_mul_cycle A B Bᴴ]
  have hPSD : (Bᴴ * A * B).PosSemidef :=
    conjTranspose_mul_mul_posSemidef hA B
  exact (Complex.nonneg_iff.mp hPSD.trace_nonneg).1

end MixedTrace

section DiagonalCompression

variable {m : Type u} {n : Type v}
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Both diagonal blocks of a positive semidefinite block matrix are PSD.
No assumption on the off-diagonal blocks is required for this step. -/
theorem diagonal_blocks_posSemidef
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B C D).PosSemidef) :
    A.PosSemidef ∧ D.PosSemidef := by
  have h11 : (Matrix.fromBlocks A B C D).submatrix
      (Sum.inl : m → m ⊕ n) (Sum.inl : m → m ⊕ n) = A := by
    ext i j
    rfl
  have h22 : (Matrix.fromBlocks A B C D).submatrix
      (Sum.inr : n → m ⊕ n) (Sum.inr : n → m ⊕ n) = D := by
    ext i j
    rfl
  constructor
  · rw [← h11]
    exact hH.submatrix (Sum.inl : m → m ⊕ n)
  · rw [← h22]
    exact hH.submatrix (Sum.inr : n → m ⊕ n)

/-- PSD diagonal compression for the third power. All positivity follows
from the single hypothesis on the full block matrix. -/
theorem audenaert_p3_diagonal_compression
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) (B : Matrix m n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    (Matrix.trace (A ^ 3)).re + (Matrix.trace (D ^ 3)).re ≤
      (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 3)).re := by
  obtain ⟨hA, hD⟩ := diagonal_blocks_posSemidef A B Bᴴ D hH
  have hmixA : 0 ≤ (Matrix.trace (A * B * Bᴴ)).re :=
    trace_mul_mul_conjTranspose_re_nonneg hA B
  have hmixD : 0 ≤ (Matrix.trace (D * Bᴴ * B)).re := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      (trace_mul_mul_conjTranspose_re_nonneg hD Bᴴ)
  have htrace := congrArg Complex.re (audenaert_p3_block_trace A D B)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at htrace
  linarith only [htrace, hmixA, hmixD]

end DiagonalCompression

end AudenaertP3

#print axioms AudenaertP3.trace_fromBlocks_cube
#print axioms AudenaertP3.audenaert_p3_block_trace
#print axioms AudenaertP3.conjTranspose_mul_mul_posSemidef
#print axioms AudenaertP3.trace_mul_mul_conjTranspose_re_nonneg
#print axioms AudenaertP3.diagonal_blocks_posSemidef
#print axioms AudenaertP3.audenaert_p3_diagonal_compression
