import AudenaertP4DiagonalBlocks

/-!
# Quantitative fourth-power trace gap for Hermitian block matrices

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream dependency: lean/AudenaertP4DiagonalBlocks.lean at
mycotto/math commit a78402ad5008f770c6af0ea9155ed56f13737dc0
(blob d1414d86cbde137d1e596b265368bb72dad404f9).

This extension imports the existing definitions and exact expansion.
It introduces no axioms and does not reprove the original inequality or
its equality criterion. The source has not been compiled in this session.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The two Gram matrices of a rectangular complex matrix have the same
squared Frobenius norm. The central step is rectangular trace cyclicity. -/
theorem frobeniusSq_gram_eq (B : Matrix m n ℂ) :
    frobeniusSq (B * Bᴴ) = frobeniusSq (Bᴴ * B) := by
  have hleft : (B * Bᴴ)ᴴ = B * Bᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hright : (Bᴴ * B)ᴴ = Bᴴ * B := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    frobeniusSq (B * Bᴴ) =
        (Matrix.trace ((B * Bᴴ) * (B * Bᴴ))).re := by
      simpa only [hleft] using (re_trace_mul_adjoint (B * Bᴴ)).symm
    _ = (Matrix.trace (B * (Bᴴ * (B * Bᴴ)))).re := by
      rw [Matrix.mul_assoc B Bᴴ (B * Bᴴ)]
    _ = (Matrix.trace ((Bᴴ * (B * Bᴴ)) * B)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm B (Bᴴ * (B * Bᴴ)))
    _ = (Matrix.trace ((Bᴴ * B) * (Bᴴ * B))).re := by
      simp only [Matrix.mul_assoc]
    _ = frobeniusSq (Bᴴ * B) := by
      simpa only [hright] using re_trace_mul_adjoint (Bᴴ * B)

/-- Quantitative lower bound for the fourth-power trace difference.
The only structural hypothesis is Hermiticity of the full block matrix. -/
theorem diagonal_block_gap_ge_two_gram [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    2 * frobeniusSq (B * Bᴴ) ≤
      (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
      (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re := by
  obtain ⟨hA, _hBC, _hCB, hD⟩ := Matrix.isHermitian_fromBlocks_iff.mp hH
  rw [diagonal_block_exact A B D hA hD, ← frobeniusSq_gram_eq B]
  linarith only [frobeniusSq_nonneg (A * B),
    frobeniusSq_nonneg (B * D),
    frobeniusSq_nonneg (A * B + B * D)]

/-- The same bound for an explicitly named Hermitian matrix H. -/
theorem diagonal_block_gap_ge_two_gram_of_eq [DecidableEq m] [DecidableEq n]
    (H : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : H.IsHermitian) (hblock : H = Matrix.fromBlocks A B Bᴴ D) :
    2 * frobeniusSq (B * Bᴴ) ≤
      (Matrix.trace (H ^ 4)).re -
      (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re := by
  rw [hblock] at hH ⊢
  exact diagonal_block_gap_ge_two_gram A B D hH

end
end AudenaertP4

-- Kernel dependency audit commands (not executed in this session).
#print axioms AudenaertP4.re_trace_mul_adjoint
#print axioms AudenaertP4.frobeniusSq_nonneg
#print axioms AudenaertP4.diagonal_block_exact
#print axioms AudenaertP4.frobeniusSq_gram_eq
#print axioms AudenaertP4.diagonal_block_gap_ge_two_gram
#print axioms AudenaertP4.diagonal_block_gap_ge_two_gram_of_eq
