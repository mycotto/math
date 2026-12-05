import AudenaertP4DiagonalBlocks
import AudenaertP4QuantitativeGap

/-!
# Equality in the quantitative Hermitian fourth-power trace gap

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream sources read from mycotto/math, main:
* AudenaertP4DiagonalBlocks.lean (blob d1414d86cbde137d1e596b265368bb72dad404f9)
* AudenaertP4QuantitativeGap.lean (blob a4c16f1f28553f396ff12535dce8538b4c7b99aa)

This extension uses the existing exact trace expansion and Gram equality.
It proves only the equality criterion for the strengthened bound, not the
bound itself, its global sharpness, or the zero-gap criterion.
Status: source-level proof; not compiled in this environment.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Vanishing of the squared Frobenius norm is equivalent to the matrix
being zero. This holds also for rectangular matrices and empty index types. -/
private theorem frobeniusSq_zero_iff_gap_aux (X : Matrix m n ℂ) :
    frobeniusSq X = 0 ↔ X = 0 := by
  classical
  constructor
  · intro h
    unfold frobeniusSq at h
    apply Matrix.ext
    intro i j
    have hrow : (∑ k : n, Complex.normSq (X i k)) ≤
        ∑ l : m, ∑ k : n, Complex.normSq (X l k) := by
      exact Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg
          (fun k _ => Complex.normSq_nonneg (X l k)))
        (Finset.mem_univ i)
    have hentry : Complex.normSq (X i j) ≤
        ∑ k : n, Complex.normSq (X i k) := by
      exact Finset.single_le_sum
        (fun k _ => Complex.normSq_nonneg (X i k))
        (Finset.mem_univ j)
    rw [h] at hrow
    have hz : Complex.normSq (X i j) = 0 :=
      le_antisymm (le_trans hentry hrow) (Complex.normSq_nonneg (X i j))
    have hx : X i j = 0 := Complex.normSq_eq_zero.mp hz
    simpa only [Matrix.zero_apply] using hx
  · rintro rfl
    simp [frobeniusSq]

/-- Equality in the strengthened gap bound holds precisely when AB = BD = 0.
The only structural hypothesis is Hermiticity of the full block matrix. -/
theorem diagonal_block_gap_eq_two_gram_iff [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    ((Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
      (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re =
      2 * frobeniusSq (B * Bᴴ)) ↔
      A * B = 0 ∧ B * D = 0 := by
  obtain ⟨hA, _hBC, _hCB, hD⟩ := Matrix.isHermitian_fromBlocks_iff.mp hH
  rw [diagonal_block_exact A B D hA hD, ← frobeniusSq_gram_eq B]
  constructor
  · intro heq
    have hAB : frobeniusSq (A * B) = 0 := by
      linarith only [heq, frobeniusSq_nonneg (A * B),
        frobeniusSq_nonneg (B * D), frobeniusSq_nonneg (A * B + B * D)]
    have hBD : frobeniusSq (B * D) = 0 := by
      linarith only [heq, frobeniusSq_nonneg (A * B),
        frobeniusSq_nonneg (B * D), frobeniusSq_nonneg (A * B + B * D)]
    exact ⟨(frobeniusSq_zero_iff_gap_aux (A * B)).mp hAB,
      (frobeniusSq_zero_iff_gap_aux (B * D)).mp hBD⟩
  · rintro ⟨hAB, hBD⟩
    have hz : frobeniusSq (0 : Matrix m n ℂ) = 0 :=
      (frobeniusSq_zero_iff_gap_aux (0 : Matrix m n ℂ)).mpr rfl
    simp only [hAB, hBD, zero_add, hz] <;> ring

/-- The same equality criterion for a separately named Hermitian matrix H. -/
theorem diagonal_block_gap_eq_two_gram_iff_of_eq [DecidableEq m] [DecidableEq n]
    (H : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : H.IsHermitian) (hblock : H = Matrix.fromBlocks A B Bᴴ D) :
    ((Matrix.trace (H ^ 4)).re - (Matrix.trace (A ^ 4)).re -
      (Matrix.trace (D ^ 4)).re = 2 * frobeniusSq (B * Bᴴ)) ↔
      A * B = 0 ∧ B * D = 0 := by
  rw [hblock] at hH ⊢
  exact diagonal_block_gap_eq_two_gram_iff A B D hH

-- Kernel dependency audit commands; not executed in this environment.
#print axioms frobeniusSq_zero_iff_gap_aux
#print axioms diagonal_block_gap_eq_two_gram_iff
#print axioms diagonal_block_gap_eq_two_gram_iff_of_eq

end
end AudenaertP4
