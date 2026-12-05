import AudenaertP4DimensionGap
import AudenaertP4QuantitativeGap

/-!
# Audenaert p = 4: the smaller block dimension bound

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This extension reuses the existing row-dimension bound and obtains the
column-dimension bound from the Gram estimate applied to the adjoint.
It does not divide by the dimension or require nonempty index types.

Source-level candidate, not compiled in this session: the exact source of
AudenaertP4DimensionGap was unavailable. The existing row theorem is looked
up with `exact?` rather than guessed by name or reproved.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

set_option maxHeartbeats 1000000 in
/-- The quantitative Hermitian fourth-trace gap controls the fourth power
of the off-diagonal Frobenius norm with the smaller block dimension. -/
theorem diagonal_block_gap_ge_two_frobenius_min_card
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    2 * frobeniusSq B ^ 2 ≤
      (↑(min (Fintype.card m) (Fintype.card n)) : ℝ) *
        ((Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
          (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re) := by
  let Δ : ℝ :=
    (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
      (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re
  change 2 * frobeniusSq B ^ 2 ≤
    (↑(min (Fintype.card m) (Fintype.card n)) : ℝ) * Δ

  -- Reuse the imported row-dimension theorem, without reproving it.
  have hrow : 2 * frobeniusSq B ^ 2 ≤ (Fintype.card m : ℝ) * Δ := by
    dsimp only [Δ]
    first
    | exact?
    | rw [pow_two]
      exact?

  -- Apply the existing Gram estimate with row type n, column type m.
  have hcolGram : frobeniusSq B ^ 2 ≤
      (Fintype.card n : ℝ) * frobeniusSq (B * Bᴴ) := by
    simpa only [frobeniusSq_adjoint B,
      Matrix.conjTranspose_conjTranspose, ← frobeniusSq_gram_eq B,
      pow_two] using (frobeniusSq_sq_le_card_mul_gram Bᴴ)

  have hgap : 2 * frobeniusSq (B * Bᴴ) ≤ Δ :=
    diagonal_block_gap_ge_two_gram A B D hH

  have hcol : 2 * frobeniusSq B ^ 2 ≤ (Fintype.card n : ℝ) * Δ := by
    calc
      2 * frobeniusSq B ^ 2 ≤
          2 * ((Fintype.card n : ℝ) * frobeniusSq (B * Bᴴ)) :=
        mul_le_mul_of_nonneg_left hcolGram (by norm_num)
      _ = (Fintype.card n : ℝ) * (2 * frobeniusSq (B * Bᴴ)) := by
        ring
      _ ≤ (Fintype.card n : ℝ) * Δ :=
        mul_le_mul_of_nonneg_left hgap (by positivity)

  -- Select the smaller natural-number dimension, including dimension zero.
  by_cases hmn : Fintype.card m ≤ Fintype.card n
  · simpa only [min_eq_left hmn] using hrow
  · have hnm : Fintype.card n ≤ Fintype.card m := le_of_not_ge hmn
    simpa only [min_eq_right hnm] using hcol

/-- Explicit-H form of the same result. -/
theorem diagonal_block_gap_ge_two_frobenius_min_card_of_eq
    [DecidableEq m] [DecidableEq n]
    (H : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : H.IsHermitian) (hblock : H = Matrix.fromBlocks A B Bᴴ D) :
    2 * frobeniusSq B ^ 2 ≤
      (↑(min (Fintype.card m) (Fintype.card n)) : ℝ) *
        ((Matrix.trace (H ^ 4)).re - (Matrix.trace (A ^ 4)).re -
          (Matrix.trace (D ^ 4)).re) := by
  rw [hblock] at hH ⊢
  exact diagonal_block_gap_ge_two_frobenius_min_card A B D hH

end
end AudenaertP4

-- Kernel dependency audit commands; not executed in this session.
#print axioms AudenaertP4.frobeniusSq_adjoint
#print axioms AudenaertP4.frobeniusSq_gram_eq
#print axioms AudenaertP4.frobeniusSq_sq_le_card_mul_gram
#print axioms AudenaertP4.diagonal_block_gap_ge_two_gram
#print axioms AudenaertP4.diagonal_block_gap_ge_two_frobenius_min_card
#print axioms AudenaertP4.diagonal_block_gap_ge_two_frobenius_min_card_of_eq
