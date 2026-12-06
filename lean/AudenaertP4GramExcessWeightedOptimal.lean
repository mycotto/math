import AudenaertP4GramExcessSharp

/-!
# Sharpness for every nonzero real pair of weights

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: mycotto/math, lean/AudenaertP4GramExcessSharp.lean,
blob 5dd2eab57d17e8db00cd420659df400b6db16c1d.

Only the general-weight equality witness and the corresponding obstruction
to any smaller coefficient are new. The existing square identity and
one-by-one excess evaluation are used directly. Build local imports first.
Validation: compiled with the pinned versions. The kernel audits below
report only standard Lean axioms.
-/

open scoped Matrix

namespace AudenaertP4

noncomputable section

/-- For every nonzero weight pair, the explicit real one-by-one blocks
A = 2a-b, B = 1, D = 2b-a have positive excess and attain the optimal
coefficient (a²-ab+b²)/3 in the real-linear-combination inequality. -/
theorem gram_excess_real_linear_witness (a b : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    let A := gramExcessRealBlock (2 * a - b)
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock (2 * b - a)
    (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
      0 < diagonalBlockGramExcess A B D ∧
      frobeniusSq (a • (A * B) + b • (B * D)) =
        ((a ^ 2 - a * b + b ^ 2) / 3) * diagonalBlockGramExcess A B D := by
  dsimp only
  let A := gramExcessRealBlock (2 * a - b)
  let B : Matrix (Fin 1) (Fin 1) ℂ := 1
  let D := gramExcessRealBlock (2 * b - a)
  change (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
    0 < diagonalBlockGramExcess A B D ∧
    frobeniusSq (a • (A * B) + b • (B * D)) =
      ((a ^ 2 - a * b + b ^ 2) / 3) * diagonalBlockGramExcess A B D

  -- The real-block Hermiticity helper in the imported file is private.
  have hreal (t : ℝ) : (gramExcessRealBlock t).IsHermitian := by
    change (gramExcessRealBlock t)ᴴ = gramExcessRealBlock t
    apply Matrix.ext
    intro i j
    simp [Matrix.conjTranspose_apply, gramExcessRealBlock]
  have hA : A.IsHermitian := hreal (2 * a - b)
  have hD : D.IsHermitian := hreal (2 * b - a)
  have hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hA rfl hD

  have hk : 0 < a ^ 2 - a * b + b ^ 2 := by
    rcases hab with ha | hb
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith only [sq_nonneg (a - 2 * b), ha2]
    · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      nlinarith only [sq_nonneg (2 * a - b), hb2]

  -- Reuse the actual trace-excess evaluation, with arbitrary real entries.
  have hv := gram_excess_real_one_by_one_values (2 * a - b) (2 * b - a)
  dsimp only at hv
  have hE : diagonalBlockGramExcess A B D =
      12 * (a ^ 2 - a * b + b ^ 2) := by
    calc
      _ = 2 * (2 * a - b) ^ 2 + 2 * (2 * b - a) ^ 2 +
          2 * ((2 * a - b) + (2 * b - a)) ^ 2 := hv.1
      _ = _ := by ring
  have hEpos : 0 < diagonalBlockGramExcess A B D := by
    rw [hE]
    exact mul_pos (by norm_num) hk

  -- The completed square vanishes as an actual complex matrix.
  have hz : (a - 2 * b) • (A * B) + (2 * a - b) • (B * D) = 0 := by
    dsimp only [A, B, D]
    rw [mul_one, one_mul]
    apply Matrix.ext
    intro i j
    apply Complex.ext <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, gramExcessRealBlock,
        Matrix.zero_apply, Complex.real_smul, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im] <;> ring
  have hzero : frobeniusSq (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    simp [frobeniusSq]
  have hid := diagonal_block_gram_excess_linear_identity A B D hH a b
  rw [hz, hzero] at hid
  refine ⟨hH, hEpos, ?_⟩
  linear_combination -(1 / 3 : ℝ) * hid

/-- Every smaller coefficient fails already on the given one-by-one blocks.
No general upper bound is reproved here. -/
theorem gram_excess_real_linear_optimal (a b c : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hc : c < (a ^ 2 - a * b + b ^ 2) / 3) :
    ∃ A B D : Matrix (Fin 1) (Fin 1) ℂ,
      (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
        0 < diagonalBlockGramExcess A B D ∧
        c * diagonalBlockGramExcess A B D <
          frobeniusSq (a • (A * B) + b • (B * D)) := by
  have h := gram_excess_real_linear_witness a b hab
  dsimp only at h
  refine ⟨gramExcessRealBlock (2 * a - b), 1,
    gramExcessRealBlock (2 * b - a), h.1, h.2.1, ?_⟩
  rw [h.2.2]
  exact mul_lt_mul_of_pos_right hc h.2.1

end
end AudenaertP4

#print axioms AudenaertP4.diagonal_block_gram_excess_linear_identity
#print axioms AudenaertP4.gram_excess_real_one_by_one_values
#print axioms AudenaertP4.gram_excess_real_linear_witness
#print axioms AudenaertP4.gram_excess_real_linear_optimal
