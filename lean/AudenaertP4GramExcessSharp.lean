import AudenaertP4GramExcessControl

/-!
# Sharp mixed-product control by the fourth-trace Gram excess

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Direct prerequisite: AudenaertP4GramExcessControl.lean and its local imports.
Build the prerequisite modules before this one.

The previous excess definition, exact fourth-trace expansion, equality of
Gram Frobenius squares, and entrywise Frobenius definition are reused.
The stronger real-linear-combination identity is proved entrywise over ℂ.
The three sharpness witnesses have actual 1-by-1 real entries in complex
matrices, with B = 1; no numerical approximation is used.
Validated by compilation with the pinned toolchain.
The kernel audits below use only standard Lean axioms.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The exact excess identity retained locally in the previous module. -/
theorem diagonal_block_gram_excess_exact
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    diagonalBlockGramExcess A B D =
      2 * frobeniusSq (A * B) + 2 * frobeniusSq (B * D) +
        2 * frobeniusSq (A * B + B * D) := by
  obtain ⟨hA, _hBC, _hCB, hD⟩ := Matrix.isHermitian_fromBlocks_iff.mp hH
  unfold diagonalBlockGramExcess
  rw [diagonal_block_exact A B D hA hD, ← frobeniusSq_gram_eq B]
  ring

/-- Pure Frobenius algebra for arbitrary rectangular complex matrices.
The coefficients a and b are real, and the scalar actions are over ℝ. -/
theorem frobeniusSq_real_linear_gram_excess_identity
    (X Y : Matrix m n ℂ) (a b : ℝ) :
    (a ^ 2 - a * b + b ^ 2) *
        (2 * frobeniusSq X + 2 * frobeniusSq Y + 2 * frobeniusSq (X + Y)) -
      3 * frobeniusSq (a • X + b • Y) =
        frobeniusSq ((a - 2 * b) • X + (2 * a - b) • Y) := by
  classical
  -- Distribute scalar multiplication over both finite sums, then combine
  -- the sums. The remaining identity is a real polynomial in the two
  -- real parts, the two imaginary parts, and a,b.
  simp only [frobeniusSq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The stronger completed-square identity for the actual trace excess. -/
theorem diagonal_block_gram_excess_linear_identity
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) (a b : ℝ) :
    (a ^ 2 - a * b + b ^ 2) * diagonalBlockGramExcess A B D -
      3 * frobeniusSq (a • (A * B) + b • (B * D)) =
        frobeniusSq ((a - 2 * b) • (A * B) + (2 * a - b) • (B * D)) := by
  rw [diagonal_block_gram_excess_exact A B D hH]
  exact frobeniusSq_real_linear_gram_excess_identity (A * B) (B * D) a b

/-- The stronger bound implies all three requested estimates with factor 1/3. -/
theorem mixed_frobeniusSq_le_third_gram_excess
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    frobeniusSq (A * B) ≤ diagonalBlockGramExcess A B D / 3 ∧
    frobeniusSq (B * D) ≤ diagonalBlockGramExcess A B D / 3 ∧
    frobeniusSq (A * B + B * D) ≤ diagonalBlockGramExcess A B D / 3 := by
  have hb (a b : ℝ) :
      3 * frobeniusSq (a • (A * B) + b • (B * D)) ≤
        (a ^ 2 - a * b + b ^ 2) * diagonalBlockGramExcess A B D := by
    have he := diagonal_block_gram_excess_linear_identity A B D hH a b
    have hn := frobeniusSq_nonneg
      ((a - 2 * b) • (A * B) + (2 * a - b) • (B * D))
    rw [← he] at hn
    exact sub_nonneg.mp hn
  have hx := hb 1 0
  have hy := hb 0 1
  have hxy := hb 1 1
  norm_num [one_smul, zero_smul] at hx hy hxy
  exact ⟨by linarith only [hx], by linarith only [hy],
    by linarith only [hxy]⟩

/-- A real scalar as an actual 1-by-1 complex matrix. -/
def gramExcessRealBlock (t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => (t : ℂ)

private theorem gramExcessRealBlock_hermitian (t : ℝ) :
    (gramExcessRealBlock t).IsHermitian := by
  change (gramExcessRealBlock t)ᴴ = gramExcessRealBlock t
  apply Matrix.ext
  intro i j
  simp [Matrix.conjTranspose_apply, gramExcessRealBlock]

private theorem gramExcessRealBlock_add (s t : ℝ) :
    gramExcessRealBlock s + gramExcessRealBlock t =
      gramExcessRealBlock (s + t) := by
  apply Matrix.ext
  intro i j
  simp [gramExcessRealBlock, Matrix.add_apply, Complex.ofReal_add]

private theorem gramExcessRealBlock_frobeniusSq (t : ℝ) :
    frobeniusSq (gramExcessRealBlock t) = t ^ 2 := by
  simp [frobeniusSq, gramExcessRealBlock,
    Complex.normSq_apply, pow_two]

private theorem gramExcessRealBlock_pair_hermitian (a d : ℝ) :
    (Matrix.fromBlocks (gramExcessRealBlock a)
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ
      (gramExcessRealBlock d)).IsHermitian :=
  Matrix.IsHermitian.fromBlocks (gramExcessRealBlock_hermitian a) rfl
    (gramExcessRealBlock_hermitian d)

/-- All four quantities are evaluated exactly on real 1-by-1 blocks with
B = 1, using the original fourth-trace excess rather than redefining it. -/
theorem gram_excess_real_one_by_one_values (a d : ℝ) :
    let A := gramExcessRealBlock a
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock d
    diagonalBlockGramExcess A B D = 2 * a ^ 2 + 2 * d ^ 2 + 2 * (a + d) ^ 2 ∧
    frobeniusSq (A * B) = a ^ 2 ∧
    frobeniusSq (B * D) = d ^ 2 ∧
    frobeniusSq (A * B + B * D) = (a + d) ^ 2 := by
  dsimp only
  rw [diagonal_block_gram_excess_exact _ _ _ (gramExcessRealBlock_pair_hermitian a d)]
  simp [gramExcessRealBlock_add, gramExcessRealBlock_frobeniusSq]

/-- A=2, D=-1, B=1: E=12 and the left mixed square is 4.
This is an admissible equality witness for the first bound, with E>0. -/
theorem gram_excess_third_left_witness :
    let A := gramExcessRealBlock 2
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock (-1)
    (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
      diagonalBlockGramExcess A B D = 12 ∧ frobeniusSq (A * B) = 4 := by
  dsimp only
  have h := gram_excess_real_one_by_one_values 2 (-1)
  dsimp only at h
  refine ⟨gramExcessRealBlock_pair_hermitian 2 (-1), ?_, ?_⟩
  · rw [h.1]; norm_num
  · rw [h.2.1]; norm_num

/-- A=-1, D=2, B=1: E=12 and the right mixed square is 4. -/
theorem gram_excess_third_right_witness :
    let A := gramExcessRealBlock (-1)
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock 2
    (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
      diagonalBlockGramExcess A B D = 12 ∧ frobeniusSq (B * D) = 4 := by
  dsimp only
  have h := gram_excess_real_one_by_one_values (-1) 2
  dsimp only at h
  refine ⟨gramExcessRealBlock_pair_hermitian (-1) 2, ?_, ?_⟩
  · rw [h.1]; norm_num
  · rw [h.2.2.1]; norm_num

/-- A=D=B=1: E=12 and the sum of the mixed products has square 4. -/
theorem gram_excess_third_sum_witness :
    let A := gramExcessRealBlock 1
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock 1
    (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
      diagonalBlockGramExcess A B D = 12 ∧
      frobeniusSq (A * B + B * D) = 4 := by
  dsimp only
  have h := gram_excess_real_one_by_one_values 1 1
  dsimp only at h
  refine ⟨gramExcessRealBlock_pair_hermitian 1 1, ?_, ?_⟩
  · rw [h.1]; norm_num
  · rw [h.2.2.2]; norm_num

/-- Every coefficient c<1/3 fails separately for each estimate, with
three explicit Hermitian 1-by-1-block counterexamples. Together with
`mixed_frobeniusSq_le_third_gram_excess` this proves optimality of 1/3
as a universal coefficient for each inequality individually. -/
theorem gram_excess_third_optimal (c : ℝ) (hc : c < 1 / 3) :
    (∃ A B D : Matrix (Fin 1) (Fin 1) ℂ,
      (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
        c * diagonalBlockGramExcess A B D < frobeniusSq (A * B)) ∧
    (∃ A B D : Matrix (Fin 1) (Fin 1) ℂ,
      (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
        c * diagonalBlockGramExcess A B D < frobeniusSq (B * D)) ∧
    (∃ A B D : Matrix (Fin 1) (Fin 1) ℂ,
      (Matrix.fromBlocks A B Bᴴ D).IsHermitian ∧
        c * diagonalBlockGramExcess A B D < frobeniusSq (A * B + B * D)) := by
  have hL := gram_excess_third_left_witness
  have hR := gram_excess_third_right_witness
  have hS := gram_excess_third_sum_witness
  dsimp only at hL hR hS
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨gramExcessRealBlock 2, 1, gramExcessRealBlock (-1), hL.1, ?_⟩
    rw [hL.2.1, hL.2.2]
    linarith only [hc]
  · refine ⟨gramExcessRealBlock (-1), 1, gramExcessRealBlock 2, hR.1, ?_⟩
    rw [hR.2.1, hR.2.2]
    linarith only [hc]
  · refine ⟨gramExcessRealBlock 1, 1, gramExcessRealBlock 1, hS.1, ?_⟩
    rw [hS.2.1, hS.2.2]
    linarith only [hc]

end
end AudenaertP4

#print axioms AudenaertP4.diagonal_block_gram_excess_exact
#print axioms AudenaertP4.frobeniusSq_real_linear_gram_excess_identity
#print axioms AudenaertP4.diagonal_block_gram_excess_linear_identity
#print axioms AudenaertP4.mixed_frobeniusSq_le_third_gram_excess
#print axioms AudenaertP4.gram_excess_real_one_by_one_values
#print axioms AudenaertP4.gram_excess_third_left_witness
#print axioms AudenaertP4.gram_excess_third_right_witness
#print axioms AudenaertP4.gram_excess_third_sum_witness
#print axioms AudenaertP4.gram_excess_third_optimal
