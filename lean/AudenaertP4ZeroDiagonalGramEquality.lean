import AudenaertP4MinDimensionGap

/-!
# Equality in the smaller-dimension p = 4 bound, for zero diagonal blocks

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This extension uses the original `AudenaertP4.frobeniusSq`, the exact
fourth-trace expansion `diagonal_block_exact`, the Gram identity
`frobeniusSq_gram_eq`, and the existing minimum-dimension bound.

The new argument is the exact centered sum of absolute squares:
  r * frobeniusSq (B * Bᴴ) - s^2 =
    r * frobeniusSq ((B * Bᴴ) - (s/r) • I),
where r = card m > 0 and s = frobeniusSq B.
The equality condition is valid also for B = 0.

Source-level candidate: no Lean/Lake executable is available here, and
AudenaertP4DimensionGap (an upstream dependency) was not recoverable.
The kernel audit commands at the end have not been executed.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The absolute-square expansion for subtraction of a real scalar. -/
private theorem normSq_sub_real_zero_diag_aux (z : ℂ) (c : ℝ) :
    Complex.normSq (z - (c : ℂ)) =
      Complex.normSq z + (c ^ 2 - 2 * c * z.re) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Centering at a real multiple of the identity, expanded entry by entry.
No Hermiticity hypothesis is needed for this identity. -/
private theorem frobeniusSq_sub_real_scalar_one_zero_diag_aux
    [DecidableEq m] (X : Matrix m m ℂ) (c : ℝ) :
    frobeniusSq (X - (c : ℂ) • (1 : Matrix m m ℂ)) =
      frobeniusSq X + (Fintype.card m : ℝ) * c ^ 2 -
        2 * c * (Matrix.trace X).re := by
  have hentry (i j : m) :
      Complex.normSq ((X - (c : ℂ) • (1 : Matrix m m ℂ)) i j) =
        Complex.normSq (X i j) +
          (if j = i then c ^ 2 - 2 * c * (X i i).re else 0) := by
    by_cases h : j = i
    · subst j
      simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] using (normSq_sub_real_zero_diag_aux (X i i) c)
    · have h' : i ≠ j := Ne.symm h
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, h, h']
  calc
    frobeniusSq (X - (c : ℂ) • (1 : Matrix m m ℂ)) =
        ∑ i : m, ((∑ j : m, Complex.normSq (X i j)) +
          (c ^ 2 - 2 * c * (X i i).re)) := by
      unfold frobeniusSq
      apply Finset.sum_congr rfl
      intro i _
      simp only [hentry, Finset.sum_add_distrib]
      congr 1
      simp
    _ = frobeniusSq X + (Fintype.card m : ℝ) * c ^ 2 -
        2 * c * (Matrix.trace X).re := by
      simp only [frobeniusSq, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply,
        Complex.re_sum] <;> ring

/-- Zero squared Frobenius norm detects the zero matrix, including in
rectangular dimensions. Each summand is nonnegative. -/
private theorem frobeniusSq_eq_zero_iff_zero_diag_aux
    (X : Matrix m n ℂ) : frobeniusSq X = 0 ↔ X = 0 := by
  classical
  constructor
  · intro h
    unfold frobeniusSq at h
    apply Matrix.ext
    intro i j
    have hi : (∑ k : n, Complex.normSq (X i k)) ≤
        ∑ l : m, ∑ k : n, Complex.normSq (X l k) := by
      exact Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg
          (fun k _ => Complex.normSq_nonneg (X l k)))
        (Finset.mem_univ i)
    have hij : Complex.normSq (X i j) ≤
        ∑ k : n, Complex.normSq (X i k) := by
      exact Finset.single_le_sum
        (fun k _ => Complex.normSq_nonneg (X i k))
        (Finset.mem_univ j)
    rw [h] at hi
    have hz : Complex.normSq (X i j) = 0 :=
      le_antisymm (le_trans hij hi) (Complex.normSq_nonneg (X i j))
    simpa only [Matrix.zero_apply] using (Complex.normSq_eq_zero.mp hz)
  · rintro rfl
    simp [frobeniusSq]

set_option maxHeartbeats 1000000 in
/-- The full square-sum defect. Unfolding the right side yields
`r * ∑ i, ∑ j, normSq (G i j - (s/r) * δᵢⱼ)`.
No comparison of the row and column dimensions is needed here. -/
theorem frobeniusSq_gram_row_defect_eq_centered
    [DecidableEq m] (B : Matrix m n ℂ) (hr : 0 < Fintype.card m) :
    (Fintype.card m : ℝ) * frobeniusSq (B * Bᴴ) - frobeniusSq B ^ 2 =
      (Fintype.card m : ℝ) *
        frobeniusSq ((B * Bᴴ) -
          ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
            (1 : Matrix m m ℂ)) := by
  have hrR : 0 < (Fintype.card m : ℝ) := by exact_mod_cast hr
  rw [frobeniusSq_sub_real_scalar_one_zero_diag_aux,
    re_trace_mul_adjoint B]
  field_simp [ne_of_gt hrR] <;> ring

/-- Equality in the row-dimension Gram bound, with both implications.
The row count is strictly positive; B need not be nonzero. -/
theorem frobeniusSq_gram_row_eq_iff_scalar_one
    [DecidableEq m] (B : Matrix m n ℂ) (hr : 0 < Fintype.card m) :
    ((Fintype.card m : ℝ) * frobeniusSq (B * Bᴴ) =
      frobeniusSq B ^ 2) ↔
      B * Bᴴ = ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
        (1 : Matrix m m ℂ) := by
  have hrR : 0 < (Fintype.card m : ℝ) := by exact_mod_cast hr
  have hdef := frobeniusSq_gram_row_defect_eq_centered B hr
  constructor
  · intro heq
    rw [heq, sub_self] at hdef
    have hz : frobeniusSq ((B * Bᴴ) -
        ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
          (1 : Matrix m m ℂ)) = 0 :=
      (mul_eq_zero.mp hdef.symm).resolve_left (ne_of_gt hrR)
    exact sub_eq_zero.mp ((frobeniusSq_eq_zero_iff_zero_diag_aux _).mp hz)
  · intro hG
    have hz : frobeniusSq ((B * Bᴴ) -
        ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
          (1 : Matrix m m ℂ)) = 0 := by
      rw [hG, sub_self] <;> simp [frobeniusSq]
    rw [hz, mul_zero] at hdef
    exact sub_eq_zero.mp hdef

/-- Specialize the original exact expansion to A = D = 0, then identify
both Gram norms by the already defined `frobeniusSq_gram_eq`. -/
theorem zero_diagonal_block_trace_four_eq_two_gram
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) :
    (Matrix.trace ((Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ
      (0 : Matrix n n ℂ)) ^ 4)).re = 2 * frobeniusSq (B * Bᴴ) := by
  have hm : (0 : Matrix m m ℂ).IsHermitian := by
    change (0 : Matrix m m ℂ)ᴴ = 0
    simp
  have hn : (0 : Matrix n n ℂ).IsHermitian := by
    change (0 : Matrix n n ℂ)ᴴ = 0
    simp
  have hz : frobeniusSq (0 : Matrix m n ℂ) = 0 := by
    simp [frobeniusSq]
  have he := diagonal_block_exact (0 : Matrix m m ℂ) B
    (0 : Matrix n n ℂ) hm hn
  rw [← frobeniusSq_gram_eq B] at he
  simpa [hz, two_mul] using he

/-- The previous minimum-dimension bound specialized to zero diagonal
blocks. This is a direct reuse, not a new proof of the bound. -/
theorem zero_diagonal_block_gap_ge_two_frobenius_min_card
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) :
    2 * frobeniusSq B ^ 2 ≤
      (↑(min (Fintype.card m) (Fintype.card n)) : ℝ) *
        (Matrix.trace ((Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ
          (0 : Matrix n n ℂ)) ^ 4)).re := by
  have hm : (0 : Matrix m m ℂ).IsHermitian := by
    change (0 : Matrix m m ℂ)ᴴ = 0
    simp
  have hn : (0 : Matrix n n ℂ).IsHermitian := by
    change (0 : Matrix n n ℂ)ᴴ = 0
    simp
  have hH : (Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ
      (0 : Matrix n n ℂ)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hm rfl hn
  simpa using (diagonal_block_gap_ge_two_frobenius_min_card
    (0 : Matrix m m ℂ) B (0 : Matrix n n ℂ) hH)

/-- Main theorem: exact equality in the original smaller-dimension bound
for zero diagonal blocks, when 0 < card m ≤ card n. -/
theorem zero_diagonal_block_min_card_eq_iff_gram_scalar_one
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ)
    (hr : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n) :
    (2 * frobeniusSq B ^ 2 =
      (↑(min (Fintype.card m) (Fintype.card n)) : ℝ) *
        (Matrix.trace ((Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ
          (0 : Matrix n n ℂ)) ^ 4)).re) ↔
      B * Bᴴ = ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
        (1 : Matrix m m ℂ) := by
  rw [min_eq_left hmn, zero_diagonal_block_trace_four_eq_two_gram]
  constructor
  · intro heq
    apply (frobeniusSq_gram_row_eq_iff_scalar_one B hr).mp
    nlinarith only [heq]
  · intro hG
    have heq := (frobeniusSq_gram_row_eq_iff_scalar_one B hr).mpr hG
    nlinarith only [heq]

end
end AudenaertP4

-- Kernel audit commands for the pinned environment; not executed here.
#print axioms AudenaertP4.diagonal_block_exact
#print axioms AudenaertP4.frobeniusSq_gram_eq
#print axioms AudenaertP4.diagonal_block_gap_ge_two_frobenius_min_card
#print axioms AudenaertP4.frobeniusSq_gram_row_defect_eq_centered
#print axioms AudenaertP4.frobeniusSq_gram_row_eq_iff_scalar_one
#print axioms AudenaertP4.zero_diagonal_block_trace_four_eq_two_gram
#print axioms AudenaertP4.zero_diagonal_block_gap_ge_two_frobenius_min_card
#print axioms AudenaertP4.zero_diagonal_block_min_card_eq_iff_gram_scalar_one
