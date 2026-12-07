import AudenaertP6EvenBlockTraceSplit
import AudenaertP6RectangularHermitianResidual
import AudenaertP6CommutingGramSOS

/-!
# Audenaert p = 6: the Hermitian ABD estimate

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the three imported local modules and their prerequisites first.
The definitions of the actual block parts and Frobenius square are imported.
The rectangular residual identity and the square-matrix Gram SOS are used
without reproving either. The new bridge traces both diagonal blocks of
Y X^j Y X^k and reverses the five indices in the first contribution.

For H = [A B; Bᴴ D], X = diag(A,D), Y = offdiag(B,Bᴴ), the real excess
is Re tr(H^6) - Re tr(X^6) - Re tr(Y^6). There is no PSD assumption,
no nonempty-index assumption, and no conclusion about other exponents.

Validation: source-level proof; not compiled in this delivery environment.
The kernel audit commands below are included for execution in the pinned
project. The public residual/SOS signatures were checked against upstream;
the even-split dependency was read from the preceding local delivery.
-/

open scoped BigOperators Matrix

namespace AudenaertP6HermitianSharpABD

noncomputable section

open AudenaertP4 (frobeniusSq frobeniusSq_nonneg)
open AudenaertP6EvenBlockTraceSplit (diagPart offPart block_trace_six_excess_exact)
open AudenaertP6RectangularHermitianResidual (rectangular_hermitian_residual)
open AudenaertP6CommutingGramSOS (leftPlusRight leftMinusRight trace_fourth_word_gram_sos)

variable {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

private theorem trace_diagonal_blocks_aux
    (P : Matrix m m ℂ) (Q : Matrix m n ℂ)
    (R : Matrix n m ℂ) (S : Matrix n n ℂ) :
    Matrix.trace (Matrix.fromBlocks P Q R S) =
      Matrix.trace P + Matrix.trace S := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- The actual word has exactly the displayed two diagonal blocks.
This holds for arbitrary powers, with no Hermiticity assumption. -/
theorem block_second_word_matrix
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (j k : ℕ) :
    offPart B * (diagPart A D)^j * offPart B * (diagPart A D)^k =
      Matrix.fromBlocks (B * D^j * Bᴴ * A^k) 0 0
        (Bᴴ * A^j * B * D^k) := by
  simp only [diagPart, offPart, Matrix.fromBlocks_diagonal_pow,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero]

/-- Trace both actual blocks, and rotate the upper trace to the n-indexed
rectangular word. No matrix factors are interchanged outside trace. -/
theorem block_second_word_trace
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (j k : ℕ) :
    Matrix.trace (offPart B * (diagPart A D)^j * offPart B * (diagPart A D)^k) =
      Matrix.trace (Bᴴ * A^k * B * D^j) +
        Matrix.trace (Bᴴ * A^j * B * D^k) := by
  have hcycle : Matrix.trace (B * D^j * Bᴴ * A^k) =
      Matrix.trace (Bᴴ * A^k * B * D^j) := by
    simpa only [Matrix.mul_assoc] using
      (Matrix.trace_mul_comm (B * D^j) (Bᴴ * A^k))
  rw [block_second_word_matrix A B D j k, trace_diagonal_blocks_aux, hcycle]

-- All five indices occur once, including the middle index 2.
private theorem reverse_five_words (f : ℕ → ℕ → ℂ) :
    (∑ j ∈ Finset.range 5, f (4-j) j) =
      ∑ j ∈ Finset.range 5, f j (4-j) := by
  norm_num [Finset.sum_range_succ] <;> ring

/-- Exact complex bridge from the two-letter coefficient of the full block
matrix to the sum used in the rectangular residual identity. -/
theorem block_second_word_sum_rectangular
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    (3 : ℂ) * (∑ j ∈ Finset.range 5,
      Matrix.trace (offPart B * (diagPart A D)^j * offPart B * (diagPart A D)^(4-j))) =
      6 * (∑ j ∈ Finset.range 5,
        Matrix.trace (Bᴴ * A^j * B * D^(4-j))) := by
  have hrev : (∑ j ∈ Finset.range 5,
      Matrix.trace (Bᴴ * A^(4-j) * B * D^j)) =
      ∑ j ∈ Finset.range 5, Matrix.trace (Bᴴ * A^j * B * D^(4-j)) :=
    reverse_five_words (fun j k => Matrix.trace (Bᴴ * A^j * B * D^k))
  simp only [block_second_word_trace, Finset.sum_add_distrib]
  rw [hrev]
  ring

/-- Real bridge, in exactly the normalization of the imported residual. -/
theorem block_second_word_sum_rectangular_re
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    ((3 : ℂ) * (∑ j ∈ Finset.range 5,
      Matrix.trace (offPart B * (diagPart A D)^j * offPart B * (diagPart A D)^(4-j)))).re =
      6 * (∑ j ∈ Finset.range 5,
        Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re := by
  have h := congrArg Complex.re (block_second_word_sum_rectangular A B D)
  -- Do not expand the real part on the left: retain the coefficient form.
  calc
    _ = ((6 : ℂ) * (∑ j ∈ Finset.range 5,
        Matrix.trace (Bᴴ * A^j * B * D^(4-j)))).re := h
    _ = _ := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]

/-- The actual complex Hermitian block excess controls 6 times the squared
Frobenius norm of ABD. No PSD or commutation hypothesis is needed.
The real part is taken on each trace, as in the imported Frobenius formulas. -/
theorem hermitian_block_six_excess_ge_six_ABD
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    6 * frobeniusSq (A * B * D) ≤
      (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
        (Matrix.trace ((diagPart A D)^6)).re -
        (Matrix.trace ((offPart B)^6)).re := by
  obtain ⟨hA, _hBC, _hCB, hD⟩ := Matrix.isHermitian_fromBlocks_iff.mp hH
  let X := diagPart A D
  let Y := offPart B
  have hX : X.IsHermitian := by
    change (Matrix.fromBlocks A (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) D).IsHermitian
    exact Matrix.IsHermitian.fromBlocks hA (by simp) hD
  have hY : Y.IsHermitian := by
    change (Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ (0 : Matrix n n ℂ)).IsHermitian
    have hm : (0 : Matrix m m ℂ).IsHermitian := Matrix.isHermitian_zero
    have hn : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
    exact Matrix.IsHermitian.fromBlocks hm rfl hn

  -- Use the already established actual even trace splitting.
  have hsplit := congrArg Complex.re (block_trace_six_excess_exact A B D)
  simp only [Complex.sub_re, Complex.add_re] at hsplit
  change (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
      (Matrix.trace (X^6)).re - (Matrix.trace (Y^6)).re =
        ((3 : ℂ) * (∑ j ∈ Finset.range 5,
          Matrix.trace (Y * X^j * Y * X^(4-j)))).re +
        ((3 : ℂ) * (∑ j ∈ Finset.range 5,
          Matrix.trace (X * Y^j * X * Y^(4-j)))).re at hsplit

  have hbridge : ((3 : ℂ) * (∑ j ∈ Finset.range 5,
      Matrix.trace (Y * X^j * Y * X^(4-j)))).re =
      6 * (∑ j ∈ Finset.range 5,
        Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re :=
    block_second_word_sum_rectangular_re A B D

  -- All three imported rectangular residual squares are nonnegative.
  have hres := rectangular_hermitian_residual A B D hA hD
  dsimp only at hres
  have htwo : 6 * frobeniusSq (A * B * D) ≤
      6 * (∑ j ∈ Finset.range 5,
        Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re := by
    linarith only [hres, frobeniusSq_nonneg (A * (A * B + B * D)),
      frobeniusSq_nonneg ((A * B + B * D) * D),
      frobeniusSq_nonneg (A^2 * B - B * D^2)]

  -- The other even coefficient is the imported Gram SOS with Hermitian Y.
  -- Xᴴ = X identifies it with precisely the fourth-order word coefficient.
  have hsos := trace_fourth_word_gram_sos X Y hY
  rw [hX.eq] at hsos
  have hfour : 0 ≤ ((3 : ℂ) * (∑ j ∈ Finset.range 5,
      Matrix.trace (X * Y^j * X * Y^(4-j)))).re := by
    rw [hsos]
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (frobeniusSq_nonneg _))
        (mul_nonneg (by norm_num) (frobeniusSq_nonneg _)))
      (frobeniusSq_nonneg _))

  change 6 * frobeniusSq (A * B * D) ≤
    (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
      (Matrix.trace (X^6)).re - (Matrix.trace (Y^6)).re
  rw [hsplit, hbridge]
  linarith only [htwo, hfour]

end
end AudenaertP6HermitianSharpABD

#print axioms AudenaertP6EvenBlockTraceSplit.block_trace_six_excess_exact
#print axioms AudenaertP6RectangularHermitianResidual.rectangular_hermitian_residual
#print axioms AudenaertP6CommutingGramSOS.trace_fourth_word_gram_sos
#print axioms AudenaertP6HermitianSharpABD.block_second_word_matrix
#print axioms AudenaertP6HermitianSharpABD.block_second_word_trace
#print axioms AudenaertP6HermitianSharpABD.block_second_word_sum_rectangular
#print axioms AudenaertP6HermitianSharpABD.block_second_word_sum_rectangular_re
#print axioms AudenaertP6HermitianSharpABD.hermitian_block_six_excess_ge_six_ABD
