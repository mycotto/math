import AudenaertP4QuantitativeGap

/-!
# Dimension-explicit fourth-power trace gap

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: mycotto/math, lean/AudenaertP4QuantitativeGap.lean
(blob a4c16f1f28553f396ff12535dce8538b4c7b99aa).

Use finite Cauchy–Schwarz on the real diagonal of B Bᴴ, then bound
its diagonal square sum by its full Frobenius square. The quantitative
trace-gap bound is imported, not reproved. Empty index types are allowed.

Status: source-level proof; not compiled in this session.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Finite Cauchy–Schwarz on the real diagonal of the Gram matrix,
followed by the entrywise Frobenius bound. No division by dimension. -/
theorem frobeniusSq_sq_le_card_mul_gram (B : Matrix m n ℂ) :
    frobeniusSq B ^ 2 ≤ (Fintype.card m : ℝ) * frobeniusSq (B * Bᴴ) := by
  classical
  let G : Matrix m m ℂ := B * Bᴴ
  have htrace : (∑ i : m, (G i i).re) = frobeniusSq B := by
    calc
      (∑ i : m, (G i i).re) = (Matrix.trace G).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      _ = frobeniusSq B := re_trace_mul_adjoint B
  have hcs : (∑ i : m, (G i i).re) ^ 2 ≤
      (Fintype.card m : ℝ) * ∑ i : m, (G i i).re ^ 2 := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset m)
        (fun _ : m => (1 : ℝ)) (fun i : m => (G i i).re))
  have hdiag : (∑ i : m, (G i i).re ^ 2) ≤ frobeniusSq G := by
    unfold frobeniusSq
    apply Finset.sum_le_sum
    intro i _hi
    calc
      (G i i).re ^ 2 ≤ Complex.normSq (G i i) := by
        rw [Complex.normSq_apply, pow_two]
        exact le_add_of_nonneg_right (mul_self_nonneg _)
      _ ≤ ∑ j : m, Complex.normSq (G i j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (G i j))
          (Finset.mem_univ i)
  have hcard : 0 ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
  calc
    frobeniusSq B ^ 2 = (∑ i : m, (G i i).re) ^ 2 := by rw [htrace]
    _ ≤ (Fintype.card m : ℝ) * ∑ i : m, (G i i).re ^ 2 := hcs
    _ ≤ (Fintype.card m : ℝ) * frobeniusSq G :=
      mul_le_mul_of_nonneg_left hdiag hcard

/-- Dimension-explicit bound for every Hermitian block matrix.
The trace gap is written using real parts, exactly as in the upstream theorem. -/
theorem diagonal_block_gap_ge_dimension [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    2 * frobeniusSq B ^ 2 ≤ (Fintype.card m : ℝ) *
      ((Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
        (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re) := by
  have hcard : 0 ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
  calc
    2 * frobeniusSq B ^ 2 ≤
        2 * ((Fintype.card m : ℝ) * frobeniusSq (B * Bᴴ)) :=
      mul_le_mul_of_nonneg_left (frobeniusSq_sq_le_card_mul_gram B) (by norm_num)
    _ = (Fintype.card m : ℝ) * (2 * frobeniusSq (B * Bᴴ)) := by ring
    _ ≤ (Fintype.card m : ℝ) *
        ((Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
          (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re) :=
      mul_le_mul_of_nonneg_left (diagonal_block_gap_ge_two_gram A B D hH) hcard
  exact le_rfl

/-- The same inequality for an explicitly named Hermitian matrix H. -/
theorem diagonal_block_gap_ge_dimension_of_eq [DecidableEq m] [DecidableEq n]
    (H : Matrix (m ⊕ n) (m ⊕ n) ℂ)
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : H.IsHermitian) (hblock : H = Matrix.fromBlocks A B Bᴴ D) :
    2 * frobeniusSq B ^ 2 ≤ (Fintype.card m : ℝ) *
      ((Matrix.trace (H ^ 4)).re - (Matrix.trace (A ^ 4)).re -
        (Matrix.trace (D ^ 4)).re) := by
  rw [hblock] at hH ⊢
  exact diagonal_block_gap_ge_dimension A B D hH

end
end AudenaertP4

-- Kernel audit commands (not executed in this session).
#print axioms AudenaertP4.re_trace_mul_adjoint
#print axioms AudenaertP4.diagonal_block_gap_ge_two_gram
#print axioms AudenaertP4.frobeniusSq_sq_le_card_mul_gram
#print axioms AudenaertP4.diagonal_block_gap_ge_dimension
#print axioms AudenaertP4.diagonal_block_gap_ge_dimension_of_eq
