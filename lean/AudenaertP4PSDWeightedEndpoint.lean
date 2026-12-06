import AudenaertP4PSDQuarter

/-!
# Audenaert p = 4: PSD weighted endpoint region

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: mycotto/math, lean/AudenaertP4PSDQuarter.lean,
blob 998fe0fc892d0a6497c6a558d3076b077f356e0d (verified upstream).

The original excess, Frobenius square, polarization, and PSD mixed-trace
nonnegativity are reused. Only the region 2*a*b <= max(a^2,b^2) is treated.
No positivity assumption on the mixed trace is added to the main theorem.
This module has been independently compiled and axiom-audited with the pinned toolchain.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Real-weighted polarization of the existing Frobenius square. First
expand entrywise in terms of the unweighted Frobenius squares, then use
the imported rectangular mixed-trace polarization. -/
theorem frobeniusSq_real_weighted_mixed_trace
    (X Y : Matrix m n ℂ) (a b : ℝ) :
    frobeniusSq (a • X + b • Y) =
      a ^ 2 * frobeniusSq X + b ^ 2 * frobeniusSq Y +
        (2 * a * b) * (Matrix.trace (X * Yᴴ)).re := by
  calc
    frobeniusSq (a • X + b • Y) =
        a ^ 2 * frobeniusSq X + b ^ 2 * frobeniusSq Y +
          (a * b) * (frobeniusSq (X + Y) - frobeniusSq X - frobeniusSq Y) := by
      classical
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
    _ = _ := by
      rw [frobeniusSq_add_rectangular_mixed_trace X Y]
      ring

/-- Weighted endpoint estimate for actual PSD complex block matrices.
The weights may have either sign, including zero. The only restriction
on them is 2*a*b <= max(a^2,b^2). No dimension or nonemptiness condition
is imposed. The three nonnegative quantities in the exact excess are
controlled separately by M = max(a^2,b^2). -/
theorem mixed_frobeniusSq_le_weighted_endpoint_gram_excess_of_psd
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (a b : ℝ) (hab : 2 * a * b ≤ max (a ^ 2) (b ^ 2)) :
    frobeniusSq (a • (A * B) + b • (B * D)) ≤
      (max (a ^ 2) (b ^ 2) / 4) * diagonalBlockGramExcess A B D := by
  -- Extract the actual PSD diagonal blocks, as in the verified quarter theorem.
  have h11 : (Matrix.fromBlocks A B Bᴴ D).submatrix
      (Sum.inl : m → m ⊕ n) (Sum.inl : m → m ⊕ n) = A := by
    apply Matrix.ext
    intro i j
    rfl
  have h22 : (Matrix.fromBlocks A B Bᴴ D).submatrix
      (Sum.inr : n → m ⊕ n) (Sum.inr : n → m ⊕ n) = D := by
    apply Matrix.ext
    intro i j
    rfl
  have hA : A.PosSemidef := by
    rw [← h11]
    exact hH.submatrix (Sum.inl : m → m ⊕ n)
  have hD : D.PosSemidef := by
    rw [← h22]
    exact hH.submatrix (Sum.inr : n → m ⊕ n)

  let X : Matrix m n ℂ := A * B
  let Y : Matrix m n ℂ := B * D
  let E : ℝ := diagonalBlockGramExcess A B D
  let M : ℝ := max (a ^ 2) (b ^ 2)
  let c : ℝ := (Matrix.trace (X * Yᴴ)).re
  change frobeniusSq (a • X + b • Y) ≤ (M / 4) * E
  have hc : 0 ≤ c :=
    gram_excess_mixed_trace_nonneg_of_diagonal_psd A B D hA hD
  have hex : E = 2 * frobeniusSq X + 2 * frobeniusSq Y +
      2 * frobeniusSq (X + Y) :=
    diagonal_block_gram_excess_exact A B D hH.isHermitian
  have hpol : frobeniusSq (X + Y) =
      frobeniusSq X + frobeniusSq Y + 2 * c :=
    frobeniusSq_add_rectangular_mixed_trace X Y
  have hE : E = 4 * (frobeniusSq X + frobeniusSq Y + c) := by
    rw [hex, hpol]
    ring

  -- The sign of ab itself need not be positive: only c >= 0 is used.
  have haM : a ^ 2 ≤ M := le_max_left _ _
  have hbM : b ^ 2 ≤ M := le_max_right _ _
  have habM : 2 * a * b ≤ M := hab
  have hX : a ^ 2 * frobeniusSq X ≤ M * frobeniusSq X :=
    mul_le_mul_of_nonneg_right haM (frobeniusSq_nonneg X)
  have hY : b ^ 2 * frobeniusSq Y ≤ M * frobeniusSq Y :=
    mul_le_mul_of_nonneg_right hbM (frobeniusSq_nonneg Y)
  have hC : (2 * a * b) * c ≤ M * c :=
    mul_le_mul_of_nonneg_right habM hc
  calc
    frobeniusSq (a • X + b • Y) =
        a ^ 2 * frobeniusSq X + b ^ 2 * frobeniusSq Y +
          (2 * a * b) * c := frobeniusSq_real_weighted_mixed_trace X Y a b
    _ ≤ M * frobeniusSq X + M * frobeniusSq Y + M * c :=
      add_le_add (add_le_add hX hY) hC
    _ = (M / 4) * E := by
      rw [hE]
      ring

end
end AudenaertP4

#print axioms AudenaertP4.frobeniusSq_add_rectangular_mixed_trace
#print axioms AudenaertP4.diagonal_block_gram_excess_exact
#print axioms AudenaertP4.gram_excess_mixed_trace_nonneg_of_diagonal_psd
#print axioms AudenaertP4.frobeniusSq_real_weighted_mixed_trace
#print axioms AudenaertP4.mixed_frobeniusSq_le_weighted_endpoint_gram_excess_of_psd
