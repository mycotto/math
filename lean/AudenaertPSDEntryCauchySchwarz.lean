import AudenaertP4DiagonalBlocks
import Mathlib.Analysis.Matrix.PosDef

/-!
# Entrywise Cauchy-Schwarz and the Frobenius bound for PSD block matrices

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream `AudenaertP4DiagonalBlocks.lean`, blob
`d1414d86cbde137d1e596b265368bb72dad404f9`, supplies the original
`frobeniusSq` definition. Build that local import first.

The entrywise inequality is obtained from the actual two-dimensional
principal submatrix with indices `Sum.inl i` and `Sum.inr j`, using
Mathlib's PSD submatrix and determinant nonnegativity theorems.
There is no division by a diagonal entry; zero diagonals and empty
index types are allowed. No AB/BD annihilation lemma is reproved.

Validation: independently checked on the pinned toolchain; the audits
below report only standard Lean axioms.
-/

open scoped BigOperators Matrix ComplexOrder

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A genuine PSD complex block matrix satisfies the entrywise
Cauchy-Schwarz inequality. The proof uses a 2-by-2 principal submatrix,
not an additional hypothesis on its determinant. -/
theorem psd_offDiagonal_entry_normSq_le
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (i : m) (j : n) :
    Complex.normSq (B i j) ≤ (A i i).re * (D j j).re := by
  let H : Matrix (m ⊕ n) (m ⊕ n) ℂ := Matrix.fromBlocks A B Bᴴ D
  let e : Fin 2 → m ⊕ n := fun k =>
    if k = 0 then Sum.inl i else Sum.inr j
  let C : Matrix (Fin 2) (Fin 2) ℂ := H.submatrix e e
  have hH' : H.PosSemidef := hH
  have hC : C.PosSemidef := hH'.submatrix e
  have he0 : e 0 = Sum.inl i := by simp [e]
  have he10 : (1 : Fin 2) ≠ 0 := by decide
  have he1 : e 1 = Sum.inr j := by simp only [e, he10, if_false]
  have h00 : C 0 0 = A i i := by
    change H (e 0) (e 0) = A i i
    rw [he0] <;> rfl
  have h01 : C 0 1 = B i j := by
    change H (e 0) (e 1) = B i j
    rw [he0, he1] <;> rfl
  have h10 : C 1 0 = star (B i j) := by
    change H (e 1) (e 0) = star (B i j)
    rw [he1, he0] <;> rfl
  have h11 : C 1 1 = D j j := by
    change H (e 1) (e 1) = D j j
    rw [he1] <;> rfl
  -- PSD diagonal entries are real and nonnegative in the complex order.
  have hA0 : 0 ≤ A i i := by
    rw [← h00]
    exact hC.diag_nonneg
  have hD0 : 0 ≤ D j j := by
    rw [← h11]
    exact hC.diag_nonneg
  have hAim : (A i i).im = 0 := (Complex.nonneg_iff.mp hA0).2.symm
  have hDim : (D j j).im = 0 := (Complex.nonneg_iff.mp hD0).2.symm
  -- In dimension two, the determinant is exactly the required defect.
  have hdet : 0 ≤ (Matrix.det C).re :=
    (Complex.nonneg_iff.mp hC.det_nonneg).1
  have hdet_eq : (Matrix.det C).re =
      (A i i).re * (D j j).re - Complex.normSq (B i j) := by
    rw [Matrix.det_fin_two, h00, h11, h01, h10]
    simp only [Complex.sub_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      hAim, hDim, zero_mul, sub_zero]
    <;> ring
  rw [hdet_eq] at hdet
  exact sub_nonneg.mp hdet

/-- The same entrywise inequality in the usual complex absolute-value
squared (norm squared) form. -/
theorem psd_offDiagonal_entry_norm_sq_le
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (i : m) (j : n) :
    ‖B i j‖ ^ 2 ≤ (A i i).re * (D j j).re := by
  simpa only [Complex.normSq_eq_norm_sq] using
    psd_offDiagonal_entry_normSq_le A B D hH i j

/-- A zero real diagonal entry on either side forces the corresponding
cross-block entry to vanish. No positive-diagonal hypothesis is needed. -/
theorem psd_offDiagonal_entry_eq_zero_of_diag_re_eq_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (i : m) (j : n) (hz : (A i i).re = 0 ∨ (D j j).re = 0) :
    B i j = 0 := by
  have hp : (A i i).re * (D j j).re = 0 := by
    rcases hz with h | h <;> simp [h]
  have h := psd_offDiagonal_entry_normSq_le A B D hH i j
  rw [hp] at h
  exact Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))

/-- Summing the entrywise bounds gives the real-trace product bound for
the existing squared Frobenius norm. No nonemptiness or rank assumption. -/
theorem psd_offDiagonal_frobeniusSq_le_trace_product
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    frobeniusSq B ≤ (Matrix.trace A).re * (Matrix.trace D).re := by
  unfold frobeniusSq
  calc
    (∑ i : m, ∑ j : n, Complex.normSq (B i j)) ≤
        ∑ i : m, ∑ j : n, (A i i).re * (D j j).re :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        psd_offDiagonal_entry_normSq_le A B D hH i j))
    _ = (∑ i : m, (A i i).re) * (∑ j : n, (D j j).re) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = (Matrix.trace A).re * (Matrix.trace D).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

end
end AudenaertP4

#print axioms AudenaertP4.psd_offDiagonal_entry_normSq_le
#print axioms AudenaertP4.psd_offDiagonal_entry_norm_sq_le
#print axioms AudenaertP4.psd_offDiagonal_entry_eq_zero_of_diag_re_eq_zero
#print axioms AudenaertP4.psd_offDiagonal_frobeniusSq_le_trace_product
