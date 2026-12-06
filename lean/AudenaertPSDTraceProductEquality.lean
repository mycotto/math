import AudenaertPSDEntryCauchySchwarz

/-!
# Equality in the PSD off-diagonal Frobenius / trace-product bound

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build AudenaertP4DiagonalBlocks and AudenaertPSDEntryCauchySchwarz first.
The original Frobenius square and the entrywise Cauchy-Schwarz theorem
are reused. No lower bound on either dimension or diagonal is required.
Only the equality criterion is addressed, not the weighted estimates or
AB/BD annihilation results.

Validation: independently compiled on the pinned Lean and Mathlib toolchain.
The axiom checks below can be rerun.
-/

open scoped BigOperators Matrix ComplexOrder

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The trace-product deficit is exactly the sum of all entrywise deficits.
This algebraic identity holds without any PSD hypothesis. -/
theorem psd_trace_product_deficit_eq_sum
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    (Matrix.trace A).re * (Matrix.trace D).re - frobeniusSq B =
      ∑ i : m, ∑ j : n,
        ((A i i).re * (D j j).re - Complex.normSq (B i j)) := by
  have hprod : (Matrix.trace A).re * (Matrix.trace D).re =
      ∑ i : m, ∑ j : n, (A i i).re * (D j j).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    rw [Finset.sum_mul] <;> simp only [Finset.mul_sum]
  rw [hprod, frobeniusSq] <;> simp only [Finset.sum_sub_distrib]

/-- Equality in the Frobenius bound iff every entrywise Cauchy-Schwarz
inequality is an equality. Empty index types and zero diagonal entries
are permitted. Each entrywise deficit is nonnegative by the imported
PSD result, and is bounded above by the total deficit. -/
theorem psd_offDiagonal_frobeniusSq_eq_trace_product_iff
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    frobeniusSq B = (Matrix.trace A).re * (Matrix.trace D).re ↔
      ∀ i : m, ∀ j : n,
        Complex.normSq (B i j) = (A i i).re * (D j j).re := by
  classical
  let f : m → n → ℝ := fun i j =>
    (A i i).re * (D j j).re - Complex.normSq (B i j)
  have hn (i : m) (j : n) : 0 ≤ f i j :=
    sub_nonneg.mpr (psd_offDiagonal_entry_normSq_le A B D hH i j)
  have hgap : (Matrix.trace A).re * (Matrix.trace D).re - frobeniusSq B =
      ∑ i : m, ∑ j : n, f i j :=
    psd_trace_product_deficit_eq_sum A B D
  constructor
  · intro heq i j
    have hsum : (∑ k : m, ∑ l : n, f k l) = 0 := by
      rw [← hgap, heq, sub_self]
    have hrow : (∑ l : n, f i l) ≤ ∑ k : m, ∑ l : n, f k l := by
      exact Finset.single_le_sum
        (fun k _ => Finset.sum_nonneg (fun l _ => hn k l))
        (Finset.mem_univ i)
    have hentry : f i j ≤ ∑ l : n, f i l := by
      exact Finset.single_le_sum (fun l _ => hn i l) (Finset.mem_univ j)
    rw [hsum] at hrow
    have hz : f i j = 0 := le_antisymm (hentry.trans hrow) (hn i j)
    exact (sub_eq_zero.mp (show (A i i).re * (D j j).re -
      Complex.normSq (B i j) = 0 from hz)).symm
  · intro heq
    have hz (i : m) (j : n) : f i j = 0 :=
      sub_eq_zero.mpr (heq i j).symm
    have hsum : (∑ i : m, ∑ j : n, f i j) = 0 := by
      simp only [hz, Finset.sum_const_zero]
    exact (sub_eq_zero.mp (hgap.trans hsum)).symm

/-- The actual cross principal submatrix, with the left index first.
The map from Fin 2 picks distinct indices in the two disjoint summands. -/
def traceProductCrossSubmatrix
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (i : m) (j : n) : Matrix (Fin 2) (Fin 2) ℂ :=
  let e : Fin 2 → m ⊕ n := fun k =>
    if k = 0 then Sum.inl i else Sum.inr j
  (Matrix.fromBlocks A B Bᴴ D).submatrix e e

/-- The determinant of the actual cross principal submatrix is the
complex embedding of its real entrywise deficit. This is only the
algebraic connection to principal minors, not a new proof of the bound. -/
theorem psd_trace_product_cross_det_eq_deficit
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (i : m) (j : n) :
    Matrix.det (traceProductCrossSubmatrix A B D i j) =
      (((A i i).re * (D j j).re - Complex.normSq (B i j) : ℝ) : ℂ) := by
  let H : Matrix (m ⊕ n) (m ⊕ n) ℂ := Matrix.fromBlocks A B Bᴴ D
  let e : Fin 2 → m ⊕ n := fun k =>
    if k = 0 then Sum.inl i else Sum.inr j
  let C : Matrix (Fin 2) (Fin 2) ℂ := H.submatrix e e
  change Matrix.det C = _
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
  have hA0 : 0 ≤ A i i := by
    rw [← h00]
    exact hC.diag_nonneg
  have hD0 : 0 ≤ D j j := by
    rw [← h11]
    exact hC.diag_nonneg
  have hAim : (A i i).im = 0 := (Complex.nonneg_iff.mp hA0).2.symm
  have hDim : (D j j).im = 0 := (Complex.nonneg_iff.mp hD0).2.symm
  apply Complex.ext
  · rw [Matrix.det_fin_two, h00, h11, h01, h10]
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, hAim, hDim, zero_mul, sub_zero] <;> ring
  · simpa only [Complex.ofReal_im] using
      (Complex.nonneg_iff.mp hC.det_nonneg).2.symm

/-- Equality iff every actual cross two-by-two principal minor is zero.
The universal quantifiers are deliberately not restricted to nonzero
entries or positive diagonals; for empty types they are vacuous. -/
theorem psd_offDiagonal_frobeniusSq_eq_trace_product_iff_cross_det_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    frobeniusSq B = (Matrix.trace A).re * (Matrix.trace D).re ↔
      ∀ i : m, ∀ j : n,
        Matrix.det (traceProductCrossSubmatrix A B D i j) = 0 := by
  rw [psd_offDiagonal_frobeniusSq_eq_trace_product_iff A B D hH]
  constructor
  · intro heq i j
    rw [psd_trace_product_cross_det_eq_deficit A B D hH i j,
      heq i j, sub_self, Complex.ofReal_zero]
  · intro hzero i j
    have hz := congrArg Complex.re (hzero i j)
    rw [psd_trace_product_cross_det_eq_deficit A B D hH i j,
      Complex.ofReal_re, Complex.zero_re] at hz
    exact (sub_eq_zero.mp hz).symm

end
end AudenaertP4

#print axioms AudenaertP4.psd_offDiagonal_entry_normSq_le
#print axioms AudenaertP4.psd_trace_product_deficit_eq_sum
#print axioms AudenaertP4.psd_offDiagonal_frobeniusSq_eq_trace_product_iff
#print axioms AudenaertP4.psd_trace_product_cross_det_eq_deficit
#print axioms AudenaertP4.psd_offDiagonal_frobeniusSq_eq_trace_product_iff_cross_det_zero
