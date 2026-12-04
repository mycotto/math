import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option autoImplicit false

namespace GramEntryBound

/-- The finite-sum estimate. On complex numbers `star` is conjugation. -/
theorem norm_sum_mul_star_le_finset {J : Type*} (s : Finset J)
    (x y : J → ℂ) :
    ‖∑ j ∈ s, x j * star (y j)‖ ≤ ∑ j ∈ s, ‖x j‖ * ‖y j‖ := by
  calc
    ‖∑ j ∈ s, x j * star (y j)‖
        ≤ ∑ j ∈ s, ‖x j * star (y j)‖ :=
          norm_sum_le s (fun j => x j * star (y j))
    _ = ∑ j ∈ s, ‖x j‖ * ‖y j‖ := by
      simp only [Complex.norm_mul, norm_star]

/-- Arbitrary finite sequences, with no nonemptiness requirement. -/
theorem norm_sum_mul_star_le {J : Type*} [Fintype J]
    (x y : J → ℂ) :
    ‖∑ j, x j * star (y j)‖ ≤ ∑ j, ‖x j‖ * ‖y j‖ :=
  norm_sum_mul_star_le_finset Finset.univ x y

/-- The real matrix obtained by taking the modulus of each entry. -/
noncomputable def entrywiseNorm {I J : Type*} (A : Matrix I J ℂ) : Matrix I J ℝ :=
  Matrix.of (fun i j => ‖A i j‖)

/-- Entry comparison for the actual matrix products AA* and BBᵀ.
    No assumption on the row indices, number of rows, or nonzero columns. -/
theorem gram_entry_le {I J : Type*} [Fintype J]
    (A : Matrix I J ℂ) (r s : I) :
    ‖(A * A.conjTranspose) r s‖ ≤
      (entrywiseNorm A * (entrywiseNorm A).transpose) r s := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply]
  change ‖∑ j, A r j * star (A s j)‖ ≤ ∑ j, ‖A r j‖ * ‖A s j‖
  exact norm_sum_mul_star_le (fun j => A r j) (fun j => A s j)

/-- Specialization to an arbitrary complex two-row matrix. -/
theorem two_row_gram_offdiag_le {J : Type*} [Fintype J]
    (A : Matrix (Fin 2) J ℂ) :
    ‖(A * A.conjTranspose) 0 1‖ ≤
      (entrywiseNorm A * (entrywiseNorm A).transpose) 0 1 :=
  gram_entry_le A 0 1

/-- With zero columns (empty column index), both Gram entries are zero. -/
theorem empty_columns_gram_entries {I J : Type*} [Fintype J] [IsEmpty J]
    (A : Matrix I J ℂ) (r s : I) :
    (A * A.conjTranspose) r s = 0 ∧
      (entrywiseNorm A * (entrywiseNorm A).transpose) r s = 0 := by
  constructor <;> simp [Matrix.mul_apply]

/-- An identically zero column contributes zero to both Gram sums. -/
theorem zero_column_terms {I J : Type*} (A : Matrix I J ℂ)
    (j : J) (h : ∀ i, A i j = 0) (r s : I) :
    A r j * star (A s j) = 0 ∧
      entrywiseNorm A r j * entrywiseNorm A s j = 0 := by
  change A r j * star (A s j) = 0 ∧ ‖A r j‖ * ‖A s j‖ = 0
  simp [h r, h s]

end GramEntryBound

#print axioms GramEntryBound.norm_sum_mul_star_le_finset
#print axioms GramEntryBound.norm_sum_mul_star_le
#print axioms GramEntryBound.entrywiseNorm
#print axioms GramEntryBound.gram_entry_le
#print axioms GramEntryBound.two_row_gram_offdiag_le
#print axioms GramEntryBound.empty_columns_gram_entries
#print axioms GramEntryBound.zero_column_terms
