import AudenaertP6PSDSharpABD
import AudenaertP6PSDGramStrict

/-!
# Audenaert p = 6: equality in the PSD ABD estimate

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Reuse the actual even trace split, rectangular PSD bound and strict fourth-word
Gram contribution. No new proof of the Gram SOS or its zero criterion is needed.
All finite index types, including empty types, are permitted.

Validation: source-level construction against the existing imported declarations.
The delivery environment has no Lean/Lake executable; compilation and the kernel
axiom reports have not been completed. With the imported modules built in the
pinned project, run `lake env lean AudenaertP6PSDEquality.lean`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP6PSDEquality

noncomputable section

open AudenaertP4 (frobeniusSq)
open AudenaertP6EvenBlockTraceSplit (diagPart offPart block_trace_six_excess_exact)
open AudenaertP6HermitianSharpABD (block_second_word_sum_rectangular_re)
open AudenaertP6PSDSharpABD (rectangular_psd_phi_ge_thirty_ABD)
open AudenaertP6PSDGramStrict (psd_block_fourth_word_gram_pos)

variable {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- Equality in the actual real sixth-trace excess bound occurs exactly
when the off-diagonal block vanishes, under positivity of the whole block.
The forward direction uses the two existing even contributions, and the
reverse direction is immediate from the genuine block matrices. -/
theorem psd_block_six_excess_eq_thirty_ABD_iff
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    ((Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
      (Matrix.trace ((diagPart A D)^6)).re -
      (Matrix.trace ((offPart B)^6)).re =
      30 * frobeniusSq (A * B * D)) ↔ B = 0 := by
  constructor
  · intro heq
    by_contra hB
    -- Restrict positivity to the two actual principal blocks.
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
    -- The genuine second-word coefficient is the rectangular contribution.
    have hsplit := congrArg Complex.re (block_trace_six_excess_exact A B D)
    simp only [Complex.sub_re, Complex.add_re] at hsplit
    rw [block_second_word_sum_rectangular_re A B D] at hsplit
    have htwo := rectangular_psd_phi_ge_thirty_ABD A B D hA hD
    -- Import strict positivity verbatim; do not recompute any Gram squares.
    have hfour := psd_block_fourth_word_gram_pos A B D hH hB
    dsimp only at hfour
    linarith only [heq, hsplit, htwo, hfour]
  · intro hB
    subst B
    have hdiag : Matrix.fromBlocks A (0 : Matrix m n ℂ)
        (0 : Matrix m n ℂ)ᴴ D = diagPart A D := by
      simp only [diagPart, Matrix.conjTranspose_zero]
    have hoff : offPart (0 : Matrix m n ℂ) =
        (0 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
      apply Matrix.ext
      intro i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [offPart, Matrix.conjTranspose_zero,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply]
    have hf : frobeniusSq (0 : Matrix m n ℂ) = 0 := by
      simp [frobeniusSq, Complex.normSq_zero]
    simp only [hdiag, hoff, zero_pow (by decide : (6 : ℕ) ≠ 0),
      Matrix.trace_zero, Complex.zero_re, sub_self, sub_zero,
      Matrix.mul_zero, Matrix.zero_mul, hf, mul_zero]

end
end AudenaertP6PSDEquality

#print axioms AudenaertP6EvenBlockTraceSplit.block_trace_six_excess_exact
#print axioms AudenaertP6HermitianSharpABD.block_second_word_sum_rectangular_re
#print axioms AudenaertP6PSDSharpABD.rectangular_psd_phi_ge_thirty_ABD
#print axioms AudenaertP6PSDGramStrict.psd_block_fourth_word_gram_pos
#print axioms AudenaertP6PSDEquality.psd_block_six_excess_eq_thirty_ABD_iff
