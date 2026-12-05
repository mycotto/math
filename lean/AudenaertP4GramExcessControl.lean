import AudenaertP4QuantitativeGap

/-!
# Mixed-product control by the excess in the fourth-trace Gram bound

Base repository: mycotto/math @ 9c8692897b869f9dafa267f1ce46f8e535075a6f.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the original imports first, then this module.
The original exact trace expansion, Gram equality and Frobenius definition
are reused; the lower bound and its equality case are not reproved.
Validation: source review only; no local Lean executable. The audit commands
below have not been executed on this new module.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The excess over twice the squared Frobenius norm of the left Gram matrix.
The name avoids confusing the real excess with the diagonal block `D`. -/
def diagonalBlockGramExcess [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) : ℝ :=
  (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
    (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re -
    2 * frobeniusSq (B * Bᴴ)

/-- Each mixed squared Frobenius norm is at most half the actual excess.
No dimension or nonemptiness restriction is imposed. -/
theorem mixed_frobeniusSq_le_half_gram_excess
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian) :
    frobeniusSq (A * B) ≤ diagonalBlockGramExcess A B D / 2 ∧
    frobeniusSq (B * D) ≤ diagonalBlockGramExcess A B D / 2 ∧
    frobeniusSq (A * B + B * D) ≤ diagonalBlockGramExcess A B D / 2 := by
  obtain ⟨hA, _hBC, _hCB, hD⟩ := Matrix.isHermitian_fromBlocks_iff.mp hH
  have hex : diagonalBlockGramExcess A B D =
      2 * frobeniusSq (A * B) + 2 * frobeniusSq (B * D) +
        2 * frobeniusSq (A * B + B * D) := by
    unfold diagonalBlockGramExcess
    rw [diagonal_block_exact A B D hA hD, ← frobeniusSq_gram_eq B]
    ring
  have hab := frobeniusSq_nonneg (A * B)
  have hbd := frobeniusSq_nonneg (B * D)
  have hadd := frobeniusSq_nonneg (A * B + B * D)
  exact ⟨by linarith only [hex, hbd, hadd],
    by linarith only [hex, hab, hadd],
    by linarith only [hex, hab, hbd]⟩

end
end AudenaertP4

#print axioms AudenaertP4.diagonal_block_exact
#print axioms AudenaertP4.frobeniusSq_gram_eq
#print axioms AudenaertP4.frobeniusSq_nonneg
#print axioms AudenaertP4.mixed_frobeniusSq_le_half_gram_excess
