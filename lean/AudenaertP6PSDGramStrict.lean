import AudenaertP6GramSOSZero
import AudenaertPSDOffDiagonalSupport
import AudenaertP6EvenBlockTraceSplit

/-!
# Audenaert p = 6: strict positivity of the fourth-word Gram contribution

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Use the existing actual block parts, Gram SOS and zero criterion, and PSD
block support theorem. All index types are finite, including empty types.
No sixth-trace expansion or full PSD equality characterization is repeated.

Validation: source-level construction against the imported declarations
and pinned Mathlib signatures. Lean/Lake is absent in this environment;
toolchain download failed at DNS resolution. The kernel audit commands
below have not been executed. With the dependencies already built in the
pinned project, run `lake env lean AudenaertP6PSDGramStrict.lean`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP6PSDGramStrict

noncomputable section

open AudenaertP4 (frobeniusSq frobeniusSq_nonneg
  psd_offDiagonal_eq_zero_of_AB_eq_zero)
open AudenaertP6EvenBlockTraceSplit (diagPart offPart)
open AudenaertP6CommutingGramSOS (trace_fourth_word_gram_sos)
open AudenaertP6GramSOSZero (trace_fourth_word_gram_sos_eq_zero_iff)

variable {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The actual product Y²X has its two Gram products on the diagonal. -/
theorem offPart_sq_mul_diagPart
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    (offPart B)^2 * diagPart A D =
      Matrix.fromBlocks ((B * Bᴴ) * A) (0 : Matrix m n ℂ)
        (0 : Matrix n m ℂ) ((Bᴴ * B) * D) := by
  simp only [offPart, diagPart, pow_two, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

/-- For a Hermitian A, BBᴴA = 0 already forces AB = 0.
The actual Gram matrix of BᴴA vanishes, so no inverse or spectral theorem
is needed. -/
theorem mul_eq_zero_of_gram_mul_eq_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (hA : A.IsHermitian) (h : (B * Bᴴ) * A = 0) : A * B = 0 := by
  have hGram : (Bᴴ * A)ᴴ * (Bᴴ * A) = 0 := by
    calc
      _ = Aᴴ * ((B * Bᴴ) * A) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  have hBA : Bᴴ * A = 0 := by
    apply (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := Bᴴ * A)).mp
    rw [hGram, Matrix.trace_zero]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.conjTranspose_zero] using
    congrArg (fun M : Matrix n m ℂ => Mᴴ) hBA

/-- The requested one-sided zero implication Y²X = 0 ⇒ B = 0.
Extract the actual upper-left block and use the previously established PSD
support theorem for AB = 0. -/
theorem psd_block_offPart_sq_mul_diagPart_eq_zero_imp_B_eq_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (hzero : (offPart B)^2 * diagPart A D = 0) : B = 0 := by
  have hA : A.IsHermitian :=
    (Matrix.isHermitian_fromBlocks_iff.mp hH.isHermitian).1
  rw [offPart_sq_mul_diagPart A B D] at hzero
  have hBA : (B * Bᴴ) * A = 0 := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply] using
      congrArg (fun M : Matrix (m ⊕ n) (m ⊕ n) ℂ =>
        M (Sum.inl i) (Sum.inl j)) hzero
  exact psd_offDiagonal_eq_zero_of_AB_eq_zero A B D hH
    (mul_eq_zero_of_gram_mul_eq_zero A B hA hBA)

/-- The actual fourth-order trace-word contribution is strictly positive
whenever the whole block is PSD and its off-diagonal block is nonzero.
This is the fourth-word Gram term only, not a new expansion of E₆. -/
theorem psd_block_fourth_word_gram_pos
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) (hB : B ≠ 0) :
    let X := diagPart A D
    let Y := offPart B
    0 < ((3 : ℂ) * ∑ j ∈ Finset.range 5,
      Matrix.trace (X * Y^j * X * Y^(4-j))).re := by
  obtain ⟨hA, _hBC, _hCB, hD⟩ :=
    Matrix.isHermitian_fromBlocks_iff.mp hH.isHermitian
  let X := diagPart A D
  let Y := offPart B
  have hX : X.IsHermitian := by
    change (Matrix.fromBlocks A (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) D).IsHermitian
    exact Matrix.IsHermitian.fromBlocks hA (by simp) hD
  have hY : Y.IsHermitian := by
    change (Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ (0 : Matrix n n ℂ)).IsHermitian
    exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl Matrix.isHermitian_zero
  have hnonneg : 0 ≤ ((3 : ℂ) * ∑ j ∈ Finset.range 5,
      Matrix.trace (Xᴴ * Y^j * X * Y^(4-j))).re := by
    rw [trace_fourth_word_gram_sos X Y hY]
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (frobeniusSq_nonneg _))
        (mul_nonneg (by norm_num) (frobeniusSq_nonneg _)))
      (frobeniusSq_nonneg _))
  have hne : ((3 : ℂ) * ∑ j ∈ Finset.range 5,
      Matrix.trace (Xᴴ * Y^j * X * Y^(4-j))).re ≠ 0 := by
    intro hz
    have hzero : Y^2 * X = 0 :=
      ((trace_fourth_word_gram_sos_eq_zero_iff X Y hY).mp hz).1
    exact hB (psd_block_offPart_sq_mul_diagPart_eq_zero_imp_B_eq_zero A B D hH hzero)
  have hpos := lt_of_le_of_ne hnonneg (Ne.symm hne)
  change 0 < ((3 : ℂ) * ∑ j ∈ Finset.range 5,
    Matrix.trace (X * Y^j * X * Y^(4-j))).re
  simpa only [hX.eq] using hpos

end
end AudenaertP6PSDGramStrict

#print axioms Matrix.trace_conjTranspose_mul_self_eq_zero_iff
#print axioms AudenaertP4.psd_offDiagonal_eq_zero_of_AB_eq_zero
#print axioms AudenaertP6CommutingGramSOS.trace_fourth_word_gram_sos
#print axioms AudenaertP6GramSOSZero.trace_fourth_word_gram_sos_eq_zero_iff
#print axioms AudenaertP6PSDGramStrict.offPart_sq_mul_diagPart
#print axioms AudenaertP6PSDGramStrict.mul_eq_zero_of_gram_mul_eq_zero
#print axioms AudenaertP6PSDGramStrict.psd_block_offPart_sq_mul_diagPart_eq_zero_imp_B_eq_zero
#print axioms AudenaertP6PSDGramStrict.psd_block_fourth_word_gram_pos
