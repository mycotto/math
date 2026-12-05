import AudenaertP4ZeroDiagonalGramEquality
import AudenaertP4QuantitativeGapEquality

/-!
# Equality in the smaller-dimension p = 4 bound for general diagonal blocks

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Reuse the exact zero-diagonal equality criterion and bound from
`AudenaertP4ZeroDiagonalGramEquality`, the original `diagonal_block_exact`,
and the existing equality criterion for the two-Gram bound from
`AudenaertP4QuantitativeGapEquality`. No proof of the zero-diagonal
criterion is repeated.

This source was not elaborated in the target environment; the audit
commands below must be run there. No publication is authorized.
-/

open scoped BigOperators Matrix

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Equality in the original smaller-dimension fourth-trace bound, for
arbitrary Hermitian diagonal blocks and positive row count no larger than
column count. The result includes B = 0. -/
theorem diagonal_block_min_card_eq_iff_gram_scalar_one_and_annihilation
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian)
    (hr : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n) :
    (2 * frobeniusSq B ^ 2 =
      (↑(min (Fintype.card m) (Fintype.card n)) : ℝ) *
        ((Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
          (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re)) ↔
      B * Bᴴ = ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
        (1 : Matrix m m ℂ) ∧ A * B = 0 ∧ B * D = 0 := by
  let r : ℝ := ↑(min (Fintype.card m) (Fintype.card n))
  let s : ℝ := frobeniusSq B
  let Δ : ℝ :=
    (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re -
      (Matrix.trace (A ^ 4)).re - (Matrix.trace (D ^ 4)).re
  let Δ₀ : ℝ :=
    (Matrix.trace ((Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ
      (0 : Matrix n n ℂ)) ^ 4)).re
  change (2 * s ^ 2 = r * Δ) ↔
    B * Bᴴ = ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
      (1 : Matrix m m ℂ) ∧ A * B = 0 ∧ B * D = 0

  have hrR : 0 < r := by
    dsimp only [r]
    rw [min_eq_left hmn]
    exact_mod_cast hr

  -- Directly reuse the zero-diagonal results, including their equality iff.
  have hzeroTrace : Δ₀ = 2 * frobeniusSq (B * Bᴴ) :=
    zero_diagonal_block_trace_four_eq_two_gram B
  have hzeroBound : 2 * s ^ 2 ≤ r * Δ₀ :=
    zero_diagonal_block_gap_ge_two_frobenius_min_card B
  have hzeroEq : (2 * s ^ 2 = r * Δ₀) ↔
      B * Bᴴ = ((frobeniusSq B / (Fintype.card m : ℝ) : ℝ) : ℂ) •
        (1 : Matrix m m ℂ) :=
    zero_diagonal_block_min_card_eq_iff_gram_scalar_one B hr hmn

  -- Exact general diagonal-block expansion: every mixed correction is
  -- nonnegative. No restriction on the signs of A or D is imposed.
  have hexpand : Δ = 2 * frobeniusSq (B * Bᴴ) +
      2 * frobeniusSq (A * B) + 2 * frobeniusSq (B * D) +
      2 * frobeniusSq (A * B + B * D) := by
    dsimp only [Δ]
    rw [diagonal_block_exact A B D hA hD, ← frobeniusSq_gram_eq B]
    ring
  have hle : Δ₀ ≤ Δ := by
    linarith only [hexpand, hzeroTrace, frobeniusSq_nonneg (A * B),
      frobeniusSq_nonneg (B * D), frobeniusSq_nonneg (A * B + B * D)]

  -- The existing two-Gram equality theorem detects both mixed blocks.
  have hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hA rfl hD
  have hmixEq : (Δ = Δ₀) ↔ A * B = 0 ∧ B * D = 0 := by
    rw [hzeroTrace]
    exact diagonal_block_gap_eq_two_gram_iff A B D hH

  constructor
  · intro heq
    -- Equality at the two ends of 2s² ≤ r Δ₀ ≤ r Δ forces both equalities.
    have hscaled : r * Δ₀ ≤ r * Δ :=
      mul_le_mul_of_nonneg_left hle hrR.le
    have hzeroEquality : 2 * s ^ 2 = r * Δ₀ := by
      apply le_antisymm hzeroBound
      calc
        r * Δ₀ ≤ r * Δ := hscaled
        _ = 2 * s ^ 2 := heq.symm
    have hscaledEq : r * Δ = r * Δ₀ :=
      heq.symm.trans hzeroEquality
    have hprod : r * (Δ - Δ₀) = 0 := by
      rw [mul_sub, hscaledEq, sub_self]
    have hgapEquality : Δ = Δ₀ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hrR))
    obtain ⟨hAB, hBD⟩ := hmixEq.mp hgapEquality
    exact ⟨hzeroEq.mp hzeroEquality, hAB, hBD⟩
  · rintro ⟨hG, hAB, hBD⟩
    have hgapEquality : Δ = Δ₀ := hmixEq.mpr ⟨hAB, hBD⟩
    calc
      2 * s ^ 2 = r * Δ₀ := hzeroEq.mpr hG
      _ = r * Δ := congrArg (fun x : ℝ => r * x) hgapEquality.symm

end
end AudenaertP4

-- Kernel audit commands: to be executed in the pinned Lake project.
#print axioms AudenaertP4.diagonal_block_exact
#print axioms AudenaertP4.frobeniusSq_gram_eq
#print axioms AudenaertP4.zero_diagonal_block_trace_four_eq_two_gram
#print axioms AudenaertP4.zero_diagonal_block_gap_ge_two_frobenius_min_card
#print axioms AudenaertP4.zero_diagonal_block_min_card_eq_iff_gram_scalar_one
#print axioms AudenaertP4.diagonal_block_gap_eq_two_gram_iff
#print axioms AudenaertP4.diagonal_block_min_card_eq_iff_gram_scalar_one_and_annihilation
