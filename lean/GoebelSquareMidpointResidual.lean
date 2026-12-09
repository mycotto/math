import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Notation.Prod
import Mathlib.Tactic.NormNum

/-! Coordinate residual on the explicit square midpoint orbit.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace GoebelMidpointIteration

theorem square_midpoint_coordinate_residual (n : ℕ) (hn : 1 ≤ n) :
    let x : ℝ × ℝ := ((1 / 2 : ℝ), (1 / 2 : ℝ) ^ n)
    x - (max x.1 x.2, 0) = (0, (1 / 2 : ℝ) ^ n) := by
  have hpow : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        (1 / 2 : ℝ) ^ k * (1 / 2) ≤ 1 * (1 / 2) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ 1 := by norm_num
  have hle : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    cases n with
    | zero => simp at hn
    | succ k =>
      rw [pow_succ]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (hpow k) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  change ((1 / 2 : ℝ) - max (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ n),
      (1 / 2 : ℝ) ^ n - 0) = (0, (1 / 2 : ℝ) ^ n)
  rw [max_eq_left hle, sub_self, sub_zero]

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.square_midpoint_coordinate_residual
