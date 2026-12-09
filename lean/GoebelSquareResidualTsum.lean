import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-! Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. -/

noncomputable section

namespace GoebelMidpointIteration

/-- The squared coordinate residual is a geometric series with ratio 1/4. -/
theorem square_midpoint_residual_hasSum :
    HasSum (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) ^ 2) (1 / 3 : ℝ) := by
  have hgeom := hasSum_geometric_of_lt_one
    (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  have hscale := hgeom.mul_left (1 / 4 : ℝ)
  have hvalue : (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 3 := by norm_num
  rw [hvalue] at hscale
  have hterm : (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) ^ 2) =
      (fun n : ℕ => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := by
    funext n
    have hp : ((1 / 2 : ℝ) ^ n) ^ 2 = ((1 / 2 : ℝ) ^ 2) ^ n := by
      calc
        ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ (n * 2) := (pow_mul _ _ _).symm
        _ = (1 / 2 : ℝ) ^ (2 * n) := by rw [Nat.mul_comm n 2]
        _ = ((1 / 2 : ℝ) ^ 2) ^ n := pow_mul _ _ _
    rw [pow_succ (1 / 2 : ℝ) n, mul_pow, hp]
    norm_num [mul_comm]
  rw [hterm]
  exact hscale

theorem square_midpoint_residual_summable :
    Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) ^ 2) :=
  square_midpoint_residual_hasSum.summable

theorem square_midpoint_residual_tsum :
    (∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) ^ 2) = 1 / 3 :=
  square_midpoint_residual_hasSum.tsum_eq

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.square_midpoint_residual_hasSum
#print axioms GoebelMidpointIteration.square_midpoint_residual_summable
#print axioms GoebelMidpointIteration.square_midpoint_residual_tsum
