import GoebelMidpointFejer
import GoebelMidpointResidualAntitone

/-!
# Last-iterate residual rate for Goebel midpoint iteration

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This module uses the two upstream theorems directly; neither is reproved.
The current delivery environment lacks Lean and the two imported sources,
so this file is a statically reviewed, not kernel-checked, integration draft.
-/

open Function

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- For a nonexpansive map with a fixed point, the squared residual at
iterate `n` is bounded by the Fejer budget divided by `n + 1`.
No asymptotic limit or additional hypothesis is required. -/
theorem midpoint_iteration_residual_sq_rate
    (T : E → E) (hT : LipschitzWith 1 T)
    (x p : E) (hp : T p = p) (n : ℕ) :
    ((n : ℝ) + 1) *
      dist (T ((midpointMap T)^[n] x)) ((midpointMap T)^[n] x) ^ 2
      ≤ 4 * dist x p ^ 2 := by
  let r : ℕ → ℝ := fun i =>
    dist (T ((midpointMap T)^[i] x)) ((midpointMap T)^[i] x)
  change ((n : ℝ) + 1) * r n ^ 2 ≤ 4 * dist x p ^ 2
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  have hanti : Antitone r := by
    change Antitone (fun i : ℕ =>
      dist (T ((midpointMap T)^[i] x)) ((midpointMap T)^[i] x))
    apply midpoint_iteration_residual_antitone <;> assumption
  have hsum : (Finset.range (n + 1)).sum (fun i => r i ^ 2)
      ≤ 4 * dist x p ^ 2 := by
    change (Finset.range (n + 1)).sum (fun i =>
      dist (T ((midpointMap T)^[i] x)) ((midpointMap T)^[i] x) ^ 2)
      ≤ 4 * dist x p ^ 2
    apply midpoint_residual_sq_sum <;> assumption
  have hr0 (i : ℕ) : 0 ≤ r i := dist_nonneg
  calc
    ((n : ℝ) + 1) * r n ^ 2 =
        (Finset.range (n + 1)).sum (fun _ => r n ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Finset.range (n + 1)).sum (fun i => r i ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hni : r n ≤ r i := hanti hin
      simpa only [pow_two] using
        (mul_le_mul hni hni (hr0 n) (hr0 i))
    _ ≤ 4 * dist x p ^ 2 := hsum

end GoebelMidpointIteration

-- Print the actual imported signatures and the transitive kernel axiom sets.
#check GoebelMidpointIteration.midpoint_residual_sq_sum
#check GoebelMidpointIteration.midpoint_iteration_residual_antitone
#print axioms GoebelMidpointIteration.midpoint_residual_sq_sum
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_antitone
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_sq_rate
