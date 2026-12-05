import Mathlib
import GoebelMidpointResidualLittleO

/-!
# Consecutive-iterate displacement is o(n^(-1/2))

Target Lean: 4.33.1
Target Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

Integration draft. The imported module and its exact declaration are not
available in the delivery environment. No local Lean build was possible.
The source below calls the upstream square-residual theorem directly.
-/

open Function Filter
open scoped Topology

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The actual midpoint displacement is one half of the residual. -/
private theorem step_dist_eq_half_residual (T : E → E) (y : E) :
    dist (midpointMap T y) y = (1 / 2 : ℝ) * dist (T y) y := by
  have hsub : midpointMap T y - y = (1 / 2 : ℝ) • (T y - y) := by
    unfold midpointMap
    first
    | module
    | simp only [midpoint_eq_smul_add, invOf_eq_inv, one_div] <;> module
  calc
    dist (midpointMap T y) y = ‖midpointMap T y - y‖ := dist_eq_norm _ _
    _ = ‖(1 / 2 : ℝ) • (T y - y)‖ := by rw [hsub]
    _ = (1 / 2 : ℝ) * dist (T y) y := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), dist_eq_norm]

/-- For every initial point `x` and every fixed point `p` of a nonexpansive
map, the distance between consecutive midpoint iterates is o(n^(-1/2)).
This is a corollary of `midpoint_iteration_residual_sq_little_o`. -/
theorem midpoint_iteration_step_sqrt_little_o
    (T : E → E) (hT : LipschitzWith 1 T)
    (x p : E) (hp : T p = p) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) *
      dist ((midpointMap T)^[n + 1] x) ((midpointMap T)^[n] x))
      atTop (𝓝 (0 : ℝ)) := by
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  let r : ℕ → ℝ := fun n =>
    dist (T ((midpointMap T)^[n] x)) ((midpointMap T)^[n] x)
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) * r n ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun n : ℕ => (n : ℝ) *
      dist (T ((midpointMap T)^[n] x)) ((midpointMap T)^[n] x) ^ 2)
      atTop (𝓝 (0 : ℝ))
    first
    | exact midpoint_iteration_residual_sq_little_o T hT x p hp
    | exact midpoint_iteration_residual_sq_little_o T hdist x p hp
    | apply midpoint_iteration_residual_sq_little_o <;> assumption
  have hsqrt : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt
  have hroot : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * r n ^ 2))
      atTop (𝓝 (0 : ℝ)) := by
    have hh := hsqrt.comp hsq
    rw [Real.sqrt_zero] at hh
    exact hh
  have hc : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) *
      Real.sqrt ((n : ℝ) * r n ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hc.mul hroot
  have heq : (fun n : ℕ => Real.sqrt (n : ℝ) *
      dist ((midpointMap T)^[n + 1] x) ((midpointMap T)^[n] x)) =
      (fun n : ℕ => (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * r n ^ 2)) := by
    funext n
    have hr : 0 ≤ r n := dist_nonneg
    have hstep : dist ((midpointMap T)^[n + 1] x) ((midpointMap T)^[n] x) =
        (1 / 2 : ℝ) * r n := by
      rw [Function.iterate_succ_apply', step_dist_eq_half_residual] <;> rfl
    rw [hstep, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr]
    ring
  rw [heq]
  exact hhalf

end GoebelMidpointIteration

-- These commands are intended to be executed in the pinned project.
-- Their kernel output is not available from this delivery environment.
#check GoebelMidpointIteration.midpoint_iteration_residual_sq_little_o
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_sq_little_o
#print axioms GoebelMidpointIteration.midpoint_iteration_step_sqrt_little_o
