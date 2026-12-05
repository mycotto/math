import GoebelMidpointIteration

/-!
# Goebel midpoint iteration: nonincreasing residuals

Target Lean: 4.33.1
Target mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

Local dependency: GoebelMidpointIteration.lean (repository lean/ directory,
blob e2b197a76b27942ca385a1dbe40c8561ec081acd).
Reuse its midpointMap and midpointMap_dist. No fixed point, completeness,
involution, or Fejer monotonicity is assumed.

Verification status: statically reviewed; not compiled in this environment.
The axiom commands below must be run in the pinned Lean environment.
-/

open Function
open scoped NNReal

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The other half-distance follows from the existing midpointMap_dist by
applying it at `T x` to the constant map with value `x`. -/
theorem midpointMap_dist_image (T : E → E) (x : E) :
    dist (T x) (midpointMap T x) = dist (T x) x / 2 := by
  have hmid : midpointMap (fun _ : E => x) (T x) = midpointMap T x := by
    simp only [midpointMap, add_comm (T x) x]
  calc
    dist (T x) (midpointMap T x) =
        dist (midpointMap (fun _ : E => x) (T x)) (T x) := by
          rw [hmid, dist_comm (T x) (midpointMap T x)]
    _ = dist x (T x) / 2 := midpointMap_dist (fun _ : E => x) (T x)
    _ = dist (T x) x / 2 := by rw [dist_comm x (T x)]

/-- A nonexpansive map has a nonincreasing residual under one midpoint step. -/
theorem midpoint_residual_step_le (T : E → E) (hT : LipschitzWith 1 T)
    (x : E) :
    dist (T (midpointMap T x)) (midpointMap T x) ≤ dist (T x) x := by
  have hLip : dist (T (midpointMap T x)) (T x) ≤
      dist (midpointMap T x) x := by
    simpa only [NNReal.coe_one, one_mul] using
      hT.dist_le_mul (midpointMap T x) x
  calc
    dist (T (midpointMap T x)) (midpointMap T x)
        ≤ dist (T (midpointMap T x)) (T x) +
            dist (T x) (midpointMap T x) := dist_triangle _ _ _
    _ ≤ dist (midpointMap T x) x + dist (T x) (midpointMap T x) :=
          add_le_add_left hLip _
    _ = dist (T x) x := by
          rw [midpointMap_dist, midpointMap_dist_image]
          ring

/-- The residual sequence of midpoint iterates is antitone on all naturals. -/
theorem midpoint_iteration_residual_antitone (T : E → E)
    (hT : LipschitzWith 1 T) (x₀ : E) :
    Antitone (fun n : ℕ =>
      dist (T ((midpointMap T)^[n] x₀)) ((midpointMap T)^[n] x₀)) := by
  apply antitone_nat_of_succ_le
  intro n
  change dist (T ((midpointMap T)^[n + 1] x₀)) ((midpointMap T)^[n + 1] x₀) ≤
    dist (T ((midpointMap T)^[n] x₀)) ((midpointMap T)^[n] x₀)
  rw [Function.iterate_succ_apply' (midpointMap T) n x₀]
  exact midpoint_residual_step_le T hT ((midpointMap T)^[n] x₀)

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.midpointMap_dist
#print axioms GoebelMidpointIteration.midpointMap_dist_image
#print axioms GoebelMidpointIteration.midpoint_residual_step_le
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_antitone
