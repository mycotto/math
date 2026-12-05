import GoebelMidpointIteration

/-!
# Goebel midpoint iteration: limit data on a closed convex set

Partial integration artifact, not the completed retraction module.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The actual source `GoebelMidpointIteration.lean` was retrieved from
mycotto/math, blob e2b197a76b27942ca385a1dbe40c8561ec081acd.
The existing `GoebelMidpointRetraction.lean` was not available for inspection.
Consequently the final invocation of its abstract continuity/retraction theorem
is not included. No continuity of the limit is asserted here.

We use the original ambient-space contraction hypothesis, not a contraction
restricted to C: the retrieved iteration theorem requires the former.
Closedness of C is used to keep the limit in C. Convexity and invariance give
invariance of the finite midpoint iterates. Neither limit data nor the error
estimate is assumed. This file has not been compiled.
-/

open Filter Function Set
open scoped Topology NNReal

noncomputable section

namespace GoebelMidpointLimitData

open GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limit data produced directly by the existing iteration theorem.
The last three fields adapt that theorem to the same closed convex set;
continuity of each finite iterate is also exposed for the next module. -/
theorem exists_midpoint_limit_data_on_closed_convex [CompleteSpace E]
    (T : E → E) (hT : Continuous T) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ x : E,
      dist (T (midpointMap T x)) (midpointMap T x) ≤ q * dist (T x) x)
    (C : Set E) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hTC : Set.MapsTo T C C) :
    ∃ R : E → E,
      (∀ x : E, Tendsto (fun n : ℕ => (midpointMap T)^[n] x)
        atTop (𝓝 (R x))) ∧
      (∀ x : E, T (R x) = R x) ∧
      (∀ (x : E) (n : ℕ),
        dist ((midpointMap T)^[n] x) (R x) ≤
          q ^ n * dist (T x) x / (2 * (1 - q))) ∧
      Set.MapsTo R C {x : E | x ∈ C ∧ T x = x} ∧
      (∀ x : E, T x = x → R x = x) ∧
      (∀ n : ℕ, Continuous ((midpointMap T)^[n])) := by
  classical
  have hdata (x : E) : ∃ p : E,
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 p) ∧
      T p = p ∧
      ∀ n : ℕ, dist ((midpointMap T)^[n] x) p ≤
        q ^ n * dist (T x) x / (2 * (1 - q)) :=
    (midpoint_iteration_converges T hT q hq0 hq1 hcontract x).2
  choose R hlim hfixed herr using hdata

  have hmC : Set.MapsTo (midpointMap T) C C := by
    intro x hx
    have hhalf : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • T x ∈ C :=
      hconv hx (hTC hx) (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [midpointMap, smul_add] using hhalf

  have hiterC (x : E) (hx : x ∈ C) (n : ℕ) :
      (midpointMap T)^[n] x ∈ C := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hmC ih

  have hRC : Set.MapsTo R C {x : E | x ∈ C ∧ T x = x} := by
    intro x hx
    have hmem : ∀ᶠ n : ℕ in atTop, (midpointMap T)^[n] x ∈ C :=
      Filter.Eventually.of_forall (hiterC x hx)
    exact ⟨hclosed.mem_of_tendsto (hlim x) hmem, hfixed x⟩

  -- At n = 0, the already proved error estimate vanishes at a fixed point.
  have hidentity (x : E) (hx : T x = x) : R x = x := by
    have h0 : dist x (R x) ≤ 0 := by
      simpa [hx] using herr x 0
    exact (dist_eq_zero.mp (le_antisymm h0 dist_nonneg)).symm

  have hmcont : Continuous (midpointMap T) := by
    unfold midpointMap
    exact continuous_const.smul (continuous_id.add hT)
  exact ⟨R, hlim, hfixed, herr, hRC, hidentity, fun n => hmcont.iterate n⟩

end GoebelMidpointLimitData

#print axioms GoebelMidpointIteration.midpoint_iteration_converges
#print axioms GoebelMidpointLimitData.exists_midpoint_limit_data_on_closed_convex
