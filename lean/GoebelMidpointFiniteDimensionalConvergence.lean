import GoebelMidpointCluster
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-!
# Strong convergence of midpoint iteration in finite dimension

Base repository: mycotto/math @ 9c8692897b869f9dafa267f1ce46f8e535075a6f.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the original imports first. Reuses their Fejer and strong-cluster
convergence theorems. Finite-dimensional compactness supplies a genuine
convergent subsequence, rather than assuming one. No residual contraction
hypothesis is needed beyond nonexpansiveness and existence of a fixed point.
Validation: source review only; no local Lean executable. The audit commands
below have not been executed on this new module.
-/

open Filter Function
open scoped Topology NNReal

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- For a nonexpansive map of a finite-dimensional real inner-product space
with a fixed point, the entire midpoint orbit converges strongly to a fixed
point, for every starting point. -/
theorem midpoint_iteration_converges_finiteDimensional_of_fixed
    (T : E → E) (hT : LipschitzWith 1 T) (x q : E) (hq : T q = q) :
    ∃ p : E, T p = p ∧
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 p) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  have hu (n : ℕ) : u (n + 1) = midpointMap T (u n) :=
    Function.iterate_succ_apply' (midpointMap T) n x
  -- Fejer gives a single closed ball containing the complete orbit.
  have hbounded (n : ℕ) : dist (u n) q ≤ dist x q := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hf := midpointMap_fejer T hdist q hq (u n)
      have hs : dist (midpointMap T (u n)) q ^ 2 ≤ dist (u n) q ^ 2 := by
        linarith only [hf, sq_nonneg (dist (T (u n)) (u n))]
      have hd : dist (midpointMap T (u n)) q ≤ dist (u n) q :=
        (sq_le_sq₀ dist_nonneg dist_nonneg).mp hs
      rw [hu n]
      exact hd.trans ih
  have hmem : ∀ n, u n ∈ Metric.closedBall q (dist x q) :=
    fun n => Metric.mem_closedBall.mpr (hbounded n)
  have hc : IsCompact (Metric.closedBall q (dist x q)) :=
    isCompact_closedBall q (dist x q)
  -- Bolzano-Weierstrass, with a strictly increasing natural index map.
  obtain ⟨p, _hpball, φ, hφ, hsub⟩ := hc.tendsto_subseq hmem
  have hsub' : Tendsto (fun k : ℕ => (midpointMap T)^[φ k] x)
      atTop (𝓝 p) := by
    exact hsub
  -- Completeness follows from properness. Invoke the actual full-orbit result.
  exact ⟨p, midpoint_iteration_strong_cluster_converges_of_fixed
    T hT x p q hq φ hφ hsub'⟩

end GoebelMidpointIteration
end

#print axioms FiniteDimensional.proper
#print axioms IsCompact.tendsto_subseq
#print axioms GoebelMidpointIteration.midpointMap_fejer
#print axioms GoebelMidpointIteration.midpoint_iteration_strong_cluster_converges_of_fixed
#print axioms GoebelMidpointIteration.midpoint_iteration_converges_finiteDimensional_of_fixed
