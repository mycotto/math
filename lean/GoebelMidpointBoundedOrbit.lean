import GoebelMidpointCluster
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Bounded midpoint orbits in finite dimension

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: mycotto/math, GoebelMidpointCluster.lean
(blob aad434b6626d0e9b198c6f4ce9d93f430f5baec5).

The existing no-fixed-point-assumption strong-cluster theorem is reused.
Only the existence of a convergent subsequence is supplied here, by
finite-dimensional compactness. Boundedness concerns the single orbit
from x, not all orbits or the entire ambient space.

Validation: compiled on the pinned versions above; the audit at the end
reports only the standard Lean axioms. Build the upstream imports first.
-/

open Filter Function
open scoped Topology NNReal

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every bounded midpoint orbit of a nonexpansive self-map of a
finite-dimensional real inner-product space converges strongly to a
fixed point. No fixed point is supplied as a hypothesis. -/
theorem midpoint_iteration_converges_finiteDimensional_of_bounded
    (T : E → E) (hT : LipschitzWith 1 T) (x : E)
    (hbounded : Bornology.IsBounded
      (Set.range (fun n : ℕ => (midpointMap T)^[n] x))) :
    ∃ p : E, T p = p ∧
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 p) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  change Bornology.IsBounded (Set.range u) at hbounded
  -- The bounded orbit lies in a single compact closed ball.
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall x
  have hmem : ∀ n : ℕ, u n ∈ Metric.closedBall x R :=
    fun n => hR ⟨n, rfl⟩
  have hc : IsCompact (Metric.closedBall x R) := isCompact_closedBall x R
  obtain ⟨p, _hpball, φ, hφ, hsub⟩ := hc.tendsto_subseq hmem
  have hsub' : Tendsto (fun k : ℕ => (midpointMap T)^[φ k] x)
      atTop (𝓝 p) := hsub
  -- Properness also supplies completeness to the imported cluster theorem.
  exact ⟨p, midpoint_iteration_strong_cluster_converges T hT x p φ hφ hsub'⟩

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.midpoint_iteration_strong_cluster_converges
#print axioms Bornology.IsBounded.subset_closedBall
#print axioms FiniteDimensional.proper
#print axioms IsCompact.tendsto_subseq
#print axioms GoebelMidpointIteration.midpoint_iteration_converges_finiteDimensional_of_bounded
