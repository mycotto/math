import HertlingEndpointPathObservableStability

/-!
# Observable stability at an actual terminal endpoint path

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

Choose a terminal path by the existing termination theorem, then annotate
that very path with its actual movement witnesses. The terminal list,
step count and trace are chosen before any observable, Lipschitz constant,
objective or strong-convexity modulus. All estimates hold for those same
witnesses, including a zero-step path. No spectral realization is asserted.
-/

namespace HertlingTerminalObservableStability

open HertlingEndpointPairTermination
open HertlingTwoGroupExtremizerRigidity (interiorCount)
open HertlingStrongConvexPathMovementCost
open HertlingEndpointPathObservableStability
open scoped NNReal

/-- A single actual terminal path and its actual movement trace satisfy
all feasibility constraints and both observable bounds, simultaneously
for every admissible observable and strongly convex objective. -/
theorem terminal_observable_stability (a b : ℝ) (xs : List ℝ)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b) :
    ∃ (k : ℕ) (ys ts : List ℝ),
      EndpointPairSteps a b k xs ys ∧
      ts.length = k ∧
      EndpointMovementTrace a b ts xs ys ∧
      k ≤ interiorCount a b xs ∧
      interiorCount a b ys ≤ 1 ∧
      (¬ ∃ zs : List ℝ, EndpointPairStep a b ys zs) ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ z ∈ ys, a ≤ z ∧ z ≤ b) ∧
      (xs.map (fun z : ℝ => z^2)).sum ≤ (ys.map (fun z : ℝ => z^2)).sum ∧
      (∀ t ∈ ts, 0 ≤ t) ∧
      (∀ (g : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L g →
        |(ys.map g).sum - (xs.map g).sum| ≤ 2 * (L : ℝ) * ts.sum) ∧
      (∀ (g : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L g →
        ∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
          ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2) →
          m * ((ys.map g).sum - (xs.map g).sum)^2 ≤
            4 * (L : ℝ)^2 * (k : ℝ) * ((ys.map f).sum - (xs.map f).sum)) := by
  obtain ⟨k, ys, hp, hk, hc, hstop, hlen, hsum, hys, hsq⟩ :=
    endpoint_pair_termination a b xs hxs
  obtain ⟨ts, htlen, htrace⟩ := endpoint_pair_steps_has_movement_trace a b hp
  refine ⟨k, ys, ts, hp, htlen, htrace, hk, hc, hstop, hlen, hsum, hys, hsq,
    (endpoint_movement_trace_cost a b htrace).1, ?_, ?_⟩
  · intro g L hg
    exact endpoint_movement_trace_observable_sum_abs_le a b htrace g L hg
  · intro g L hg f m hm hf
    simpa only [htlen] using
      (endpoint_movement_trace_strongConvex_observable_stability
        a b htrace g L hg f m hm hf)

end HertlingTerminalObservableStability

#print axioms HertlingTerminalObservableStability.terminal_observable_stability
