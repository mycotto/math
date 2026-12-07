import HertlingEndpointPathObservableStability

/-!
# Interval-local Lipschitz observable stability along endpoint paths

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

Use the existing actual movement witness and trace without changing their
meaning. Feasibility of the initial list propagates to every intermediate
list by the original one-step feasibility theorem. The observable is only
assumed Lipschitz on the closed interval; no global Lipschitz extension
is needed. The strong-convexity estimate uses the existing total-movement
cost. Empty paths are included. No spectral realization is asserted.
-/

namespace HertlingIntervalLocalObservableStability

open HertlingOptimalPairSpread
open HertlingEndpointPairTermination
open HertlingStrongConvexPathMovementCost
open HertlingStrongConvexPathTotalMovement
open HertlingEndpointPathObservableStability (occurrence_displacements_eq_slack)
open scoped NNReal

/-- The output of the particular recorded move is feasible, by forgetting
its annotation and applying the original step theorem. -/
theorem movement_witness_preserves_interval (a b : ℝ)
    {xs ys : List ℝ} {t : ℝ} (hw : EndpointMovementWitness a b xs ys t)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b) :
    ∀ z ∈ ys, a ≤ z ∧ z ≤ b := by
  have hs := movement_witness_is_step a b hw
  exact (endpoint_pair_step_properties a b xs ys hs hxs).2.2.1

/-- Feasibility propagates along the original trace. In the path induction
below this is used for the intermediate list before taking the tail. -/
theorem endpoint_movement_trace_preserves_interval (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b) :
    ∀ z ∈ ys, a ≤ z ∧ z ≤ b := by
  exact (endpoint_pair_steps_properties a b
    (endpoint_movement_trace_is_path a b htrace) hxs).2.2.1

/-- The common prefix, middle and suffix cancel. Both moved entries
and both original entries belong to the interval, so the two Lipschitz
estimates are purely interval-local. The witness and its slack are fixed. -/
theorem movement_witness_local_observable_sum_abs_le (a b : ℝ)
    {xs ys : List ℝ} {t : ℝ} (hw : EndpointMovementWitness a b xs ys t)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b)
    (g : ℝ → ℝ) (L : ℝ≥0) (hg : LipschitzOnWith L g (Set.Icc a b)) :
    |(ys.map g).sum - (xs.map g).sum| ≤ 2 * (L : ℝ) * t := by
  have hys := movement_witness_preserves_interval a b hw hxs
  obtain ⟨pre, mid, post, x, y, u, v, he_xs, he_ys, hx, hy, _, ht, hmoves⟩ := hw
  have hxI : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
  have hyI : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2.le⟩
  have huI : u ∈ Set.Icc a b := hys u (by rw [he_ys]; simp [twoOccurrences])
  have hvI : v ∈ Set.Icc a b := hys v (by rw [he_ys]; simp [twoOccurrences])
  obtain ⟨hu, hv⟩ := occurrence_displacements_eq_slack x y u v t ht hmoves
  have hgu : |g u - g x| ≤ (L : ℝ) * t := by
    simpa only [Real.dist_eq, hu] using
      (lipschitzOnWith_iff_dist_le_mul.mp hg) u huI x hxI
  have hgv : |g v - g y| ≤ (L : ℝ) * t := by
    simpa only [Real.dist_eq, hv] using
      (lipschitzOnWith_iff_dist_le_mul.mp hg) v hvI y hyI
  have hsum : (ys.map g).sum - (xs.map g).sum =
      (g u - g x) + (g v - g y) := by
    rw [he_xs, he_ys]
    simp only [twoOccurrences, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    ring
  rw [hsum]
  calc
    |(g u - g x) + (g v - g y)| ≤ |g u - g x| + |g v - g y| := abs_add_le _ _
    _ ≤ (L : ℝ) * t + (L : ℝ) * t := add_le_add hgu hgv
    _ = 2 * (L : ℝ) * t := by ring

/-- Telescope along the given trace, propagating interval membership at
each actual step. In particular there is no terminal-list assumption. -/
theorem endpoint_movement_trace_local_observable_sum_abs_le (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (g : ℝ → ℝ) (L : ℝ≥0) (hg : LipschitzOnWith L g (Set.Icc a b)) :
    (∀ z ∈ xs, a ≤ z ∧ z ≤ b) →
    |(ys.map g).sum - (xs.map g).sum| ≤ 2 * (L : ℝ) * ts.sum := by
  induction htrace with
  | done xs =>
    intro _
    simp
  | @more t ts xs ys zs hw ht ih =>
    intro hxs
    have hys := movement_witness_preserves_interval a b hw hxs
    have hstep := movement_witness_local_observable_sum_abs_le a b hw hxs g L hg
    have htail := ih hys
    have hsum : (zs.map g).sum - (xs.map g).sum =
        ((zs.map g).sum - (ys.map g).sum) +
          ((ys.map g).sum - (xs.map g).sum) := by ring
    rw [hsum, List.sum_cons]
    calc
      |((zs.map g).sum - (ys.map g).sum) +
          ((ys.map g).sum - (xs.map g).sum)| ≤
          |(zs.map g).sum - (ys.map g).sum| +
            |(ys.map g).sum - (xs.map g).sum| := abs_add_le _ _
      _ ≤ 2 * (L : ℝ) * ts.sum + 2 * (L : ℝ) * t := add_le_add htail hstep
      _ = 2 * (L : ℝ) * (t + ts.sum) := by ring

/-- The modulus-weighted squared observable change is controlled by the
existing strong-convexity total-movement bound. No division by the step
count, Lipschitz constant or modulus is needed. -/
theorem endpoint_movement_trace_strongConvex_local_observable_stability (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b)
    (g : ℝ → ℝ) (L : ℝ≥0) (hg : LipschitzOnWith L g (Set.Icc a b))
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2)) :
    m * ((ys.map g).sum - (xs.map g).sum)^2 ≤
      4 * (L : ℝ)^2 * (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum) := by
  have hobs := endpoint_movement_trace_local_observable_sum_abs_le a b htrace g L hg hxs
  have hsq : ((ys.map g).sum - (xs.map g).sum)^2 ≤
      (2 * (L : ℝ) * ts.sum)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg ((ys.map g).sum - (xs.map g).sum)) hobs 2
    simpa only [sq_abs] using h
  have hcost := endpoint_movement_trace_strongConvex_total_movement a b htrace f m hm hf
  have hcoef : 0 ≤ 4 * (L : ℝ)^2 := by positivity
  calc
    m * ((ys.map g).sum - (xs.map g).sum)^2 ≤
        m * (2 * (L : ℝ) * ts.sum)^2 := mul_le_mul_of_nonneg_left hsq hm
    _ = (4 * (L : ℝ)^2) * (m * ts.sum^2) := by ring
    _ ≤ (4 * (L : ℝ)^2) * ((ts.length : ℝ) *
          ((ys.map f).sum - (xs.map f).sum)) := mul_le_mul_of_nonneg_left hcost hcoef
    _ = _ := by ring

end HertlingIntervalLocalObservableStability

#print axioms HertlingIntervalLocalObservableStability.movement_witness_preserves_interval
#print axioms HertlingIntervalLocalObservableStability.endpoint_movement_trace_preserves_interval
#print axioms HertlingIntervalLocalObservableStability.movement_witness_local_observable_sum_abs_le
#print axioms HertlingIntervalLocalObservableStability.endpoint_movement_trace_local_observable_sum_abs_le
#print axioms HertlingIntervalLocalObservableStability.endpoint_movement_trace_strongConvex_local_observable_stability
