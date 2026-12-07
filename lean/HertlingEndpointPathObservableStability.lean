import HertlingStrongConvexPathTotalMovement

/-!
# Lipschitz observable stability along actual endpoint movement paths

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

Use the original movement witness and trace. The Lipschitz constant is a
nonnegative real (`ℝ≥0`), as in Mathlib's `LipschitzWith`. Both selected
occurrences move by the recorded slack; no other entry changes. The
triangle inequality telescopes along that particular trace, and the
previous total-movement estimate supplies the strongly convex gain bound.
There is no nonempty-path or termination assumption and no spectral claim.
-/

namespace HertlingEndpointPathObservableStability

open HertlingOptimalPairSpread
open HertlingStrongConvexPathMovementCost
open HertlingStrongConvexPathTotalMovement
open scoped NNReal

/-- Each of the two actual selected occurrences moves by exactly `t`.
The two possible orders are included, and equality of `x` and `y` is allowed. -/
theorem occurrence_displacements_eq_slack (x y u v t : ℝ) (ht : 0 ≤ t)
    (hmoves :
      (x ≤ y ∧ u = x - t ∧ v = y + t) ∨
      (y ≤ x ∧ u = x + t ∧ v = y - t)) :
    |u - x| = t ∧ |v - y| = t := by
  rcases hmoves with ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩
  · constructor
    · rw [hu, show x - t - x = -t by ring, abs_neg, abs_of_nonneg ht]
    · rw [hv, show y + t - y = t by ring, abs_of_nonneg ht]
  · constructor
    · rw [hu, show x + t - x = t by ring, abs_of_nonneg ht]
    · rw [hv, show y - t - y = -t by ring, abs_neg, abs_of_nonneg ht]

/-- For one particular actual movement witness, the common prefix,
middle and suffix cancel from the observable sum. Only two occurrences
contribute, each with absolute change bounded by `L * t`. -/
theorem movement_witness_observable_sum_abs_le (a b : ℝ)
    {xs ys : List ℝ} {t : ℝ} (hw : EndpointMovementWitness a b xs ys t)
    (g : ℝ → ℝ) (L : ℝ≥0) (hg : LipschitzWith L g) :
    |(ys.map g).sum - (xs.map g).sum| ≤ 2 * (L : ℝ) * t := by
  obtain ⟨pre, mid, post, x, y, u, v, hxs, hys, _, _, _, ht, hmoves⟩ := hw
  obtain ⟨hu, hv⟩ := occurrence_displacements_eq_slack x y u v t ht hmoves
  have hgu : |g u - g x| ≤ (L : ℝ) * t := by
    simpa only [Real.dist_eq, hu] using
      (lipschitzWith_iff_dist_le_mul.mp hg) u x
  have hgv : |g v - g y| ≤ (L : ℝ) * t := by
    simpa only [Real.dist_eq, hv] using
      (lipschitzWith_iff_dist_le_mul.mp hg) v y
  have hsum : (ys.map g).sum - (xs.map g).sum =
      (g u - g x) + (g v - g y) := by
    rw [hxs, hys]
    simp only [twoOccurrences, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    ring
  rw [hsum]
  calc
    |(g u - g x) + (g v - g y)| ≤ |g u - g x| + |g v - g y| :=
      abs_add_le _ _
    _ ≤ (L : ℝ) * t + (L : ℝ) * t := add_le_add hgu hgv
    _ = 2 * (L : ℝ) * t := by ring

/-- The Lipschitz observable bound for the given trace itself, not a
newly chosen list of movement sizes. The empty trace is included. -/
theorem endpoint_movement_trace_observable_sum_abs_le (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (g : ℝ → ℝ) (L : ℝ≥0) (hg : LipschitzWith L g) :
    |(ys.map g).sum - (xs.map g).sum| ≤ 2 * (L : ℝ) * ts.sum := by
  induction htrace with
  | done xs => simp
  | @more t ts xs ys zs hw ht ih =>
    have hstep := movement_witness_observable_sum_abs_le a b hw g L hg
    have hsum : (zs.map g).sum - (xs.map g).sum =
        ((zs.map g).sum - (ys.map g).sum) +
          ((ys.map g).sum - (xs.map g).sum) := by ring
    rw [hsum, List.sum_cons]
    calc
      |((zs.map g).sum - (ys.map g).sum) +
          ((ys.map g).sum - (xs.map g).sum)| ≤
          |(zs.map g).sum - (ys.map g).sum| +
            |(ys.map g).sum - (xs.map g).sum| := abs_add_le _ _
      _ ≤ 2 * (L : ℝ) * ts.sum + 2 * (L : ℝ) * t :=
        add_le_add ih hstep
      _ = 2 * (L : ℝ) * (t + ts.sum) := by ring

/-- The square of the absolute change obeys the desired modulus-weighted
bound, by the previous total-movement inequality. No division by the
modulus, the Lipschitz constant, or the trace length occurs. -/
theorem endpoint_movement_trace_strongConvex_observable_stability (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (g : ℝ → ℝ) (L : ℝ≥0) (hg : LipschitzWith L g)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2)) :
    m * ((ys.map g).sum - (xs.map g).sum)^2 ≤
      4 * (L : ℝ)^2 * (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum) := by
  have hobs := endpoint_movement_trace_observable_sum_abs_le a b htrace g L hg
  have hsq : ((ys.map g).sum - (xs.map g).sum)^2 ≤
      (2 * (L : ℝ) * ts.sum)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg ((ys.map g).sum - (xs.map g).sum))
      hobs 2
    simpa only [sq_abs] using h
  have hcost := endpoint_movement_trace_strongConvex_total_movement
    a b htrace f m hm hf
  have hcoef : 0 ≤ 4 * (L : ℝ)^2 := by positivity
  calc
    m * ((ys.map g).sum - (xs.map g).sum)^2 ≤
        m * (2 * (L : ℝ) * ts.sum)^2 := mul_le_mul_of_nonneg_left hsq hm
    _ = (4 * (L : ℝ)^2) * (m * ts.sum^2) := by ring
    _ ≤ (4 * (L : ℝ)^2) * ((ts.length : ℝ) *
          ((ys.map f).sum - (xs.map f).sum)) :=
      mul_le_mul_of_nonneg_left hcost hcoef
    _ = _ := by ring

end HertlingEndpointPathObservableStability

#print axioms HertlingEndpointPathObservableStability.occurrence_displacements_eq_slack
#print axioms HertlingEndpointPathObservableStability.movement_witness_observable_sum_abs_le
#print axioms HertlingEndpointPathObservableStability.endpoint_movement_trace_observable_sum_abs_le
#print axioms HertlingEndpointPathObservableStability.endpoint_movement_trace_strongConvex_observable_stability
