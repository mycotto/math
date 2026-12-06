import GoebelFejerProjectionSquaredSteps
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tail energy of metric projections of Fejer-monotone sequences

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Reuse the actual metric projection, the all-pairs squared projection gap,
the finite squared-step sum and summability from the preceding modules.
The energy is explicitly the square of Mathlib's distance to the set
(`Metric.infDist`). Its limit is the infimum over the full sequence.
Apply the finite sum theorem to each shifted orbit, retaining the same
full-sequence energy limit for every starting index.

Validation: independently compiled on the pinned Lean and Mathlib toolchain.
The axiom checks below can be rerun.
No assertion of norm convergence of the original orbit is made.
-/

open Filter Function
open scoped Topology BigOperators

noncomputable section

namespace Goebel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- The residual of the previously constructed actual nearest point is
exactly the metric distance to the whole set. -/
theorem convexMetricProjection_norm_eq_infDist (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (x : H) :
    ‖x - convexMetricProjection F hclosed hconv hne x‖ = Metric.infDist x F := by
  rw [Metric.infDist_eq_iInf]
  simpa only [dist_eq_norm] using
    (convexMetricProjection_spec F hclosed hconv hne x).2

/-- Tail-energy inequality for the actual projections of a Fejer-monotone
sequence onto a nonempty closed convex set in an arbitrary real Hilbert space.
The residual energies decrease to their full-sequence infimum L; for every
starting index k the squared projection increments on that tail are summable
and their sum is at most a(k) - L. Neither weak nor strong convergence of
u is assumed. -/
theorem fejer_projection_tail_energy (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (u : ℕ → H)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖) :
    let p : ℕ → H := fun n => convexMetricProjection F hclosed hconv hne (u n)
    let a : ℕ → ℝ := fun n => (Metric.infDist (u n) F) ^ 2
    let L : ℝ := ⨅ n, a n
    Antitone a ∧ Tendsto a atTop (𝓝 L) ∧
      ∀ k : ℕ,
        Summable (fun n : ℕ => ‖p (k + n + 1) - p (k + n)‖ ^ 2) ∧
        (∑' n : ℕ, ‖p (k + n + 1) - p (k + n)‖ ^ 2) ≤ a k - L := by
  let p : ℕ → H := fun n => convexMetricProjection F hclosed hconv hne (u n)
  let a : ℕ → ℝ := fun n => (Metric.infDist (u n) F) ^ 2
  let L : ℝ := ⨅ n, a n
  change Antitone a ∧ Tendsto a atTop (𝓝 L) ∧
    ∀ k : ℕ,
      Summable (fun n : ℕ => ‖p (k + n + 1) - p (k + n)‖ ^ 2) ∧
      (∑' n : ℕ, ‖p (k + n + 1) - p (k + n)‖ ^ 2) ≤ a k - L
  have henergy (n : ℕ) : ‖u n - p n‖ ^ 2 = a n := by
    change ‖u n - convexMetricProjection F hclosed hconv hne (u n)‖ ^ 2 =
      (Metric.infDist (u n) F) ^ 2
    rw [convexMetricProjection_norm_eq_infDist F hclosed hconv hne (u n)]
  have hgap (n m : ℕ) (hnm : n ≤ m) : ‖p m - p n‖ ^ 2 ≤ a n - a m := by
    have h : ‖p m - p n‖ ^ 2 ≤ ‖u n - p n‖ ^ 2 - ‖u m - p m‖ ^ 2 :=
      fejer_projection_sq_le F hclosed hconv hne u hfejer n m hnm
    rw [henergy n, henergy m] at h
    exact h
  have ha : Antitone a := by
    intro n m hnm
    have h := hgap n m hnm
    linarith only [h, sq_nonneg ‖p m - p n‖]
  have hbdd : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sq_nonneg _
  have hlim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha hbdd
  have hL (n : ℕ) : L ≤ a n := ciInf_le hbdd n
  refine ⟨ha, hlim, ?_⟩
  intro k
  -- The shifted original orbit is Fejer monotone with the same set F.
  let v : ℕ → H := fun n => u (k + n)
  have hv : ∀ n : ℕ, ∀ y ∈ F, ‖v (n + 1) - y‖ ≤ ‖v n - y‖ := by
    intro n y hy
    simpa only [v, Nat.add_assoc] using hfejer (k + n) y hy
  -- Reuse the finite energy inequality, including its terminal energy.
  have hfinite (N : ℕ) :
      (Finset.range N).sum (fun n => ‖p (k + n + 1) - p (k + n)‖ ^ 2) ≤
        a k - a (k + N) := by
    have h := fejer_projection_sq_steps_sum_sub F hclosed hconv hne v hv N
    change (Finset.range N).sum (fun n => ‖p (k + (n + 1)) - p (k + n)‖ ^ 2) ≤
      ‖u (k + 0) - p (k + 0)‖ ^ 2 - ‖u (k + N) - p (k + N)‖ ^ 2 at h
    rw [Nat.add_zero, henergy k, henergy (k + N)] at h
    simpa only [Nat.add_assoc] using h
  have hbound (N : ℕ) :
      (Finset.range N).sum (fun n => ‖p (k + n + 1) - p (k + n)‖ ^ 2) ≤
        a k - L :=
    (hfinite N).trans (sub_le_sub_left (hL (k + N)) (a k))
  -- Reuse summability of squared increments for the shifted orbit.
  have hsummable : Summable (fun n : ℕ => ‖p (k + n + 1) - p (k + n)‖ ^ 2) := by
    have h := fejer_projection_sq_steps_summable F hclosed hconv hne v hv
    change Summable (fun n : ℕ => ‖p (k + (n + 1)) - p (k + n)‖ ^ 2) at h
    simpa only [Nat.add_assoc] using h
  -- Every finite partial sum satisfies the improved bound. The standard
  -- nonnegative-series theorem therefore gives the same infinite bound.
  exact ⟨hsummable, Real.tsum_le_of_sum_range_le (fun n => sq_nonneg _) hbound⟩

end Goebel

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Tail-energy inequality for the actual projections onto all of Fix(T).
The Fejer hypothesis of the general theorem is proved for the midpoint
orbit from its existing descent theorem; closedness, convexity and
nonemptiness of Fix(T) are supplied by the earlier module. -/
theorem midpoint_iteration_fixedPointProjection_tail_energy
    (T : E → E) (hT : LipschitzWith 1 T) (x : E)
    (hfixed : ∃ q : E, T q = q) :
    let u : ℕ → E := fun n => (midpointMap T)^[n] x
    let p : ℕ → E := fun n => fixedPointMetricProjection T hT hfixed (u n)
    let a : ℕ → ℝ := fun n => (Metric.infDist (u n) (Function.fixedPoints T)) ^ 2
    let L : ℝ := ⨅ n, a n
    Antitone a ∧ Tendsto a atTop (𝓝 L) ∧
      ∀ k : ℕ,
        Summable (fun n : ℕ => ‖p (k + n + 1) - p (k + n)‖ ^ 2) ∧
        (∑' n : ℕ, ‖p (k + n + 1) - p (k + n)‖ ^ 2) ≤ a k - L := by
  let F : Set E := Function.fixedPoints T
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  have hc : IsClosed F := nonexpansive_fixedPoints_isClosed T hT
  have hv : Convex ℝ F := nonexpansive_fixedPoints_convex T hT
  have hn : F.Nonempty := fixedPoints_nonempty_of_exists T hfixed
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  have hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖ := by
    intro n y hy
    have hy' : T y = y := Function.mem_fixedPoints_iff.mp hy
    have hs : u (n + 1) = midpointMap T (u n) :=
      Function.iterate_succ_apply' (midpointMap T) n x
    have hf := midpointMap_fejer T hdist y hy' (u n)
    rw [← hs] at hf
    have hr : 0 ≤ dist (T (u n)) (u n) ^ 2 / 4 := by positivity
    have hsq : dist (u (n + 1)) y ^ 2 ≤ dist (u n) y ^ 2 := by
      linarith only [hf, hr]
    have hle : dist (u (n + 1)) y ≤ dist (u n) y :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
    simpa only [dist_eq_norm] using hle
  -- The projection expressions are definitionally equal, including their
  -- proof arguments by proof irrelevance.
  exact Goebel.fejer_projection_tail_energy F hc hv hn u hfejer

end GoebelMidpointIteration

#print axioms Goebel.convexMetricProjection_spec
#print axioms Goebel.fejer_projection_sq_le
#print axioms Goebel.fejer_projection_sq_steps_sum_sub
#print axioms Goebel.fejer_projection_sq_steps_summable
#print axioms Goebel.convexMetricProjection_norm_eq_infDist
#print axioms Goebel.fejer_projection_tail_energy
#print axioms GoebelMidpointIteration.midpoint_iteration_fixedPointProjection_tail_energy
