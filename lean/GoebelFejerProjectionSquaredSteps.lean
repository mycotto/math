import GoebelFejerProjectionCauchy
import GoebelMidpointFixedPointProjectionLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Square-summable increments of actual metric projections of Fejer sequences

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Reuse `Goebel.fejer_projection_sq_le` for consecutive indices, then
sum the resulting energy decrements. The initial energy is the squared
actual distance to the set, by `Goebel.convexMetricProjection_spec`.
The final specialization uses the actual `Function.fixedPoints T` and
its previously constructed `fixedPointMetricProjection`.
No new Cauchy or weak convergence proof, and no strong convergence
assertion for the unprojected orbit, is needed.

Validation: independently compiled on the pinned toolchain.
The audits below report only standard Lean axioms.
-/

open Function
open scoped BigOperators

noncomputable section

namespace Goebel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- Finite sum of squared consecutive projection increments, retaining the
terminal squared distance to the set. This holds for every N, including 0. -/
theorem fejer_projection_sq_steps_sum_sub (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (u : ℕ → H)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖)
    (N : ℕ) :
    (Finset.range N).sum (fun n =>
      ‖convexMetricProjection F hclosed hconv hne (u (n + 1)) -
        convexMetricProjection F hclosed hconv hne (u n)‖ ^ 2) ≤
      ‖u 0 - convexMetricProjection F hclosed hconv hne (u 0)‖ ^ 2 -
        ‖u N - convexMetricProjection F hclosed hconv hne (u N)‖ ^ 2 := by
  let p : ℕ → H := fun n => convexMetricProjection F hclosed hconv hne (u n)
  let a : ℕ → ℝ := fun n => ‖u n - p n‖ ^ 2
  let d : ℕ → ℝ := fun n => ‖p (n + 1) - p n‖ ^ 2
  change (Finset.range N).sum d ≤ a 0 - a N
  have hstep (n : ℕ) : d n ≤ a n - a (n + 1) :=
    fejer_projection_sq_le F hclosed hconv hne u hfejer n (n + 1)
      (Nat.le_succ n)
  induction N with
  | zero => simp
  | succ n ih =>
    change (Finset.range (n + 1)).sum d ≤ a 0 - a (n + 1)
    rw [Finset.sum_range_succ]
    linarith only [ih, hstep n]

/-- The finite square sum is uniformly bounded by the initial squared
metric-projection residual (the squared distance to F). -/
theorem fejer_projection_sq_steps_sum_le (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (u : ℕ → H)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖)
    (N : ℕ) :
    (Finset.range N).sum (fun n =>
      ‖convexMetricProjection F hclosed hconv hne (u (n + 1)) -
        convexMetricProjection F hclosed hconv hne (u n)‖ ^ 2) ≤
      ‖u 0 - convexMetricProjection F hclosed hconv hne (u 0)‖ ^ 2 := by
  exact (fejer_projection_sq_steps_sum_sub F hclosed hconv hne u hfejer N).trans
    (sub_le_self _ (sq_nonneg _))

/-- The squared consecutive increments of the true projections are summable.
No weak convergence of the original sequence is required. -/
theorem fejer_projection_sq_steps_summable (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (u : ℕ → H)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖) :
    Summable (fun n : ℕ =>
      ‖convexMetricProjection F hclosed hconv hne (u (n + 1)) -
        convexMetricProjection F hclosed hconv hne (u n)‖ ^ 2) := by
  exact summable_of_sum_range_le (fun n => sq_nonneg _)
    (fejer_projection_sq_steps_sum_le F hclosed hconv hne u hfejer)

/-- The infinite sum obeys the same initial-distance bound. -/
theorem fejer_projection_sq_steps_tsum_le (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (u : ℕ → H)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖) :
    (∑' n : ℕ,
      ‖convexMetricProjection F hclosed hconv hne (u (n + 1)) -
        convexMetricProjection F hclosed hconv hne (u n)‖ ^ 2) ≤
      ‖u 0 - convexMetricProjection F hclosed hconv hne (u 0)‖ ^ 2 := by
  exact Real.tsum_le_of_sum_range_le (fun n => sq_nonneg _)
    (fejer_projection_sq_steps_sum_le F hclosed hconv hne u hfejer)

end Goebel

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Application to the midpoint orbit of a nonexpansive self-map having a
fixed point. The sequence p consists of the actual metric projections of
that orbit onto all of Fix(T), not a chosen subset. All three conclusions
refer solely to the squared increments of this projected sequence. -/
theorem midpoint_iteration_fixedPointProjection_sq_steps
    (T : E → E) (hT : LipschitzWith 1 T) (x : E)
    (hfixed : ∃ q : E, T q = q) :
    let p : ℕ → E := fun n =>
      fixedPointMetricProjection T hT hfixed ((midpointMap T)^[n] x)
    (∀ N : ℕ, (Finset.range N).sum (fun n => ‖p (n + 1) - p n‖ ^ 2) ≤
      ‖x - p 0‖ ^ 2) ∧
    Summable (fun n : ℕ => ‖p (n + 1) - p n‖ ^ 2) ∧
    (∑' n : ℕ, ‖p (n + 1) - p n‖ ^ 2) ≤ ‖x - p 0‖ ^ 2 := by
  let F : Set E := Function.fixedPoints T
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  let p : ℕ → E := fun n => fixedPointMetricProjection T hT hfixed (u n)
  change (∀ N : ℕ, (Finset.range N).sum (fun n => ‖p (n + 1) - p n‖ ^ 2) ≤
      ‖x - p 0‖ ^ 2) ∧
    Summable (fun n : ℕ => ‖p (n + 1) - p n‖ ^ 2) ∧
    (∑' n : ℕ, ‖p (n + 1) - p n‖ ^ 2) ≤ ‖x - p 0‖ ^ 2
  have hc : IsClosed F := nonexpansive_fixedPoints_isClosed T hT
  have hv : Convex ℝ F := nonexpansive_fixedPoints_convex T hT
  have hn : F.Nonempty := fixedPoints_nonempty_of_exists T hfixed
  have hu0 : u 0 = x := by simp [u]
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  -- The actual midpoint orbit is Fejer monotone by the imported one-step
  -- descent theorem; there is no additional Fejer hypothesis here.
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
  -- Definitional equality of the projection expressions uses the existing
  -- definition and proof irrelevance for the set-property witnesses.
  have hsum (N : ℕ) : (Finset.range N).sum (fun n => ‖p (n + 1) - p n‖ ^ 2) ≤
      ‖u 0 - p 0‖ ^ 2 :=
    Goebel.fejer_projection_sq_steps_sum_le F hc hv hn u hfejer N
  have hsummable : Summable (fun n : ℕ => ‖p (n + 1) - p n‖ ^ 2) :=
    Goebel.fejer_projection_sq_steps_summable F hc hv hn u hfejer
  have htsum : (∑' n : ℕ, ‖p (n + 1) - p n‖ ^ 2) ≤ ‖u 0 - p 0‖ ^ 2 :=
    Goebel.fejer_projection_sq_steps_tsum_le F hc hv hn u hfejer
  have henergy0 : ‖u 0 - p 0‖ ^ 2 = ‖x - p 0‖ ^ 2 :=
    congrArg (fun v : E => ‖v - p 0‖ ^ 2) hu0
  refine ⟨fun N => (hsum N).trans_eq henergy0, hsummable,
    htsum.trans_eq henergy0⟩

end GoebelMidpointIteration

#print axioms Goebel.fejer_projection_sq_le
#print axioms Goebel.fejer_projection_sq_steps_sum_sub
#print axioms Goebel.fejer_projection_sq_steps_sum_le
#print axioms Goebel.fejer_projection_sq_steps_summable
#print axioms Goebel.fejer_projection_sq_steps_tsum_le
#print axioms GoebelMidpointIteration.midpoint_iteration_fixedPointProjection_sq_steps
