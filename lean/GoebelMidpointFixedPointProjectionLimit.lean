import GoebelMidpointWeakConvergence
import GoebelFejerProjectionWeakLimit
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Strong limit of the projections of a midpoint orbit onto its fixed point set

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This module uses the actual `Function.fixedPoints T` and the actual nearest
point construction `Goebel.convexMetricProjection`. Closedness, convexity,
and nonemptiness of the fixed point set are derived, not postulated.
The already supplied midpoint weak convergence and Fejer projection limit
results are invoked directly. No strong convergence of the original orbit
is asserted.

Validation: independently compiled on the pinned toolchain. The audits
below report only the standard Lean axioms.
-/

open Filter Function
open scoped Topology InnerProductSpace

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual fixed point set of a nonexpansive map is closed. -/
theorem nonexpansive_fixedPoints_isClosed (T : E → E)
    (hT : LipschitzWith 1 T) : IsClosed (Function.fixedPoints T) :=
  isClosed_fixedPoints hT.continuous

/-- The actual fixed point set of a nonexpansive map of a real inner product
space is convex. The argument uses the weighted squared-distance identity
at an arbitrary convex combination, including both endpoints. -/
theorem nonexpansive_fixedPoints_convex (T : E → E)
    (hT : LipschitzWith 1 T) : Convex ℝ (Function.fixedPoints T) := by
  intro x hx y hy a b ha hb hab
  have hx' : T x = x := Function.mem_fixedPoints_iff.mp hx
  have hy' : T y = y := Function.mem_fixedPoints_iff.mp hy
  let z : E := a • x + b • y
  let w : E := T z
  change w = z
  -- Nonexpansiveness relative to each of the two fixed endpoints.
  have hxnorm : ‖w - x‖ ≤ ‖z - x‖ := by
    simpa [w, hx', dist_eq_norm] using hT.dist_le_mul z x
  have hynorm : ‖w - y‖ ≤ ‖z - y‖ := by
    simpa [w, hy', dist_eq_norm] using hT.dist_le_mul z y
  have hxSq : ‖w - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hxnorm
  have hySq : ‖w - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hynorm
  have hsum : a * ‖w - x‖ ^ 2 + b * ‖w - y‖ ^ 2 ≤
      a * ‖z - x‖ ^ 2 + b * ‖z - y‖ ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hxSq ha)
      (mul_le_mul_of_nonneg_left hySq hb)
  -- The cross term in the weighted energy expansion cancels exactly.
  have hcancel : a • (z - x) + b • (z - y) = (0 : E) := by
    calc
      a • (z - x) + b • (z - y) =
          (a + b) • z - (a • x + b • y) := by
        rw [smul_sub, smul_sub, add_smul]
        abel
      _ = z - z := by rw [hab, one_smul]
      _ = 0 := sub_self z
  have hcross : a * ⟪w - z, z - x⟫_ℝ + b * ⟪w - z, z - y⟫_ℝ = 0 := by
    calc
      a * ⟪w - z, z - x⟫_ℝ + b * ⟪w - z, z - y⟫_ℝ =
          ⟪w - z, a • (z - x) + b • (z - y)⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 0 := by rw [hcancel, inner_zero_right]
  have hxExp : ‖w - x‖ ^ 2 =
      ‖w - z‖ ^ 2 + 2 * ⟪w - z, z - x⟫_ℝ + ‖z - x‖ ^ 2 := by
    have heq : w - x = (w - z) + (z - x) := by abel
    calc
      ‖w - x‖ ^ 2 = ‖(w - z) + (z - x)‖ ^ 2 := by rw [heq]
      _ = _ := norm_add_sq_real _ _
  have hyExp : ‖w - y‖ ^ 2 =
      ‖w - z‖ ^ 2 + 2 * ⟪w - z, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
    have heq : w - y = (w - z) + (z - y) := by abel
    calc
      ‖w - y‖ ^ 2 = ‖(w - z) + (z - y)‖ ^ 2 := by rw [heq]
      _ = _ := norm_add_sq_real _ _
  have henergy : a * ‖w - x‖ ^ 2 + b * ‖w - y‖ ^ 2 =
      ‖w - z‖ ^ 2 + (a * ‖z - x‖ ^ 2 + b * ‖z - y‖ ^ 2) := by
    rw [hxExp, hyExp]
    calc
      _ = (a + b) * ‖w - z‖ ^ 2 +
          2 * (a * ⟪w - z, z - x⟫_ℝ + b * ⟪w - z, z - y⟫_ℝ) +
          (a * ‖z - x‖ ^ 2 + b * ‖z - y‖ ^ 2) := by ring
      _ = _ := by rw [hab, hcross]; ring
  rw [henergy] at hsum
  have hs : ‖w - z‖ ^ 2 = 0 := by
    linarith only [hsum, sq_nonneg ‖w - z‖]
  have hn : ‖w - z‖ = 0 := by
    rw [pow_two] at hs
    rcases mul_eq_zero.mp hs with h | h <;> exact h
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Nonemptiness is precisely the existence of a fixed point. -/
theorem fixedPoints_nonempty_of_exists (T : E → E)
    (hfixed : ∃ p : E, T p = p) : (Function.fixedPoints T).Nonempty := by
  obtain ⟨p, hp⟩ := hfixed
  exact ⟨p, Function.mem_fixedPoints_iff.mpr hp⟩

variable [CompleteSpace E]

/-- Actual metric projection onto Fix(T), obtained from the earlier unique
nearest point construction. There are no extra closedness/convexity inputs. -/
def fixedPointMetricProjection (T : E → E) (hT : LipschitzWith 1 T)
    (hfixed : ∃ p : E, T p = p) (v : E) : E :=
  Goebel.convexMetricProjection (Function.fixedPoints T)
    (nonexpansive_fixedPoints_isClosed T hT)
    (nonexpansive_fixedPoints_convex T hT)
    (fixedPoints_nonempty_of_exists T hfixed) v

/-- The projection is a genuine fixed point and minimizes distance over
all fixed points, not merely over a selected subset. -/
theorem fixedPointMetricProjection_spec (T : E → E) (hT : LipschitzWith 1 T)
    (hfixed : ∃ p : E, T p = p) (v : E) :
    T (fixedPointMetricProjection T hT hfixed v) =
        fixedPointMetricProjection T hT hfixed v ∧
      ∀ y : E, T y = y →
        ‖v - fixedPointMetricProjection T hT hfixed v‖ ≤ ‖v - y‖ := by
  let F : Set E := Function.fixedPoints T
  have hc : IsClosed F := nonexpansive_fixedPoints_isClosed T hT
  have hv : Convex ℝ F := nonexpansive_fixedPoints_convex T hT
  have hn : F.Nonempty := fixedPoints_nonempty_of_exists T hfixed
  constructor
  · exact Function.mem_fixedPoints_iff.mp
      (Goebel.convexMetricProjection_spec F hc hv hn v).1
  · intro y hy
    exact Goebel.convexMetricProjection_minimizes F hc hv hn v y
      (Function.mem_fixedPoints_iff.mpr hy)

/-- For the midpoint iteration from an arbitrary initial vector, the entire
orbit converges weakly to some fixed point q, and its actual metric projections
onto Fix(T) converge strongly to that same q. No norm convergence of the
unprojected orbit is claimed. -/
theorem midpoint_iteration_fixedPointProjection_tendsto
    (T : E → E) (hT : LipschitzWith 1 T) (x : E)
    (hfixed : ∃ p : E, T p = p) :
    ∃ q : E, T q = q ∧
      (∀ z : E, Tendsto
        (fun n : ℕ => ⟪(midpointMap T)^[n] x - q, z⟫_ℝ)
        atTop (𝓝 (0 : ℝ))) ∧
      Tendsto (fun n : ℕ =>
        fixedPointMetricProjection T hT hfixed ((midpointMap T)^[n] x))
        atTop (𝓝 q) := by
  let F : Set E := Function.fixedPoints T
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  have hc : IsClosed F := nonexpansive_fixedPoints_isClosed T hT
  have hv : Convex ℝ F := nonexpansive_fixedPoints_convex T hT
  have hn : F.Nonempty := fixedPoints_nonempty_of_exists T hfixed
  -- Reuse the weak convergence theorem rather than extracting new clusters.
  obtain ⟨q, hq, hweak⟩ := midpoint_iteration_weak_converges T hT x hfixed
  have hqF : q ∈ F := Function.mem_fixedPoints_iff.mpr hq
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  -- Derive exactly the one-step norm Fejer inequality required by the
  -- projection-limit theorem, from the existing squared Fejer estimate.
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
  have hw : ∀ z : E, Tendsto (fun n : ℕ => ⟪u n - q, z⟫_ℝ)
      atTop (𝓝 (0 : ℝ)) := hweak
  have hp : Tendsto (fun n : ℕ => Goebel.convexMetricProjection F hc hv hn (u n))
      atTop (𝓝 q) :=
    Goebel.fejer_projection_tendsto_of_weak_limit F hc hv hn u q hqF hfejer hw
  refine ⟨q, hq, hweak, ?_⟩
  -- The two expressions are definitionally equal, using proof irrelevance
  -- for the closedness, convexity, and nonemptiness witnesses.
  exact hp

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.nonexpansive_fixedPoints_isClosed
#print axioms GoebelMidpointIteration.nonexpansive_fixedPoints_convex
#print axioms GoebelMidpointIteration.fixedPoints_nonempty_of_exists
#print axioms GoebelMidpointIteration.fixedPointMetricProjection
#print axioms GoebelMidpointIteration.fixedPointMetricProjection_spec
#print axioms GoebelMidpointIteration.midpointMap_fejer
#print axioms GoebelMidpointIteration.midpoint_iteration_weak_converges
#print axioms Goebel.fejer_projection_tendsto_of_weak_limit
#print axioms GoebelMidpointIteration.midpoint_iteration_fixedPointProjection_tendsto
