import Mathlib

/-!
# Goebel midpoint limit: continuous retraction

Target environment: Lean 4.33.1, mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

This is a downstream module: the already-established fixed-point property
and geometric error bound are explicit theorem inputs. Neither the earlier
iteration convergence theorem nor its squared-distance estimate is reproved.

The metric-space core also works for a convex subset with its subtype metric.
The final theorem constructs the actual midpoint map on such a subset.
Local compilation and kernel axiom audit have not been run.
-/

open Filter Function
open scoped NNReal Topology

set_option autoImplicit false

noncomputable section

namespace GoebelMidpointRetraction

section MetricCore

variable {X : Type*} [MetricSpace X]
variable {T M r : X → X} {K : ℝ≥0} {q : ℝ}

/-- Previously proved geometric error estimate (including the zeroth iterate). -/
def GeometricError (T M r : X → X) (q : ℝ) : Prop :=
  ∀ (n : ℕ) (x : X),
    dist ((M^[n]) x) (r x) ≤ q ^ n * dist (T x) x / (2 * (1 - q))

/-- Uniform control of the initial residual on an arbitrary bounded ball. -/
theorem residual_bound_on_ball (hT : LipschitzWith K T)
    (c x : X) (R : ℝ) (hx : dist x c ≤ R) :
    dist (T x) x ≤ ((K : ℝ) + 1) * R + dist (T c) c := by
  have h₁ : dist (T x) (T c) ≤ (K : ℝ) * R :=
    hT.dist_le_mul_of_le hx
  have h₂ := dist_triangle (T c) c x
  have h₃ : dist c x ≤ R := by
    rw [dist_comm c x]
    exact hx
  have h₄ := dist_triangle (T x) (T c) x
  linarith

/-- The supplied error bound, now with a constant independent of the point
in the ball. No compactness or finite-dimensionality is needed. -/
theorem error_bound_on_ball (hT : LipschitzWith K T)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (herr : GeometricError T M r q)
    (c x : X) (R : ℝ) (hx : dist x c ≤ R) (n : ℕ) :
    dist ((M^[n]) x) (r x) ≤
      q ^ n * (((K : ℝ) + 1) * R + dist (T c) c) / (2 * (1 - q)) := by
  have hD : 0 ≤ 2 * (1 - q) := by linarith
  exact (herr n x).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (residual_bound_on_ball hT c x R hx)
      (pow_nonneg hq₀ n)) hD)

/-- The original estimate gives uniform approximation on each bounded ball.
The quantifiers exhibit one common N for every point and every n ≥ N. -/
theorem uniform_error_on_ball (hT : LipschitzWith K T)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (herr : GeometricError T M r q)
    (c : X) (R ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : X, dist x c ≤ R →
      dist ((M^[n]) x) (r x) < ε := by
  let B : ℝ := ((K : ℝ) + 1) * R + dist (T c) c
  let D : ℝ := 2 * (1 - q)
  have hp : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hc : Tendsto (fun _ : ℕ => B / D) atTop (𝓝 (B / D)) :=
    tendsto_const_nhds
  have hb : Tendsto (fun n : ℕ => q ^ n * (B / D)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hp.mul hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb ε hε
  refine ⟨N, ?_⟩
  intro n hn x hx
  calc
    dist ((M^[n]) x) (r x) ≤ q ^ n * B / D :=
      error_bound_on_ball hT hq₀ hq₁ herr c x R hx n
    _ = q ^ n * (B / D) := mul_div_assoc _ _ _
    _ ≤ dist (q ^ n * (B / D)) 0 := by
      rw [Real.dist_eq, sub_zero]
      exact le_abs_self _
    _ < ε := hN n hn

/-- The limit is continuous by the common approximation on a radius-one
ball and continuity of a single finite iterate. -/
theorem continuous_of_geometric_error (hT : LipschitzWith K T)
    (hM : Continuous M) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (herr : GeometricError T M r q) : Continuous r := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  have hε₃ : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := uniform_error_on_ball hT hq₀ hq₁ herr x 1 (ε / 3) hε₃
  have hMN : Continuous (M^[N]) := hM.iterate N
  obtain ⟨δ, hδ, hδprop⟩ := Metric.continuous_iff.mp hMN x (ε / 3) hε₃
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro y hy
  have hyδ : dist y x < δ := lt_of_lt_of_le hy (min_le_left δ 1)
  have hy₁ : dist y x ≤ 1 := (lt_of_lt_of_le hy (min_le_right δ 1)).le
  have hx₁ : dist x x ≤ 1 := by simp
  have ha := hN N le_rfl y hy₁
  have hb := hδprop y hyδ
  have hc := hN N le_rfl x hx₁
  have ha' : dist (r y) ((M^[N]) y) < ε / 3 := by
    rw [dist_comm (r y) ((M^[N]) y)]
    exact ha
  calc
    dist (r y) (r x) ≤ dist (r y) ((M^[N]) y) + dist ((M^[N]) y) (r x) :=
      dist_triangle _ _ _
    _ ≤ dist (r y) ((M^[N]) y) +
          (dist ((M^[N]) y) ((M^[N]) x) + dist ((M^[N]) x) (r x)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by linarith

/-- The zeroth-iterate error bound already implies that every fixed point
of T is fixed by r. No uniqueness-of-limits argument is necessary. -/
theorem eq_self_of_fixed (herr : GeometricError T M r q)
    (x : X) (hx : T x = x) : r x = x := by
  have hz : dist x (r x) ≤ 0 := by
    simpa [hx] using herr 0 x
  exact (dist_eq_zero.mp (le_antisymm hz dist_nonneg)).symm

/-- The image of r is exactly the fixed-point set of T. -/
theorem range_eq_fixed (hfix : ∀ x : X, T (r x) = r x)
    (herr : GeometricError T M r q) : Set.range r = {x : X | T x = x} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact hfix y
  · intro hx
    exact ⟨x, eq_self_of_fixed herr x hx⟩

/-- Continuous retraction, written as a map into the actual fixed-point subtype. -/
theorem continuous_retraction_of_geometric_error (hT : LipschitzWith K T)
    (hM : Continuous M) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hfix : ∀ x : X, T (r x) = r x)
    (herr : GeometricError T M r q) :
    Continuous r ∧
    (∀ x : X, T x = x → r x = x) ∧
    Set.range r = {x : X | T x = x} ∧
    Continuous (fun x : X => (⟨r x, hfix x⟩ : {y : X // T y = y})) ∧
    (∀ z : {y : X // T y = y},
      (⟨r z.val, hfix z.val⟩ : {y : X // T y = y}) = z) := by
  have hr : Continuous r := continuous_of_geometric_error hT hM hq₀ hq₁ herr
  refine ⟨hr, eq_self_of_fixed herr, range_eq_fixed hfix herr,
    hr.subtype_mk hfix, ?_⟩
  intro z
  apply Subtype.ext
  exact eq_self_of_fixed herr z.val z.property

end MetricCore

section ConvexDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E}

/-- The actual midpoint self-map on a convex set, with the membership proof
provided by convexity rather than assumed separately. -/
def midpointMap (hC : Convex ℝ C) (T : C → C) : C → C :=
  fun x => ⟨(1 / 2 : ℝ) • ((x : E) + (T x : E)), by
    rw [smul_add]
    exact hC x.property (T x).property
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)⟩

/-- Continuity of the actual midpoint map follows from Lipschitz continuity
of T and the continuous vector-space operations. -/
theorem continuous_midpointMap (hC : Convex ℝ C) (T : C → C)
    {K : ℝ≥0} (hT : LipschitzWith K T) : Continuous (midpointMap hC T) := by
  have hv : Continuous (fun x : C => (x : E)) := continuous_subtype_val
  have hf : Continuous (fun x : C => (1 / 2 : ℝ) • ((x : E) + (T x : E))) :=
    continuous_const.smul (hv.add (hv.comp hT.continuous))
  exact hf.subtype_mk _

/-- Main Goebel midpoint-limit theorem, valid in particular for any closed
convex subset of a real Hilbert space. The two inputs `hfix` and `herr`
are exactly the already established results consumed in this round.
The pointwise limit assertion is redundant given the error bound. -/
theorem goebel_midpoint_continuous_retraction
    (hC : Convex ℝ C) (T r : C → C) {K : ℝ≥0} {q : ℝ}
    (hT : LipschitzWith K T) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hfix : ∀ x : C, T (r x) = r x)
    (herr : GeometricError T (midpointMap hC T) r q) :
    Continuous r ∧
    (∀ x : C, T x = x → r x = x) ∧
    Set.range r = {x : C | T x = x} ∧
    Continuous (fun x : C => (⟨r x, hfix x⟩ : {y : C // T y = y})) ∧
    (∀ z : {y : C // T y = y},
      (⟨r z.val, hfix z.val⟩ : {y : C // T y = y}) = z) :=
  continuous_retraction_of_geometric_error hT (continuous_midpointMap hC T hT)
    hq₀ hq₁ hfix herr

end ConvexDomain

end GoebelMidpointRetraction

#print axioms GoebelMidpointRetraction.GeometricError
#print axioms GoebelMidpointRetraction.residual_bound_on_ball
#print axioms GoebelMidpointRetraction.error_bound_on_ball
#print axioms GoebelMidpointRetraction.uniform_error_on_ball
#print axioms GoebelMidpointRetraction.continuous_of_geometric_error
#print axioms GoebelMidpointRetraction.eq_self_of_fixed
#print axioms GoebelMidpointRetraction.range_eq_fixed
#print axioms GoebelMidpointRetraction.continuous_retraction_of_geometric_error
#print axioms GoebelMidpointRetraction.midpointMap
#print axioms GoebelMidpointRetraction.continuous_midpointMap
#print axioms GoebelMidpointRetraction.goebel_midpoint_continuous_retraction
