import GoebelFejerProjectionCauchy

/-!
# Strong convergence of metric projections to the weak Fejer limit

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Reuse the actual convexMetricProjection, its minimizing specification, and
fejer_projection_cauchy from GoebelFejerProjectionCauchy. No midpoint-map
argument is repeated. The given weak convergence is expressed by all real
inner products of the difference with a fixed test vector.

Status: source-level review; no successful Lean compilation or kernel audit
in the delivery environment. Compile the upstream module first.
-/

open Filter
open scoped Topology InnerProductSpace

noncomputable section

namespace Goebel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fejer monotonicity gives a norm bound for the original orbit, not merely
for the projections. Only membership of the reference point is used. -/
theorem fejer_orbit_norm_bound (F : Set H) (u : ℕ → H) (q : H)
    (hq : q ∈ F)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖) :
    ∀ n : ℕ, ‖u n‖ ≤ ‖u 0 - q‖ + ‖q‖ := by
  have hanti : Antitone (fun n : ℕ => ‖u n - q‖) :=
    antitone_nat_of_succ_le (fun n => hfejer n q hq)
  intro n
  have hdist : ‖u n - q‖ ≤ ‖u 0 - q‖ := hanti (Nat.zero_le n)
  calc
    ‖u n‖ = ‖(u n - q) + q‖ := by rw [sub_add_cancel]
    _ ≤ ‖u n - q‖ + ‖q‖ := norm_add_le _ _
    _ ≤ ‖u 0 - q‖ + ‖q‖ := by linarith only [hdist]

/-- A uniformly norm-bounded vector sequence paired with a norm-null
sequence has inner products tending to zero. This handles the variable
test vector without assuming joint weak continuity of the inner product. -/
theorem inner_tendsto_zero_of_bounded_of_norm_tendsto_zero
    (v w : ℕ → H) (M : ℝ) (hM : ∀ n : ℕ, ‖v n‖ ≤ M)
    (hw : Tendsto (fun n : ℕ => ‖w n‖) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n : ℕ => ⟪v n, w n⟫_ℝ) atTop (𝓝 (0 : ℝ)) := by
  have hconst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ => M * ‖w n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hconst.mul hw
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, ?_⟩
  intro n hn
  rw [Real.dist_eq, sub_zero]
  calc
    |⟪v n, w n⟫_ℝ| ≤ ‖v n‖ * ‖w n‖ := abs_real_inner_le_norm _ _
    _ ≤ M * ‖w n‖ := mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)
    _ ≤ |M * ‖w n‖| := le_abs_self _
    _ < ε := by simpa only [Real.dist_eq, sub_zero] using hN n hn

variable [CompleteSpace H]

/-- If a Fejer-monotone sequence in a real Hilbert space converges weakly
 to a member q of a nonempty closed convex set, its actual metric
 projections converge in norm to q. The bound on the original orbit and
 all variable-inner-product estimates are proved, not assumed. -/
theorem fejer_projection_tendsto_of_weak_limit
    (F : Set H) (hclosed : IsClosed F) (hconv : Convex ℝ F)
    (hne : F.Nonempty) (u : ℕ → H) (q : H) (hq : q ∈ F)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖)
    (hweak : ∀ z : H, Tendsto (fun n : ℕ => ⟪u n - q, z⟫_ℝ)
      atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n : ℕ => convexMetricProjection F hclosed hconv hne (u n))
      atTop (𝓝 q) := by
  let p : ℕ → H := fun n => convexMetricProjection F hclosed hconv hne (u n)
  change Tendsto p atTop (𝓝 q)
  -- Completeness converts the previously proved projection Cauchy property
  -- into strong convergence to a point r of the ambient Hilbert space.
  have hc : CauchySeq p := fejer_projection_cauchy F hclosed hconv hne u hfejer
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hc

  -- Derive a uniform bound on the original orbit from Fejer monotonicity.
  have hu (n : ℕ) : ‖u n‖ ≤ ‖u 0 - q‖ + ‖q‖ :=
    fejer_orbit_norm_bound F u q hq hfejer n
  let M : ℝ := ‖u 0 - q‖ + ‖q‖ + ‖q‖
  have hM (n : ℕ) : ‖u n - q‖ ≤ M := by
    calc
      ‖u n - q‖ ≤ ‖u n‖ + ‖q‖ := norm_sub_le _ _
      _ ≤ M := by dsimp [M]; linarith only [hu n]

  -- Strong convergence of p implies norm convergence of r - p(n) to zero.
  have hconst_r : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) :=
    tendsto_const_nhds
  have hnull : Tendsto (fun n : ℕ => ‖r - p n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using (hconst_r.sub hr).norm
  have herr : Tendsto (fun n : ℕ => ⟪u n - q, r - p n⟫_ℝ)
      atTop (𝓝 (0 : ℝ)) :=
    inner_tendsto_zero_of_bounded_of_norm_tendsto_zero
      (fun n => u n - q) (fun n => r - p n) M hM hnull

  -- Split the moving test vector q - p(n) into the fixed test q - r
  -- and the norm-null error r - p(n). Only the fixed term uses hweak.
  have hsplit : (fun n : ℕ => ⟪u n - q, q - p n⟫_ℝ) =
      (fun n : ℕ => ⟪u n - q, q - r⟫_ℝ + ⟪u n - q, r - p n⟫_ℝ) := by
    funext n
    have heq : q - p n = (q - r) + (r - p n) := by abel
    rw [heq, inner_add_right]
  have hmove : Tendsto (fun n : ℕ => ⟪u n - q, q - p n⟫_ℝ)
      atTop (𝓝 (0 : ℝ)) := by
    rw [hsplit]
    simpa only [add_zero] using (hweak (q - r)).add herr

  -- The actual minimizing specification and convexity give the variational
  -- inequality, with q in F as competitor. No projection inequality is
  -- postulated as an extra assumption.
  have hgap (n : ℕ) :
      ⟪u n - q, q - p n⟫_ℝ + ‖q - p n‖ ^ 2 ≤ 0 := by
    have hp : p n ∈ F ∧ ‖u n - p n‖ = ⨅ w : F, ‖u n - (w : H)‖ :=
      convexMetricProjection_spec F hclosed hconv hne (u n)
    have hv : ⟪u n - p n, q - p n⟫_ℝ ≤ 0 :=
      ((norm_eq_iInf_iff_real_inner_le_zero hconv (u := u n)
        (v := p n) hp.1).mp hp.2) q hq
    have heq : u n - p n = (u n - q) + (q - p n) := by abel
    rw [heq, inner_add_left, real_inner_self_eq_norm_sq] at hv
    exact hv

  -- Pass to the limit: the mixed term tends to zero and the squared norm
  -- term tends to ||q - r||^2. Its nonpositivity forces q = r.
  have hconst_q : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) :=
    tendsto_const_nhds
  have hsq : Tendsto (fun n : ℕ => ‖q - p n‖ ^ 2)
      atTop (𝓝 (‖q - r‖ ^ 2)) := (hconst_q.sub hr).norm.pow 2
  have hsum : Tendsto (fun n : ℕ =>
      ⟪u n - q, q - p n⟫_ℝ + ‖q - p n‖ ^ 2)
      atTop (𝓝 (‖q - r‖ ^ 2)) := by
    simpa only [zero_add] using hmove.add hsq
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds
  have hle : ‖q - r‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' hsum hzero hgap
  have hz : ‖q - r‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  rw [pow_two] at hz
  have hn : ‖q - r‖ = 0 := by
    rcases mul_eq_zero.mp hz with h | h <;> exact h
  have hqr : q = r := sub_eq_zero.mp (norm_eq_zero.mp hn)
  rw [hqr]
  exact hr

end Goebel

-- Actual transitive axiom dependencies are reported only by Lean itself.
#print axioms Goebel.convexMetricProjection_spec
#print axioms Goebel.fejer_projection_cauchy
#print axioms Goebel.fejer_orbit_norm_bound
#print axioms Goebel.inner_tendsto_zero_of_bounded_of_norm_tendsto_zero
#print axioms Goebel.fejer_projection_tendsto_of_weak_limit
