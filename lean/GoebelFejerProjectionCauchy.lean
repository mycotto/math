import Mathlib

/-!
# Cauchy property of metric projections of a Fejer-monotone sequence

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This independent module constructs the actual nearest point of a nonempty
closed convex set, proves its uniqueness and the projection Pythagorean
inequality, and proves that the projections of a Fejer-monotone sequence
are Cauchy. No statement about the weak limit of the original sequence is
used or proved here.

The final commands audit the kernel dependencies.
-/

open Filter
open scoped Topology InnerProductSpace

noncomputable section

namespace Goebel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- The actual metric projection onto a nonempty closed convex set.
Existence follows from the Hilbert projection theorem and completeness of
closed subsets of the ambient Hilbert space. -/
def convexMetricProjection (F : Set H) (hclosed : IsClosed F)
    (hconv : Convex ℝ F) (hne : F.Nonempty) (x : H) : H :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex
    hne hclosed.isComplete hconv x)

/-- The chosen point belongs to the set and attains the infimum of distances. -/
theorem convexMetricProjection_spec (F : Set H) (hclosed : IsClosed F)
    (hconv : Convex ℝ F) (hne : F.Nonempty) (x : H) :
    convexMetricProjection F hclosed hconv hne x ∈ F ∧
      ‖x - convexMetricProjection F hclosed hconv hne x‖ =
        ⨅ y : F, ‖x - (y : H)‖ := by
  unfold convexMetricProjection
  exact Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv x)

/-- Projection Pythagorean inequality, proved from the variational
characterization of the actual minimizer. -/
theorem convexMetricProjection_pythagorean (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (x y : H) (hy : y ∈ F) :
    ‖x - convexMetricProjection F hclosed hconv hne x‖ ^ 2 +
      ‖y - convexMetricProjection F hclosed hconv hne x‖ ^ 2 ≤
        ‖x - y‖ ^ 2 := by
  let p : H := convexMetricProjection F hclosed hconv hne x
  change ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖x - y‖ ^ 2
  have hp : p ∈ F ∧ ‖x - p‖ = ⨅ w : F, ‖x - (w : H)‖ :=
    convexMetricProjection_spec F hclosed hconv hne x
  have hinner : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
    ((norm_eq_iInf_iff_real_inner_le_zero hconv (u := x)
      (v := p) hp.1).mp hp.2) y hy
  have hdecomp : x - y = (x - p) - (y - p) := by abel
  calc
    ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤
        ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
          linarith only [hinner]
    _ = ‖(x - p) - (y - p)‖ ^ 2 := (norm_sub_sq_real _ _).symm
    _ = ‖x - y‖ ^ 2 := by rw [hdecomp]

/-- The point really is a nearest point, in the usual norm-minimizing sense. -/
theorem convexMetricProjection_minimizes (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (x y : H) (hy : y ∈ F) :
    ‖x - convexMetricProjection F hclosed hconv hne x‖ ≤ ‖x - y‖ := by
  have h := convexMetricProjection_pythagorean F hclosed hconv hne x y hy
  have hs : ‖x - convexMetricProjection F hclosed hconv hne x‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
    linarith only [h, sq_nonneg ‖y - convexMetricProjection F hclosed hconv hne x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- Every nearest point is the chosen projection. In particular the
construction is independent of the choice of a minimizing witness. -/
theorem convexMetricProjection_unique (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (x y : H) (hy : y ∈ F)
    (hmin : ∀ w ∈ F, ‖x - y‖ ≤ ‖x - w‖) :
    y = convexMetricProjection F hclosed hconv hne x := by
  let p : H := convexMetricProjection F hclosed hconv hne x
  change y = p
  have hp : p ∈ F := (convexMetricProjection_spec F hclosed hconv hne x).1
  have hle : ‖x - y‖ ≤ ‖x - p‖ := hmin p hp
  have hs : ‖x - y‖ ^ 2 ≤ ‖x - p‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  have hpy : ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    convexMetricProjection_pythagorean F hclosed hconv hne x y hy
  have hzle : ‖y - p‖ ^ 2 ≤ 0 := by linarith only [hpy, hs]
  have hz : ‖y - p‖ ^ 2 = 0 := le_antisymm hzle (sq_nonneg _)
  rw [pow_two] at hz
  have hn : ‖y - p‖ = 0 := by
    rcases mul_eq_zero.mp hz with h | h <;> exact h
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The precise all-pairs projection estimate. Fejer monotonicity is stated
in its one-step form and propagated to every pair of ordered indices. -/
theorem fejer_projection_sq_le (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (u : ℕ → H)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖)
    (n m : ℕ) (hnm : n ≤ m) :
    ‖convexMetricProjection F hclosed hconv hne (u m) -
      convexMetricProjection F hclosed hconv hne (u n)‖ ^ 2 ≤
    ‖u n - convexMetricProjection F hclosed hconv hne (u n)‖ ^ 2 -
      ‖u m - convexMetricProjection F hclosed hconv hne (u m)‖ ^ 2 := by
  let p : ℕ → H := fun k => convexMetricProjection F hclosed hconv hne (u k)
  change ‖p m - p n‖ ^ 2 ≤ ‖u n - p n‖ ^ 2 - ‖u m - p m‖ ^ 2
  have hpn : p n ∈ F := (convexMetricProjection_spec F hclosed hconv hne (u n)).1
  have hanti : Antitone (fun k : ℕ => ‖u k - p n‖) :=
    antitone_nat_of_succ_le (fun k => hfejer k (p n) hpn)
  have hdist : ‖u m - p n‖ ≤ ‖u n - p n‖ := hanti hnm
  have hsq : ‖u m - p n‖ ^ 2 ≤ ‖u n - p n‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hdist
  have hpy : ‖u m - p m‖ ^ 2 + ‖p n - p m‖ ^ 2 ≤ ‖u m - p n‖ ^ 2 :=
    convexMetricProjection_pythagorean F hclosed hconv hne (u m) (p n) hpn
  have hrev : ‖p n - p m‖ = ‖p m - p n‖ := by
    simpa only [dist_eq_norm] using (dist_comm (p n) (p m))
  rw [hrev] at hpy
  linarith only [hpy, hsq]

/-- The actual metric projections of any Fejer-monotone sequence onto a
nonempty closed convex set in a real Hilbert space are Cauchy. No weak
convergence assumption on the original sequence is needed. -/
theorem fejer_projection_cauchy (F : Set H)
    (hclosed : IsClosed F) (hconv : Convex ℝ F) (hne : F.Nonempty)
    (u : ℕ → H)
    (hfejer : ∀ n : ℕ, ∀ y ∈ F, ‖u (n + 1) - y‖ ≤ ‖u n - y‖) :
    CauchySeq (fun n : ℕ => convexMetricProjection F hclosed hconv hne (u n)) := by
  let p : ℕ → H := fun k => convexMetricProjection F hclosed hconv hne (u k)
  let a : ℕ → ℝ := fun k => ‖u k - p k‖ ^ 2
  change CauchySeq p
  have hgap (n m : ℕ) (hnm : n ≤ m) :
      ‖p m - p n‖ ^ 2 ≤ a n - a m :=
    fejer_projection_sq_le F hclosed hconv hne u hfejer n m hnm
  -- The residual energy a(n) is nonnegative and antitone.
  have ha0 (n : ℕ) : 0 ≤ a n := sq_nonneg _
  have ha : Antitone a := by
    intro n m hnm
    have h := hgap n m hnm
    linarith only [h, sq_nonneg ‖p m - p n‖]
  have hbdd : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ha0 n
  let L : ℝ := ⨅ n, a n
  have hlim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha hbdd
  have hL (n : ℕ) : L ≤ a n := ciInf_le hbdd n
  -- Use the one-anchor Cauchy criterion. For m >= N, the projection
  -- gap is bounded by a(N) - a(m) <= a(N) - L, which tends to zero.
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (pow_pos hε 2)
  refine ⟨N, ?_⟩
  intro m hm
  have hsmall : a N - a m < ε ^ 2 := calc
    a N - a m ≤ a N - L := sub_le_sub_left (hL m) (a N)
    _ ≤ dist (a N) L := by
      rw [Real.dist_eq]
      exact le_abs_self _
    _ < ε ^ 2 := hN N le_rfl
  have hsq : ‖p m - p N‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt (hgap N m hm) hsmall
  rw [dist_eq_norm]
  by_contra! hbad
  have hbadSq : ε ^ 2 ≤ ‖p m - p N‖ ^ 2 :=
    (sq_le_sq₀ hε.le (norm_nonneg _)).mpr hbad
  exact (not_le_of_gt hsq) hbadSq

end Goebel

#print axioms Goebel.convexMetricProjection
#print axioms Goebel.convexMetricProjection_spec
#print axioms Goebel.convexMetricProjection_pythagorean
#print axioms Goebel.convexMetricProjection_minimizes
#print axioms Goebel.convexMetricProjection_unique
#print axioms Goebel.fejer_projection_sq_le
#print axioms Goebel.fejer_projection_cauchy
