import HertlingEndpointPairTermination
import Mathlib.Analysis.Convex.Function

/-!
# Convex monotonicity of an actual maximal endpoint-pair step

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

We use the existing `EndpointPairStep` and `twoOccurrences` without
changing either definition. Complementary strictly positive convex
weights express both old entries in terms of the new entries, even if
both old entries have the same value. The other occurrences are not
changed. Only one-step monotonicity is proved here, not a global extremum
or a spectral statement; no novelty claim is made.
-/

namespace HertlingEndpointPairConvexMonotonicity

open HertlingOptimalPairSpread
open HertlingEndpointPairTermination

noncomputable section

/-- For a strictly positive outward displacement of an ordered pair,
    the two original entries are complementary convex combinations of
    the moved entries. This includes `x = y`. -/
theorem ordered_outward_convex_weights (x y d : ℝ)
    (hxy : x ≤ y) (hd : 0 < d) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧
      s * (x - d) + t * (y + d) = x ∧
      t * (x - d) + s * (y + d) = y := by
  have hden : 0 < y - x + 2 * d := by
    linarith only [hxy, hd]
  let t : ℝ := d / (y - x + 2 * d)
  have ht : 0 < t := div_pos hd hden
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ hden).2
    linarith only [hxy, hd]
  have hmul : t * (y - x + 2 * d) = d := by
    dsimp [t]
    exact div_mul_cancel₀ _ hden.ne'
  refine ⟨1 - t, t, sub_pos.mpr ht1, ht, by ring, ?_, ?_⟩
  · calc
      (1 - t) * (x - d) + t * (y + d) =
          x - d + t * (y - x + 2 * d) := by ring
      _ = x := by rw [hmul]; ring
  · calc
      t * (x - d) + (1 - t) * (y + d) =
          y + d - t * (y - x + 2 * d) := by ring
      _ = y := by rw [hmul]; ring

/-- The actual maximal outward move, in either order of the list entries,
    gives distinct new points in the original closed interval and
    complementary positive convex weights. Feasibility and strict
    positivity of the maximal step are taken from the upstream proofs. -/
theorem endpoint_move_convex_weights (a b x y u v : ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (hm : (x ≤ y ∧ u = x - pairSlack a b x y ∧ v = y + pairSlack a b x y) ∨
          (y ≤ x ∧ u = x + pairSlack a b x y ∧ v = y - pairSlack a b x y)) :
    u ∈ Set.Icc a b ∧ v ∈ Set.Icc a b ∧ u ≠ v ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧
        s * u + t * v = x ∧ t * u + s * v = y := by
  have hd := pairSlack_pos_of_interior a b x y hx hy
  rcases hm with ⟨hxy, hu, hv⟩ | ⟨hyx, hu, hv⟩
  · have hf : outwardFeasible a b x y (pairSlack a b x y) := by
      simp only [pairSlack, min_eq_left hxy, max_eq_right hxy]
      exact (optimal_ordered_pair_spread a b x y hx.1.le hxy hy.2.le).1
    obtain ⟨_, hua, hub, hva, hvb⟩ := hf
    obtain ⟨s, t, hs, ht, hst, hxc, hyc⟩ :=
      ordered_outward_convex_weights x y (pairSlack a b x y) hxy hd
    rw [hu, hv]
    have hne : x - pairSlack a b x y ≠ y + pairSlack a b x y :=
      ne_of_lt (by linarith only [hxy, hd])
    exact ⟨⟨hua, hub⟩, ⟨hva, hvb⟩, hne, s, t, hs, ht, hst, hxc, hyc⟩
  · have hf : outwardFeasible a b y x (pairSlack a b x y) := by
      simp only [pairSlack, min_eq_right hyx, max_eq_left hyx]
      exact (optimal_ordered_pair_spread a b y x hy.1.le hyx hx.2.le).1
    obtain ⟨_, hva, hvb, hua, hub⟩ := hf
    obtain ⟨s, t, hs, ht, hst, hyc, hxc⟩ :=
      ordered_outward_convex_weights y x (pairSlack a b x y) hyx hd
    rw [hu, hv]
    have hne : x + pairSlack a b x y ≠ y - pairSlack a b x y :=
      ne_of_gt (by linarith only [hyx, hd])
    refine ⟨⟨hua, hub⟩, ⟨hva, hvb⟩, hne, s, t, hs, ht, hst, ?_, ?_⟩
    · simpa only [add_comm] using hxc
    · simpa only [add_comm] using hyc

/-- Complementary convex weights conserve the sum of the two Jensen
    bounds. Only membership of the two outer points is required. -/
theorem convex_complementary_pair_sum_le (a b : ℝ) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Icc a b) f)
    (u v x y s t : ℝ)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hx : s * u + t * v = x) (hy : t * u + s * v = y) :
    f x + f y ≤ f u + f v := by
  have hts : t + s = 1 := by simpa only [add_comm] using hst
  have h₁ : f x ≤ s * f u + t * f v := by
    simpa only [smul_eq_mul, hx] using (hf.2 hu hv hs ht hst)
  have h₂ : f y ≤ t * f u + s * f v := by
    simpa only [smul_eq_mul, hy] using (hf.2 hu hv ht hs hts)
  calc
    f x + f y ≤ (s * f u + t * f v) + (t * f u + s * f v) :=
      add_le_add h₁ h₂
    _ = (s + t) * (f u + f v) := by ring
    _ = f u + f v := by rw [hst, one_mul]

/-- Strict Jensen for both old points. We require distinct outer points,
    not distinct old points. -/
theorem strictConvex_complementary_pair_sum_lt (a b : ℝ) (f : ℝ → ℝ)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f)
    (u v x y s t : ℝ)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (hne : u ≠ v)
    (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hx : s * u + t * v = x) (hy : t * u + s * v = y) :
    f x + f y < f u + f v := by
  have hts : t + s = 1 := by simpa only [add_comm] using hst
  have h₁ : f x < s * f u + t * f v := by
    simpa only [smul_eq_mul, hx] using (hf.2 hu hv hne hs ht hst)
  have h₂ : f y < t * f u + s * f v := by
    simpa only [smul_eq_mul, hy] using (hf.2 hu hv hne ht hs hts)
  calc
    f x + f y < (s * f u + t * f v) + (t * f u + s * f v) :=
      add_lt_add h₁ h₂
    _ = (s + t) * (f u + f v) := by ring
    _ = f u + f v := by rw [hst, one_mul]

/-- Main weak one-step conclusion for the unchanged, actual list relation.
    The other entries need not even be tested for interval membership:
    their contributions cancel identically. -/
theorem endpoint_pair_step_convex_sum_le (a b : ℝ) (f : ℝ → ℝ)
    (xs ys : List ℝ) (hs : EndpointPairStep a b xs ys)
    (hf : ConvexOn ℝ (Set.Icc a b) f) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  unfold EndpointPairStep at hs
  obtain ⟨pre, mid, post, x, y, u, v, hex, hey, hx, hy, hm⟩ := hs
  obtain ⟨hu, hv, _, s, t, hsp, htp, hst, hxc, hyc⟩ :=
    endpoint_move_convex_weights a b x y u v hx hy hm
  have hp : f x + f y ≤ f u + f v :=
    convex_complementary_pair_sum_le a b f hf u v x y s t
      hu hv hsp.le htp.le hst hxc hyc
  rw [hex, hey]
  simp only [twoOccurrences, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons]
  linarith only [hp]

/-- Main strict one-step conclusion. Since both original occurrences are
    strict interior points, maximal slack is positive, including a tie. -/
theorem endpoint_pair_step_strictConvex_sum_lt (a b : ℝ) (f : ℝ → ℝ)
    (xs ys : List ℝ) (hs : EndpointPairStep a b xs ys)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) :
    (xs.map f).sum < (ys.map f).sum := by
  unfold EndpointPairStep at hs
  obtain ⟨pre, mid, post, x, y, u, v, hex, hey, hx, hy, hm⟩ := hs
  obtain ⟨hu, hv, hne, s, t, hsp, htp, hst, hxc, hyc⟩ :=
    endpoint_move_convex_weights a b x y u v hx hy hm
  have hp : f x + f y < f u + f v :=
    strictConvex_complementary_pair_sum_lt a b f hf u v x y s t
      hu hv hne hsp htp hst hxc hyc
  rw [hex, hey]
  simp only [twoOccurrences, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons]
  linarith only [hp]

end
end HertlingEndpointPairConvexMonotonicity

#print axioms HertlingEndpointPairConvexMonotonicity.ordered_outward_convex_weights
#print axioms HertlingEndpointPairConvexMonotonicity.endpoint_move_convex_weights
#print axioms HertlingEndpointPairConvexMonotonicity.convex_complementary_pair_sum_le
#print axioms HertlingEndpointPairConvexMonotonicity.strictConvex_complementary_pair_sum_lt
#print axioms HertlingEndpointPairConvexMonotonicity.endpoint_pair_step_convex_sum_le
#print axioms HertlingEndpointPairConvexMonotonicity.endpoint_pair_step_strictConvex_sum_lt
