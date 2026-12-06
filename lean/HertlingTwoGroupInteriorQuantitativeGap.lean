import HertlingTwoGroupExtremizerRigidity

/-!
# Quantitative variance deficit from two interior occurrences

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Reference for the finite-sample extremal variance context:
J. L. Ellis, *The Maximum Variance of a Finite Sequence, Given Its Mean,
Minimum, and Maximum*, American Mathematical Monthly (2026),
DOI: 10.1080/00029890.2026.2708352.

Quantitative version of the preceding outward-pair perturbation. The
original `gapSum`, population variance and exact two-group maximum are
imported, not redefined. Counts use list occurrences, not distinct values.
No spectral or novelty claim is made.
-/

namespace HertlingTwoGroupInteriorQuantitativeGap

open HertlingUnequalSplitVariance
open HertlingTwoGroupFractionalGap
open HertlingTwoGroupSharpVariance

noncomputable section

/-- Count actual entries at distance at least `δ` from BOTH endpoints.
The inequality is non-strict and repeated values count with multiplicity. -/
def deepInteriorCount (a b δ : ℝ) (xs : List ℝ) : ℕ :=
  (xs.filter (fun x => decide (δ ≤ min (dist x a) (dist x b)))).length

/-- On the enclosing interval, the two distances are the signed margins. -/
private theorem endpoint_margins (a b δ x : ℝ)
    (hx : a ≤ x ∧ x ≤ b)
    (hd : δ ≤ min (dist x a) (dist x b)) :
    δ ≤ x - a ∧ δ ≤ b - x := by
  have hda : dist x a = x - a := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hdb : dist x b = b - x := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  rw [hda, hdb] at hd
  exact ⟨hd.trans (min_le_left _ _), hd.trans (min_le_right _ _)⟩

/-- Move the smaller coordinate down by `δ` and the larger up by `δ`.
Their sum is unchanged; their sum of squares gains exactly
`2 * δ^2 + 2 * δ * (y - x)` when `x ≤ y`. -/
theorem ordered_pair_outward_gain (a b δ x y : ℝ)
    (hδ : 0 < δ) (hxy : x ≤ y)
    (hx : δ ≤ x - a ∧ δ ≤ b - x)
    (hy : δ ≤ y - a ∧ δ ≤ b - y) :
    (a ≤ x - δ ∧ x - δ ≤ b) ∧
    (a ≤ y + δ ∧ y + δ ≤ b) ∧
    (x - δ) + (y + δ) = x + y ∧
    x ^ 2 + y ^ 2 + 2 * δ ^ 2 ≤ (x - δ) ^ 2 + (y + δ) ^ 2 := by
  have hprod : 0 ≤ δ * (y - x) :=
    mul_nonneg hδ.le (sub_nonneg.mpr hxy)
  refine ⟨⟨by linarith only [hx.1], by linarith only [hx.2, hδ]⟩,
    ⟨by linarith only [hy.1, hδ], by linarith only [hy.2]⟩, by ring, ?_⟩
  have he : (x - δ) ^ 2 + (y + δ) ^ 2 -
      (x ^ 2 + y ^ 2 + 2 * δ ^ 2) = 2 * (δ * (y - x)) := by ring
  have hgain : 0 ≤ 2 * (δ * (y - x)) := mul_nonneg (by norm_num) hprod
  rw [← he] at hgain
  exact sub_nonneg.mp hgain

/-- The same perturbation without assuming the order of the two positions.
Equal values are allowed. The disjunction records which position moves
outward in which direction. -/
theorem pair_outward_gain (a b δ x y : ℝ)
    (hδ : 0 < δ)
    (hx : δ ≤ x - a ∧ δ ≤ b - x)
    (hy : δ ≤ y - a ∧ δ ≤ b - y) :
    ∃ u v : ℝ, (a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b) ∧
      ((x ≤ y ∧ u = x - δ ∧ v = y + δ) ∨
       (y ≤ x ∧ u = x + δ ∧ v = y - δ)) ∧
      u + v = x + y ∧ x ^ 2 + y ^ 2 + 2 * δ ^ 2 ≤ u ^ 2 + v ^ 2 := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨hu, hv, hs, hg⟩ := ordered_pair_outward_gain a b δ x y hδ hxy hx hy
    exact ⟨x - δ, y + δ, hu, hv, Or.inl ⟨hxy, rfl, rfl⟩, hs, hg⟩
  · obtain ⟨hv, hu, hs, hg⟩ := ordered_pair_outward_gain a b δ y x hδ hyx hy hx
    refine ⟨x + δ, y - δ, hu, hv, Or.inr ⟨hyx, rfl, rfl⟩, ?_, ?_⟩
    · ring
    · simpa only [add_comm (y ^ 2) (x ^ 2),
        add_comm ((y - δ) ^ 2) ((x + δ) ^ 2)] using hg

/-- Occurrence extraction for a Boolean filter. No value inequality is
required: two retained occurrences may have the same real value. -/
private theorem split_one_filtered {α : Type*} (q : α → Bool) (xs : List α)
    (h : 0 < (xs.filter q).length) :
    ∃ pre post : List α, ∃ x : α, xs = pre ++ (x :: post) ∧ q x = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : q x with
    | true => exact ⟨[], xs, x, rfl, hx⟩
    | false =>
      have ht : 0 < (xs.filter q).length := by
        simpa [List.filter_cons, hx] using h
      obtain ⟨pre, post, y, he, hy⟩ := ih ht
      exact ⟨x :: pre, post, y, congrArg (List.cons x) he, hy⟩

private theorem split_two_filtered {α : Type*} (q : α → Bool) (xs : List α)
    (h : 1 < (xs.filter q).length) :
    ∃ pre mid post : List α, ∃ x y : α,
      xs = pre ++ (x :: (mid ++ (y :: post))) ∧ q x = true ∧ q y = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : q x with
    | true =>
      have hc : ((x :: xs).filter q).length = (xs.filter q).length + 1 := by
        simp [List.filter_cons, hx]
      have ht : 0 < (xs.filter q).length := by omega
      obtain ⟨mid, post, y, he, hy⟩ := split_one_filtered q xs ht
      exact ⟨[], mid, post, x, y, congrArg (List.cons x) he, hx, hy⟩
    | false =>
      have ht : 1 < (xs.filter q).length := by
        simpa [List.filter_cons, hx] using h
      obtain ⟨pre, mid, post, u, v, he, hu, hv⟩ := ih ht
      exact ⟨x :: pre, mid, post, u, v, congrArg (List.cons x) he, hu, hv⟩

/-- The quantitative counterpart of `improve_gap_of_two_interior` in the
imported rigidity module. The new list is obtained by changing only the
selected two positions. Its actual length and sum are unchanged, and the
original unnormalized endpoint deficit falls by at least `2 * δ^2`. -/
theorem improve_gap_of_two_deep_interior (a b δ : ℝ) (xs : List ℝ)
    (hδ : 0 < δ) (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hcount : 1 < deepInteriorCount a b δ xs) :
    ∃ ys : List ℝ, ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ y ∈ ys, a ≤ y ∧ y ≤ b) ∧
      gapSum a b ys + 2 * δ ^ 2 ≤ gapSum a b xs := by
  let q : ℝ → Bool := fun x => decide (δ ≤ min (dist x a) (dist x b))
  have hc : 1 < (xs.filter q).length := by
    simpa only [q, deepInteriorCount] using hcount
  obtain ⟨pre, mid, post, x, y, he, hqx, hqy⟩ := split_two_filtered q xs hc
  have hxmem : x ∈ xs := by rw [he]; simp
  have hymem : y ∈ xs := by rw [he]; simp
  have hxd : δ ≤ min (dist x a) (dist x b) :=
    of_decide_eq_true (show decide (δ ≤ min (dist x a) (dist x b)) = true from hqx)
  have hyd : δ ≤ min (dist y a) (dist y b) :=
    of_decide_eq_true (show decide (δ ≤ min (dist y a) (dist y b)) = true from hqy)
  obtain ⟨u, v, hu, hv, _, hsum, hsq⟩ := pair_outward_gain a b δ x y hδ
    (endpoint_margins a b δ x (hxs x hxmem) hxd)
    (endpoint_margins a b δ y (hxs y hymem) hyd)
  have heq : (x - a) * (b - x) + (y - a) * (b - y) -
      ((u - a) * (b - u) + (v - a) * (b - v)) =
      u ^ 2 + v ^ 2 - (x ^ 2 + y ^ 2) := by
    calc
      _ = (a + b) * (x + y - (u + v)) +
          (u ^ 2 + v ^ 2 - (x ^ 2 + y ^ 2)) := by ring
      _ = _ := by rw [hsum, sub_self, mul_zero, zero_add]
  have hgap : (u - a) * (b - u) + (v - a) * (b - v) + 2 * δ ^ 2 ≤
      (x - a) * (b - x) + (y - a) * (b - y) := by
    linarith only [heq, hsq]
  let ys := pre ++ (u :: (mid ++ (v :: post)))
  refine ⟨ys, ?_, ?_, ?_, ?_⟩
  · simp only [ys, he, List.length_append, List.length_cons]
  · simp only [ys, he, List.sum_append, List.sum_cons]
    linarith only [hsum]
  · intro z hz
    have hm : z ∈ pre ∨ z = u ∨ z ∈ mid ∨ z = v ∨ z ∈ post := by
      simpa only [ys, List.mem_append, List.mem_cons, or_assoc] using hz
    rcases hm with hp | hzu | hm | hzv | ht
    · exact hxs z (by rw [he]; simp [hp])
    · simpa only [hzu] using hu
    · exact hxs z (by rw [he]; simp [hm])
    · simpa only [hzv] using hv
    · exact hxs z (by rw [he]; simp [ht])
  · simp only [ys, he, gapSum, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    linarith only [hgap]

/-- Quantitative excess over the existing fixed-length, fixed-sum minimum.
The single-interval fractional bound is invoked on the improved list. -/
theorem fixed_interval_gap_excess_of_two_deep_interior
    (a b δ : ℝ) (n : ℕ) (S : ℝ) (xs : List ℝ)
    (hab : a < b) (hδ : 0 < δ)
    (hlen : xs.length = n) (hsum : xs.sum = S)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hcount : 1 < deepInteriorCount a b δ xs) :
    intervalFractionalCost a b n S + 2 * δ ^ 2 ≤ gapSum a b xs := by
  obtain ⟨ys, hlen', hsum', hys, hgap⟩ :=
    improve_gap_of_two_deep_interior a b δ xs hδ hxs hcount
  have hbound := fixed_interval_fractional_cost_le_gapSum a b n S ys hab
    (hlen'.trans hlen) (hsum'.trans hsum) hys
  linarith only [hbound, hgap]

/-- If either group contains two occurrences at distance at least `δ`
from its own two endpoints, then its original combined population
variance lies at least `2 * δ^2 / (nL + nH)` below the exact maximum.
No distinctness assumption on the two real values is imposed. -/
theorem two_group_interior_quantitative_gap
    (a c b δ : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hac : a < c) (hcb : c < b) (hδ : 0 < δ)
    (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hcount : 1 < deepInteriorCount a c δ lo ∨
              1 < deepInteriorCount c b δ hi) :
    2 * δ ^ 2 / ((nL + nH : ℕ) : ℝ) ≤
      twoGroupSharpVariance a c b nL nH SL SH - variance (lo ++ hi) := by
  have htotal : 2 * δ ^ 2 +
      (intervalFractionalCost a c nL SL + intervalFractionalCost c b nH SH) ≤
        gapSum a c lo + gapSum c b hi := by
    rcases hcount with hl | hh
    · have hlow := fixed_interval_gap_excess_of_two_deep_interior a c δ nL SL lo
        hac hδ hlenL hsumL hL hl
      have hhigh := fixed_interval_fractional_cost_le_gapSum c b nH SH hi
        hcb hlenH hsumH hH
      linarith only [hlow, hhigh]
    · have hlow := fixed_interval_fractional_cost_le_gapSum a c nL SL lo
        hac hlenL hsumL hL
      have hhigh := fixed_interval_gap_excess_of_two_deep_interior c b δ nH SH hi
        hcb hδ hlenH hsumH hH hh
      linarith only [hlow, hhigh]
  have hN : (0 : ℝ) ≤ ((nL + nH : ℕ) : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right htotal hN
  rw [add_div] at hdiv
  have hv := variance_eq_fixed_ideal_sub_deficit a c b nL nH SL SH lo hi
    hnL hnH hlenL hlenH hsumL hsumH
  unfold averageEndpointDeficit at hv
  rw [List.length_append, hlenL, hlenH] at hv
  unfold twoGroupSharpVariance twoGroupFractionalMinimum
  linarith only [hv, hdiv]

end
end HertlingTwoGroupInteriorQuantitativeGap

#print axioms HertlingTwoGroupInteriorQuantitativeGap.ordered_pair_outward_gain
#print axioms HertlingTwoGroupInteriorQuantitativeGap.pair_outward_gain
#print axioms HertlingTwoGroupInteriorQuantitativeGap.improve_gap_of_two_deep_interior
#print axioms HertlingTwoGroupInteriorQuantitativeGap.fixed_interval_gap_excess_of_two_deep_interior
#print axioms HertlingTwoGroupInteriorQuantitativeGap.two_group_interior_quantitative_gap
