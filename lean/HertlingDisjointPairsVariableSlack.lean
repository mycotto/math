import HertlingTwoGroupDisjointInteriorPairs

/-!
# Disjoint outward pairs with independently chosen slacks

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample variance context: J. L. Ellis, *The Maximum Variance of a
Finite Sequence, Given Its Mean, Minimum, and Maximum*, American
Mathematical Monthly (2026), DOI: 10.1080/00029890.2026.2708352.

The original interval gaps, population variance, and sharp two-group
maximum are imported. Each selected pair has its own nonnegative slack.
Positions are selected by splitting the actual list, removing the two
occurrences, then recursing on the entire remaining list. Consequently
crossing pairs and equal values at distinct positions are allowed. The
witness list collects the moved pairs first, so its order may change;
length, sum, interval constraints and the variance calculation are retained.
No spectral or novelty claim is made.
-/

namespace HertlingDisjointPairsVariableSlack

open HertlingUnequalSplitVariance
open HertlingTwoGroupFractionalGap
open HertlingTwoGroupSharpVariance
open HertlingTwoGroupInteriorQuantitativeGap
open HertlingTwoGroupDisjointInteriorPairs

noncomputable section

/-- The sum of the squares of the actual list of pair slacks. -/
def slackSquareSum (ds : List ℝ) : ℝ := (ds.map (fun d => d ^ 2)).sum

/-- A selection certificate: remove two distinct occurrences at a time.
Each slack is nonnegative and bounded by both endpoint distances of
both selected entries. The recursive input contains all unselected
occurrences, including those before and between the selected ones.
The plan therefore does not impose a noncrossing or adjacency condition. -/
inductive DisjointSlackPlan (a b : ℝ) : List ℝ → List ℝ → Prop
  | zero (xs : List ℝ) : DisjointSlackPlan a b [] xs
  | pair {ds pre mid post : List ℝ} {δ x y : ℝ}
      (hδ : 0 ≤ δ)
      (hx : δ ≤ min (dist x a) (dist x b))
      (hy : δ ≤ min (dist y a) (dist y b))
      (htail : DisjointSlackPlan a b ds (pre ++ mid ++ post)) :
      DisjointSlackPlan a b (δ :: ds)
        (pre ++ (x :: (mid ++ (y :: post))))

/-- A realized plan, with the exact outward moves for each pair.
The output lists the moved pairs followed by the untouched remainder.
Selection is by occurrences in the input, not by distinct real values. -/
inductive DisjointVariableOutwardPairs (a b : ℝ) :
    List ℝ → List ℝ → List ℝ → Prop
  | zero (xs : List ℝ) : DisjointVariableOutwardPairs a b [] xs xs
  | pair {ds pre mid post rest' : List ℝ} {δ x y u v : ℝ}
      (hδ : 0 ≤ δ)
      (hx : δ ≤ min (dist x a) (dist x b))
      (hy : δ ≤ min (dist y a) (dist y b))
      (hmoves : (x ≤ y ∧ u = x - δ ∧ v = y + δ) ∨
                (y ≤ x ∧ u = x + δ ∧ v = y - δ))
      (htail : DisjointVariableOutwardPairs a b ds (pre ++ mid ++ post) rest') :
      DisjointVariableOutwardPairs a b (δ :: ds)
        (pre ++ (x :: (mid ++ (y :: post)))) (u :: v :: rest')

/-- Adding untouched positions in front of a selection plan is valid. -/
theorem slack_plan_prepend (a b : ℝ) (ds xs front : List ℝ)
    (h : DisjointSlackPlan a b ds xs) :
    DisjointSlackPlan a b ds (front ++ xs) := by
  induction h with
  | zero xs => exact DisjointSlackPlan.zero _
  | @pair ds pre mid post δ x y hδ hx hy htail ih =>
    have ht : DisjointSlackPlan a b ds ((front ++ pre) ++ mid ++ post) := by
      simpa only [List.append_assoc] using ih
    have hp := DisjointSlackPlan.pair (pre := front ++ pre) (mid := mid)
      (post := post) (x := x) (y := y) hδ hx hy ht
    simpa only [List.append_assoc] using hp

/-- The previous fixed-slack disjoint-pair certificate is a special case
of the new selection plan. This is a compatibility lemma only; the
main bounds below allow an arbitrary list of distinct or equal slacks. -/
theorem fixed_pairs_to_variable_plan (a b δ : ℝ) (m : ℕ) (xs ys : List ℝ)
    (hδ : 0 ≤ δ) (h : DisjointOutwardPairs a b δ m xs ys) :
    DisjointSlackPlan a b (List.replicate m δ) xs := by
  induction h with
  | zero xs => exact DisjointSlackPlan.zero xs
  | @pair m pre mid post post' x y u v hx hy hmoves htail ih =>
    have ht : DisjointSlackPlan a b (List.replicate m δ) (pre ++ mid ++ post) := by
      simpa only [List.append_assoc] using
        (slack_plan_prepend a b (List.replicate m δ) post (pre ++ mid) ih)
    simpa only [List.replicate_succ] using
      (DisjointSlackPlan.pair (pre := pre) (mid := mid) (post := post)
        (x := x) (y := y) hδ hx hy ht)

/-- Distances are the signed margins on a real interval. -/
private theorem signed_margins (a b δ x : ℝ)
    (hx : a ≤ x ∧ x ≤ b) (hd : δ ≤ min (dist x a) (dist x b)) :
    δ ≤ x - a ∧ δ ≤ b - x := by
  have ha : dist x a = x - a := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hb : dist x b = b - x := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  rw [ha, hb] at hd
  exact ⟨hd.trans (min_le_left _ _), hd.trans (min_le_right _ _)⟩

/-- Reuse the earlier positive-slack two-point gain. A zero slack is
allowed and simply leaves the two entries unchanged. -/
theorem pair_outward_gain_nonneg (a b δ x y : ℝ)
    (hδ : 0 ≤ δ)
    (hx : δ ≤ x - a ∧ δ ≤ b - x)
    (hy : δ ≤ y - a ∧ δ ≤ b - y) :
    ∃ u v : ℝ, (a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b) ∧
      ((x ≤ y ∧ u = x - δ ∧ v = y + δ) ∨
       (y ≤ x ∧ u = x + δ ∧ v = y - δ)) ∧
      u + v = x + y ∧ x ^ 2 + y ^ 2 + 2 * δ ^ 2 ≤ u ^ 2 + v ^ 2 := by
  by_cases hz : δ = 0
  · subst δ
    have hxb : a ≤ x ∧ x ≤ b :=
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have hyb : a ≤ y ∧ y ≤ b :=
      ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    refine ⟨x, y, hxb, hyb, ?_, rfl, ?_⟩
    · rcases le_total x y with hxy | hyx
      · exact Or.inl ⟨hxy, by simp, by simp⟩
      · exact Or.inr ⟨hyx, by simp, by simp⟩
    · simp
  · exact pair_outward_gain a b δ x y (lt_of_le_of_ne hδ (Ne.symm hz)) hx hy

/-- Preservation of the pair sum converts the square gain to a decrease
of the original (unnormalized) endpoint gap. -/
private theorem pair_gap_gain (a b δ x y u v : ℝ)
    (hsum : u + v = x + y)
    (hsq : x ^ 2 + y ^ 2 + 2 * δ ^ 2 ≤ u ^ 2 + v ^ 2) :
    (u - a) * (b - u) + (v - a) * (b - v) + 2 * δ ^ 2 ≤
      (x - a) * (b - x) + (y - a) * (b - y) := by
  have heq : (x - a) * (b - x) + (y - a) * (b - y) -
      ((u - a) * (b - u) + (v - a) * (b - v)) =
      u ^ 2 + v ^ 2 - (x ^ 2 + y ^ 2) := by
    calc
      _ = (a + b) * (x + y - (u + v)) +
          (u ^ 2 + v ^ 2 - (x ^ 2 + y ^ 2)) := by ring
      _ = _ := by rw [hsum, sub_self, mul_zero, zero_add]
  linarith only [heq, hsq]

/-- Realize any given selection plan, without assuming the existence of
an improved sample. The output has the same length and sum, remains in
its original interval, and gains at least twice the sum of slack squares. -/
theorem realize_disjoint_slack_plan (a b : ℝ) (ds xs : List ℝ)
    (hplan : DisjointSlackPlan a b ds xs)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    ∃ ys : List ℝ, DisjointVariableOutwardPairs a b ds xs ys ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ y ∈ ys, a ≤ y ∧ y ≤ b) ∧
      gapSum a b ys + 2 * slackSquareSum ds ≤ gapSum a b xs := by
  revert hxs
  induction hplan with
  | zero xs =>
    intro hxs
    exact ⟨xs, DisjointVariableOutwardPairs.zero xs, rfl, rfl, hxs,
      by simp [slackSquareSum]⟩
  | @pair ds pre mid post δ x y hδ hx hy htail ih =>
    intro hxs
    have hrest : ∀ z ∈ pre ++ mid ++ post, a ≤ z ∧ z ≤ b := by
      intro z hz
      apply hxs z
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto
    have hxb : a ≤ x ∧ x ≤ b := hxs x (by simp)
    have hyb : a ≤ y ∧ y ≤ b := hxs y (by simp)
    obtain ⟨rest', hmove, hlen, hsum, hbounds, hgap⟩ := ih hrest
    obtain ⟨u, v, hu, hv, hmoves, hpairSum, hsq⟩ :=
      pair_outward_gain_nonneg a b δ x y hδ
        (signed_margins a b δ x hxb hx) (signed_margins a b δ y hyb hy)
    have hpairGap := pair_gap_gain a b δ x y u v hpairSum hsq
    refine ⟨u :: v :: rest',
      DisjointVariableOutwardPairs.pair hδ hx hy hmoves hmove, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append] at hlen ⊢
      omega
    · simp only [List.sum_cons, List.sum_append] at hsum ⊢
      linarith only [hsum, hpairSum]
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact hu
      · exact hv
      · exact hbounds z hz
    · simp only [gapSum, slackSquareSum, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append] at hgap ⊢
      linarith only [hgap, hpairGap]

/-- Exact accounting for the combined list of pair slacks. -/
theorem slackSquareSum_append (ds es : List ℝ) :
    slackSquareSum (ds ++ es) = slackSquareSum ds + slackSquareSum es := by
  simp only [slackSquareSum, List.map_append, List.sum_append]

/-- Simultaneously realize both groups' arbitrary disjoint plans and
compare the original population variance with the improved variance.
All fixed lengths, group sums, and interval constraints are preserved. -/
theorem two_group_variable_slack_outward_pairs
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi dsL dsH : List ℝ)
    (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hplanL : DisjointSlackPlan a c dsL lo)
    (hplanH : DisjointSlackPlan c b dsH hi) :
    ∃ lo' hi' : List ℝ,
      DisjointVariableOutwardPairs a c dsL lo lo' ∧
      DisjointVariableOutwardPairs c b dsH hi hi' ∧
      lo'.length = nL ∧ hi'.length = nH ∧ lo'.sum = SL ∧ hi'.sum = SH ∧
      (∀ x ∈ lo', a ≤ x ∧ x ≤ c) ∧ (∀ x ∈ hi', c ≤ x ∧ x ≤ b) ∧
      variance (lo ++ hi) +
        2 * slackSquareSum (dsL ++ dsH) / ((nL + nH : ℕ) : ℝ) ≤
        variance (lo' ++ hi') := by
  obtain ⟨lo', hpL, hlL, hsL, hbL, hgL⟩ :=
    realize_disjoint_slack_plan a c dsL lo hplanL hL
  obtain ⟨hi', hpH, hlH, hsH, hbH, hgH⟩ :=
    realize_disjoint_slack_plan c b dsH hi hplanH hH
  have hlL' := hlL.trans hlenL
  have hlH' := hlH.trans hlenH
  have hsL' := hsL.trans hsumL
  have hsH' := hsH.trans hsumH
  refine ⟨lo', hi', hpL, hpH, hlL', hlH', hsL', hsH', hbL, hbH, ?_⟩
  have htotal : gapSum a c lo' + gapSum c b hi' +
      2 * slackSquareSum (dsL ++ dsH) ≤ gapSum a c lo + gapSum c b hi := by
    rw [slackSquareSum_append]
    linarith only [hgL, hgH]
  have hN : (0 : ℝ) ≤ ((nL + nH : ℕ) : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right htotal hN
  rw [add_div] at hdiv
  have hbefore := variance_eq_fixed_ideal_sub_deficit a c b nL nH SL SH lo hi
    hnL hnH hlenL hlenH hsumL hsumH
  have hafter := variance_eq_fixed_ideal_sub_deficit a c b nL nH SL SH lo' hi'
    hnL hnH hlL' hlH' hsL' hsH'
  unfold averageEndpointDeficit at hbefore hafter
  rw [List.length_append, hlenL, hlenH] at hbefore
  rw [List.length_append, hlL', hlH'] at hafter
  linarith only [hdiv, hbefore, hafter]

/-- Quantitative deficit relative to the EXISTING exact sharp maximum.
The numerator is twice the sum of squares of all actual individual
slacks, not a common-threshold lower bound. Empty plans, zero slacks,
and repetitions of values at different positions are allowed. -/
theorem two_group_disjoint_pairs_variable_slack
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi dsL dsH : List ℝ)
    (hac : a < c) (hcb : c < b)
    (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hplanL : DisjointSlackPlan a c dsL lo)
    (hplanH : DisjointSlackPlan c b dsH hi) :
    2 * slackSquareSum (dsL ++ dsH) / ((nL + nH : ℕ) : ℝ) ≤
      twoGroupSharpVariance a c b nL nH SL SH - variance (lo ++ hi) := by
  obtain ⟨lo', hi', _, _, hlL, hlH, hsL, hsH, hbL, hbH, hgain⟩ :=
    two_group_variable_slack_outward_pairs a c b nL nH SL SH lo hi dsL dsH
      hnL hnH hlenL hlenH hsumL hsumH hL hH hplanL hplanH
  have hmax := two_group_variance_le_sharp a c b nL nH SL SH lo' hi'
    hac hcb hnL hnH hlL hlH hsL hsH hbL hbH
  linarith only [hgain, hmax]

end
end HertlingDisjointPairsVariableSlack

#print axioms HertlingDisjointPairsVariableSlack.DisjointSlackPlan
#print axioms HertlingDisjointPairsVariableSlack.DisjointVariableOutwardPairs
#print axioms HertlingDisjointPairsVariableSlack.fixed_pairs_to_variable_plan
#print axioms HertlingDisjointPairsVariableSlack.pair_outward_gain_nonneg
#print axioms HertlingDisjointPairsVariableSlack.realize_disjoint_slack_plan
#print axioms HertlingDisjointPairsVariableSlack.two_group_variable_slack_outward_pairs
#print axioms HertlingDisjointPairsVariableSlack.two_group_disjoint_pairs_variable_slack
