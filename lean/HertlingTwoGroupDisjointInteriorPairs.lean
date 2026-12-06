import HertlingTwoGroupInteriorQuantitativeGap

/-!
# Quantitative variance deficit from disjoint interior pairs

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample variance context: J. L. Ellis, *The Maximum Variance of a
Finite Sequence, Given Its Mean, Minimum, and Maximum*, American
Mathematical Monthly (2026), DOI: 10.1080/00029890.2026.2708352.

This module uses the original `deepInteriorCount`, `gapSum`, population
`variance`, `pair_outward_gain` and exact two-group maximum. The new
relation records disjoint occurrence pairs in actual lists, even when
the selected values coincide. No spectral or novelty claim is made.
-/

namespace HertlingTwoGroupDisjointInteriorPairs

open HertlingUnequalSplitVariance
open HertlingTwoGroupFractionalGap
open HertlingTwoGroupSharpVariance
open HertlingTwoGroupInteriorQuantitativeGap

noncomputable section

/-- A certificate of `m` disjoint outward pair moves. The unchanged
prefix and intervening block stay in place. The recursive certificate
acts only on the original suffix strictly after the second occurrence.
Thus none of the two selected occurrences can be used again. -/
inductive DisjointOutwardPairs (a b δ : ℝ) : ℕ → List ℝ → List ℝ → Prop
  | zero (xs : List ℝ) : DisjointOutwardPairs a b δ 0 xs xs
  | pair {m : ℕ} {pre mid post post' : List ℝ} {x y u v : ℝ}
      (hx : δ ≤ min (dist x a) (dist x b))
      (hy : δ ≤ min (dist y a) (dist y b))
      (hmoves : (x ≤ y ∧ u = x - δ ∧ v = y + δ) ∨
                (y ≤ x ∧ u = x + δ ∧ v = y - δ))
      (htail : DisjointOutwardPairs a b δ m post post') :
      DisjointOutwardPairs a b δ (m + 1)
        (pre ++ (x :: (mid ++ (y :: post))))
        (pre ++ (u :: (mid ++ (v :: post'))))

/-- Extract the first retained occurrence. The suffix contains exactly
one fewer retained occurrence, not merely at most one fewer. -/
private theorem split_first_filtered {α : Type*} (q : α → Bool)
    (xs : List α) (h : 0 < (xs.filter q).length) :
    ∃ pre post : List α, ∃ x : α,
      xs = pre ++ (x :: post) ∧ q x = true ∧
      (xs.filter q).length = (post.filter q).length + 1 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : q x with
    | true =>
      refine ⟨[], xs, x, rfl, hx, ?_⟩
      simp [List.filter_cons, hx]
    | false =>
      have ht : 0 < (xs.filter q).length := by
        simpa [List.filter_cons, hx] using h
      obtain ⟨pre, post, y, he, hy, hc⟩ := ih ht
      refine ⟨x :: pre, post, y, congrArg (List.cons x) he, hy, ?_⟩
      simpa [List.filter_cons, hx] using hc

/-- Convert the original two-distance test to signed interval margins. -/
private theorem signed_margins (a b δ x : ℝ)
    (hx : a ≤ x ∧ x ≤ b)
    (hd : δ ≤ min (dist x a) (dist x b)) :
    δ ≤ x - a ∧ δ ≤ b - x := by
  have hda : dist x a = x - a := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hdb : dist x b = b - x := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  rw [hda, hdb] at hd
  exact ⟨hd.trans (min_le_left _ _), hd.trans (min_le_right _ _)⟩

/-- A two-point gap decrease follows from the imported outward square
sum gain and preservation of the two-point sum. -/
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

/-- Single-group construction with a certificate of disjoint positions.
Induction consumes exactly two original filtered occurrences at a time.
The outward moves preserve the actual length, sum and enclosing interval;
the original unnormalized gap decreases by at least `2*m*δ^2`. -/
theorem improve_gap_of_disjoint_deep_interior_pairs
    (a b δ : ℝ) (m : ℕ) (xs : List ℝ)
    (hδ : 0 < δ) (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hcount : 2 * m ≤ deepInteriorCount a b δ xs) :
    ∃ ys : List ℝ, DisjointOutwardPairs a b δ m xs ys ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ y ∈ ys, a ≤ y ∧ y ≤ b) ∧
      gapSum a b ys + 2 * (m : ℝ) * δ ^ 2 ≤ gapSum a b xs := by
  induction m generalizing xs with
  | zero =>
    exact ⟨xs, DisjointOutwardPairs.zero xs, rfl, rfl, hxs, by simp⟩
  | succ m ih =>
    let q : ℝ → Bool := fun x => decide (δ ≤ min (dist x a) (dist x b))
    have hc : 2 * (m + 1) ≤ (xs.filter q).length := by
      simpa only [q, deepInteriorCount] using hcount
    have hpos : 0 < (xs.filter q).length := by omega
    obtain ⟨pre, tail, x, he1, hqx, hc1⟩ := split_first_filtered q xs hpos
    have hpos' : 0 < (tail.filter q).length := by omega
    obtain ⟨mid, post, y, he2, hqy, hc2⟩ := split_first_filtered q tail hpos'
    have he : xs = pre ++ (x :: (mid ++ (y :: post))) := by
      rw [he1, he2]
    have hpostcount : 2 * m ≤ deepInteriorCount a b δ post := by
      change 2 * m ≤ (post.filter q).length
      omega
    have hpost : ∀ z ∈ post, a ≤ z ∧ z ≤ b := by
      intro z hz
      exact hxs z (by rw [he]; simp [hz])
    obtain ⟨post', hrec, hlen, hsum, hbounds, hgap⟩ :=
      ih post hpost hpostcount
    have hxmem : x ∈ xs := by rw [he]; simp
    have hymem : y ∈ xs := by rw [he]; simp
    have hxd : δ ≤ min (dist x a) (dist x b) :=
      of_decide_eq_true (show decide (δ ≤ min (dist x a) (dist x b)) = true from hqx)
    have hyd : δ ≤ min (dist y a) (dist y b) :=
      of_decide_eq_true (show decide (δ ≤ min (dist y a) (dist y b)) = true from hqy)
    obtain ⟨u, v, hu, hv, hmoves, hpairSum, hsq⟩ :=
      pair_outward_gain a b δ x y hδ
        (signed_margins a b δ x (hxs x hxmem) hxd)
        (signed_margins a b δ y (hxs y hymem) hyd)
    have hpairGap := pair_gap_gain a b δ x y u v hpairSum hsq
    let ys : List ℝ := pre ++ (u :: (mid ++ (v :: post')))
    refine ⟨ys, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he]
      change DisjointOutwardPairs a b δ (m + 1)
        (pre ++ (x :: (mid ++ (y :: post))))
        (pre ++ (u :: (mid ++ (v :: post'))))
      exact DisjointOutwardPairs.pair hxd hyd hmoves hrec
    · simp only [ys, he, List.length_append, List.length_cons, hlen]
    · simp only [ys, he, List.sum_append, List.sum_cons]
      linarith only [hsum, hpairSum]
    · intro z hz
      have hm : z ∈ pre ∨ z = u ∨ z ∈ mid ∨ z = v ∨ z ∈ post' := by
        simpa only [ys, List.mem_append, List.mem_cons, or_assoc] using hz
      rcases hm with hp | hzu | hm | hzv | ht
      · exact hxs z (by rw [he]; simp [hp])
      · simpa only [hzu] using hu
      · exact hxs z (by rw [he]; simp [hm])
      · simpa only [hzv] using hv
      · exact hbounds z ht
    · have hstep : 2 * ((m + 1 : ℕ) : ℝ) * δ ^ 2 =
          2 * δ ^ 2 + 2 * (m : ℝ) * δ ^ 2 := by
        push_cast <;> ring
      rw [hstep]
      simp only [ys, he, gapSum, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons]
      simp only [gapSum] at hgap
      linarith only [hpairGap, hgap]

/-- In both groups simultaneously, select the indicated number of
disjoint pairs and move them outward. Every other position stays fixed.
The combined population variance gains at least the sum of the two
unnormalized gains divided by the original total length. -/
theorem two_group_disjoint_outward_pairs
    (a c b δ : ℝ) (nL nH mL mH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hδ : 0 < δ) (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hcountL : 2 * mL ≤ deepInteriorCount a c δ lo)
    (hcountH : 2 * mH ≤ deepInteriorCount c b δ hi) :
    ∃ lo' hi' : List ℝ,
      DisjointOutwardPairs a c δ mL lo lo' ∧
      DisjointOutwardPairs c b δ mH hi hi' ∧
      lo'.length = nL ∧ hi'.length = nH ∧ lo'.sum = SL ∧ hi'.sum = SH ∧
      (∀ x ∈ lo', a ≤ x ∧ x ≤ c) ∧ (∀ x ∈ hi', c ≤ x ∧ x ≤ b) ∧
      variance (lo ++ hi) +
        2 * ((mL + mH : ℕ) : ℝ) * δ ^ 2 / ((nL + nH : ℕ) : ℝ) ≤
        variance (lo' ++ hi') := by
  obtain ⟨lo', hpL, hlL, hsL, hbL, hgL⟩ :=
    improve_gap_of_disjoint_deep_interior_pairs a c δ mL lo hδ hL hcountL
  obtain ⟨hi', hpH, hlH, hsH, hbH, hgH⟩ :=
    improve_gap_of_disjoint_deep_interior_pairs c b δ mH hi hδ hH hcountH
  have hlL' := hlL.trans hlenL
  have hlH' := hlH.trans hlenH
  have hsL' := hsL.trans hsumL
  have hsH' := hsH.trans hsumH
  refine ⟨lo', hi', hpL, hpH, hlL', hlH', hsL', hsH', hbL, hbH, ?_⟩
  have htotal : gapSum a c lo' + gapSum c b hi' +
      2 * ((mL + mH : ℕ) : ℝ) * δ ^ 2 ≤ gapSum a c lo + gapSum c b hi := by
    calc
      _ = (gapSum a c lo' + 2 * (mL : ℝ) * δ ^ 2) +
          (gapSum c b hi' + 2 * (mH : ℝ) * δ ^ 2) := by
        push_cast <;> ring
      _ ≤ _ := add_le_add hgL hgH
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

/-- The requested deficit from the existing exact maximum variance. The
same real value may occur at two different selected positions. The
threshold `δ` is inclusive, and either pair count may be zero. -/
theorem two_group_disjoint_interior_pairs
    (a c b δ : ℝ) (nL nH mL mH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hac : a < c) (hcb : c < b) (hδ : 0 < δ)
    (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hcountL : 2 * mL ≤ deepInteriorCount a c δ lo)
    (hcountH : 2 * mH ≤ deepInteriorCount c b δ hi) :
    2 * ((mL + mH : ℕ) : ℝ) * δ ^ 2 / ((nL + nH : ℕ) : ℝ) ≤
      twoGroupSharpVariance a c b nL nH SL SH - variance (lo ++ hi) := by
  obtain ⟨lo', hi', _, _, hlL, hlH, hsL, hsH, hbL, hbH, hgain⟩ :=
    two_group_disjoint_outward_pairs a c b δ nL nH mL mH SL SH lo hi
      hδ hnL hnH hlenL hlenH hsumL hsumH hL hH hcountL hcountH
  have hmax := two_group_variance_le_sharp a c b nL nH SL SH lo' hi'
    hac hcb hnL hnH hlL hlH hsL hsH hbL hbH
  linarith only [hgain, hmax]

end
end HertlingTwoGroupDisjointInteriorPairs

#print axioms HertlingTwoGroupDisjointInteriorPairs.DisjointOutwardPairs
#print axioms HertlingTwoGroupDisjointInteriorPairs.improve_gap_of_disjoint_deep_interior_pairs
#print axioms HertlingTwoGroupDisjointInteriorPairs.two_group_disjoint_outward_pairs
#print axioms HertlingTwoGroupDisjointInteriorPairs.two_group_disjoint_interior_pairs
