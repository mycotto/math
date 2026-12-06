import HertlingTwoGroupSharpVariance

/-!
# Rigidity of the sharp two-group population variance

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Reference: J. L. Ellis, *The Maximum Variance of a Finite Sequence,
Given Its Mean, Minimum, and Maximum*, American Mathematical Monthly (2026).
DOI: 10.1080/00029890.2026.2708352.

All means, population variances, endpoint deficits and sharp bounds are
those of the imported modules. We use actual lists and count coordinates
with multiplicity. At a maximizer, each group has at most one entry
strictly between its own endpoints. No spectral or novelty claim is made.
-/

namespace HertlingTwoGroupExtremizerRigidity

open HertlingUnequalSplitVariance
open HertlingTwoGroupFractionalGap
open HertlingTwoGroupSharpVariance

noncomputable section

/-- Number of strictly interior coordinates, including repetitions. -/
def interiorCount (a b : ℝ) (xs : List ℝ) : ℕ :=
  (xs.filter (fun x => decide (a < x ∧ x < b))).length

/-- Two strictly interior entries can be replaced by two entries in the
same interval, preserving their sum and strictly increasing their sum of
squares. The new pair has at least one endpoint entry. -/
theorem push_two_interior_outward (a b x y : ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b) :
    ∃ u v : ℝ, (a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b) ∧
      (u = a ∨ u = b) ∧ u + v = x + y ∧
      x ^ 2 + y ^ 2 < u ^ 2 + v ^ 2 := by
  have hab : a ≤ b := hx.1.le.trans hx.2.le
  by_cases hs : x + y ≤ a + b
  · have hv : a ≤ x + y - a ∧ x + y - a ≤ b :=
      ⟨by linarith only [hx.1, hy.1], by linarith only [hs]⟩
    have hp : 0 < 2 * (x - a) * (y - a) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.1)) (sub_pos.mpr hy.1)
    have he : a ^ 2 + (x + y - a) ^ 2 - (x ^ 2 + y ^ 2) =
        2 * (x - a) * (y - a) := by ring
    refine ⟨a, x + y - a, ⟨le_rfl, hab⟩, hv, Or.inl rfl, by ring, ?_⟩
    apply sub_pos.mp
    rw [he]
    exact hp
  · have hv : a ≤ x + y - b ∧ x + y - b ≤ b :=
      ⟨by linarith only [lt_of_not_ge hs], by linarith only [hx.2, hy.2]⟩
    have hp : 0 < 2 * (b - x) * (b - y) :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2)) (sub_pos.mpr hy.2)
    have he : b ^ 2 + (x + y - b) ^ 2 - (x ^ 2 + y ^ 2) =
        2 * (b - x) * (b - y) := by ring
    refine ⟨b, x + y - b, ⟨hab, le_rfl⟩, hv, Or.inr rfl, by ring, ?_⟩
    apply sub_pos.mp
    rw [he]
    exact hp

/-- Extract one interior occurrence, not merely a distinct interior value. -/
private theorem split_at_interior (a b : ℝ) (xs : List ℝ)
    (h : 0 < interiorCount a b xs) :
    ∃ pre post : List ℝ, ∃ x : ℝ,
      xs = pre ++ (x :: post) ∧ (a < x ∧ x < b) := by
  induction xs with
  | nil => simp [interiorCount] at h
  | cons x xs ih =>
    by_cases hx : a < x ∧ x < b
    · exact ⟨[], xs, x, rfl, hx⟩
    · have ht : 0 < interiorCount a b xs := by
        simpa [interiorCount, List.filter_cons, hx] using h
      obtain ⟨pre, post, y, he, hy⟩ := ih ht
      refine ⟨x :: pre, post, y, ?_, hy⟩
      exact congrArg (List.cons x) he

/-- Extract two separate occurrences in the original list. The two real
values need not be different. -/
private theorem split_at_two_interior (a b : ℝ) (xs : List ℝ)
    (h : 1 < interiorCount a b xs) :
    ∃ pre mid post : List ℝ, ∃ x y : ℝ,
      xs = pre ++ (x :: (mid ++ (y :: post))) ∧
      (a < x ∧ x < b) ∧ (a < y ∧ y < b) := by
  induction xs with
  | nil => simp [interiorCount] at h
  | cons x xs ih =>
    by_cases hx : a < x ∧ x < b
    · have hc : interiorCount a b (x :: xs) = interiorCount a b xs + 1 := by
        simp [interiorCount, List.filter_cons, hx]
      have ht : 0 < interiorCount a b xs := by omega
      obtain ⟨mid, post, y, he, hy⟩ := split_at_interior a b xs ht
      refine ⟨[], mid, post, x, y, ?_, hx, hy⟩
      exact congrArg (List.cons x) he
    · have ht : 1 < interiorCount a b xs := by
        simpa [interiorCount, List.filter_cons, hx] using h
      obtain ⟨pre, mid, post, u, v, he, hu, hv⟩ := ih ht
      refine ⟨x :: pre, mid, post, u, v, ?_, hu, hv⟩
      exact congrArg (List.cons x) he

/-- If a feasible list has two interior coordinates, there is another
actual list of the same length and sum, with entries in the same interval,
and with strictly smaller original `gapSum`. Only the selected pair is
changed. -/
theorem improve_gap_of_two_interior (a b : ℝ) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hcount : 1 < interiorCount a b xs) :
    ∃ ys : List ℝ, ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ y ∈ ys, a ≤ y ∧ y ≤ b) ∧ gapSum a b ys < gapSum a b xs := by
  obtain ⟨pre, mid, post, x, y, he, hx, hy⟩ :=
    split_at_two_interior a b xs hcount
  obtain ⟨u, v, hu, hv, _, hsum, hsq⟩ :=
    push_two_interior_outward a b x y hx hy
  have hd : (x - a) * (b - x) + (y - a) * (b - y) -
      ((u - a) * (b - u) + (v - a) * (b - v)) =
      u ^ 2 + v ^ 2 - (x ^ 2 + y ^ 2) := by
    calc
      _ = (a + b) * (x + y - (u + v)) +
          (u ^ 2 + v ^ 2 - (x ^ 2 + y ^ 2)) := by ring
      _ = _ := by rw [hsum, sub_self, mul_zero, zero_add]
  have hgap : (u - a) * (b - u) + (v - a) * (b - v) <
      (x - a) * (b - x) + (y - a) * (b - y) := by
    apply sub_pos.mp
    rw [hd]
    exact sub_pos.mpr hsq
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

/-- A list attaining the previously established exact one-group deficit
cannot have two strictly interior coordinates. The existing bound is
applied to the improved list, without re-proving that bound. -/
theorem interiorCount_le_one_of_gap_minimum
    (a b : ℝ) (n : ℕ) (S : ℝ) (xs : List ℝ)
    (hab : a < b) (hlen : xs.length = n) (hsum : xs.sum = S)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hmin : gapSum a b xs = intervalFractionalCost a b n S) :
    interiorCount a b xs ≤ 1 := by
  by_contra h
  have hcount : 1 < interiorCount a b xs := lt_of_not_ge h
  obtain ⟨ys, hylen, hysum, hy, hgap⟩ :=
    improve_gap_of_two_interior a b xs hxs hcount
  have hbound := fixed_interval_fractional_cost_le_gapSum a b n S ys hab
    (hylen.trans hlen) (hysum.trans hsum) hy
  linarith only [hmin, hgap, hbound]

/-- Every feasible pair attaining the already proved exact maximum of the
population variance has at most one strictly interior coordinate in EACH
of its two groups. No distinctness assumption is imposed on entries. -/
theorem two_group_extremizer_rigidity
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hmax : variance (lo ++ hi) = twoGroupSharpVariance a c b nL nH SL SH) :
    interiorCount a c lo ≤ 1 ∧ interiorCount c b hi ≤ 1 := by
  have hv := variance_eq_fixed_ideal_sub_deficit a c b nL nH SL SH lo hi
    hnL hnH hlenL hlenH hsumL hsumH
  have hdef : averageEndpointDeficit a c b lo hi =
      twoGroupFractionalMinimum a c b nL nH SL SH := by
    unfold twoGroupSharpVariance at hmax
    linarith only [hv, hmax]
  have hNnat : 0 < nL + nH := by omega
  have hN : (0 : ℝ) < ((nL + nH : ℕ) : ℝ) := by exact_mod_cast hNnat
  unfold averageEndpointDeficit twoGroupFractionalMinimum at hdef
  rw [List.length_append, hlenL, hlenH] at hdef
  have htotal : gapSum a c lo + gapSum c b hi =
      intervalFractionalCost a c nL SL + intervalFractionalCost c b nH SH := by
    have hh := congrArg (fun r : ℝ => r * ((nL + nH : ℕ) : ℝ)) hdef
    simpa only [div_mul_cancel₀ _ (ne_of_gt hN)] using hh
  have hl := fixed_interval_fractional_cost_le_gapSum a c nL SL lo
    hac hlenL hsumL hL
  have hh := fixed_interval_fractional_cost_le_gapSum c b nH SH hi
    hcb hlenH hsumH hH
  have heL : gapSum a c lo = intervalFractionalCost a c nL SL := by
    linarith only [htotal, hl, hh]
  have heH : gapSum c b hi = intervalFractionalCost c b nH SH := by
    linarith only [htotal, hl, hh]
  exact ⟨interiorCount_le_one_of_gap_minimum a c nL SL lo hac hlenL hsumL hL heL,
    interiorCount_le_one_of_gap_minimum c b nH SH hi hcb hlenH hsumH hH heH⟩

end
end HertlingTwoGroupExtremizerRigidity

#print axioms HertlingTwoGroupExtremizerRigidity.push_two_interior_outward
#print axioms HertlingTwoGroupExtremizerRigidity.improve_gap_of_two_interior
#print axioms HertlingTwoGroupExtremizerRigidity.interiorCount_le_one_of_gap_minimum
#print axioms HertlingTwoGroupExtremizerRigidity.two_group_extremizer_rigidity
