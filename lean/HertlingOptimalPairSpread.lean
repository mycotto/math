import HertlingUnequalSplitVariance

/-!
# Optimal outward spread of two real sample entries

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, American Mathematical
Monthly (2026), DOI: 10.1080/00029890.2026.2708352.

For two ordered entries in an interval we identify the greatest feasible
nonnegative outward step, compute its exact square gain, and show that
at least one moved entry reaches an endpoint. The finite-list result
selects two distinct occurrences by an actual list decomposition, not
by requiring two different real values. It preserves all other positions.
It uses the original gapSum, mean and population variance definitions.
No spectral or novelty claim is made.
-/

namespace HertlingOptimalPairSpread

open HertlingUnequalSplitVariance

noncomputable section

/-- Feasible steps for the prescribed ordered outward motion. -/
def outwardFeasible (a b x y d : ℝ) : Prop :=
  0 ≤ d ∧ a ≤ x - d ∧ x - d ≤ b ∧ a ≤ y + d ∧ y + d ≤ b

/-- The maximal feasible step when `x ≤ y`. -/
def optimalSlack (a b x y : ℝ) : ℝ := min (x - a) (b - y)

/-- The full interval of feasible steps, including zero and both endpoints. -/
theorem outwardFeasible_iff (a b x y d : ℝ)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    outwardFeasible a b x y d ↔ 0 ≤ d ∧ d ≤ optimalSlack a b x y := by
  unfold outwardFeasible optimalSlack
  constructor
  · rintro ⟨hd, hxlo, _, _, hyhi⟩
    exact ⟨hd, le_min (by linarith only [hxlo]) (by linarith only [hyhi])⟩
  · rintro ⟨hd, hmax⟩
    have hl : d ≤ x - a := hmax.trans (min_le_left _ _)
    have hr : d ≤ b - y := hmax.trans (min_le_right _ _)
    exact ⟨hd, by linarith only [hl], by linarith only [hxy, hyb, hd],
      by linarith only [hax, hxy, hd], by linarith only [hr]⟩

/-- The greatest feasible step, not merely a supremum. -/
theorem optimalSlack_isGreatest (a b x y : ℝ)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    IsGreatest {d : ℝ | outwardFeasible a b x y d} (optimalSlack a b x y) := by
  have hd : 0 ≤ optimalSlack a b x y :=
    le_min (sub_nonneg.mpr hax) (sub_nonneg.mpr hyb)
  refine ⟨(outwardFeasible_iff a b x y _ hax hxy hyb).2 ⟨hd, le_rfl⟩, ?_⟩
  intro d hd'
  exact ((outwardFeasible_iff a b x y d hax hxy hyb).1 hd').2

/-- Exact conservation of the pair sum and exact square gain at any step. -/
theorem ordered_pair_spread_identity (x y d : ℝ) :
    (x - d) + (y + d) = x + y ∧
    (x - d)^2 + (y + d)^2 - (x^2 + y^2) =
      2 * d * (y - x) + 2 * d^2 := by
  constructor <;> ring

/-- At the greatest step at least one of the two moved entries hits its
outward endpoint. The statement also covers zero slack and ties. -/
theorem optimalSlack_hits_endpoint (a b x y : ℝ) :
    x - optimalSlack a b x y = a ∨ y + optimalSlack a b x y = b := by
  unfold optimalSlack
  rcases le_total (x - a) (b - y) with h | h
  · rw [min_eq_left h]
    left
    ring
  · rw [min_eq_right h]
    right
    ring

/-- At the maximal feasible step the moved pair is feasible, preserves its
sum, has the exact square gain, and hits an endpoint. -/
theorem optimal_ordered_pair_spread (a b x y : ℝ)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    let d := optimalSlack a b x y
    outwardFeasible a b x y d ∧
    (x - d) + (y + d) = x + y ∧
    (x - d)^2 + (y + d)^2 - (x^2 + y^2) =
      2 * d * (y - x) + 2 * d^2 ∧
    (x - d = a ∨ y + d = b) := by
  exact ⟨(optimalSlack_isGreatest a b x y hax hxy hyb).1,
    (ordered_pair_spread_identity x y (optimalSlack a b x y)).1,
    (ordered_pair_spread_identity x y (optimalSlack a b x y)).2,
    optimalSlack_hits_endpoint a b x y⟩

/-- The square gain is maximized at the greatest feasible step. -/
theorem optimalSlack_maximizes_gain (a b x y d : ℝ)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hf : outwardFeasible a b x y d) :
    let D := optimalSlack a b x y
    (x - d)^2 + (y + d)^2 ≤ (x - D)^2 + (y + D)^2 := by
  let D := optimalSlack a b x y
  have hd := (outwardFeasible_iff a b x y d hax hxy hyb).1 hf
  have hD : d ≤ D := hd.2
  have h1 : 0 ≤ (D - d) * (y - x) :=
    mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hxy)
  have h2 : 0 ≤ (D - d) * (D + d) :=
    mul_nonneg (sub_nonneg.mpr hD) (add_nonneg (hd.1.trans hD) hd.1)
  change (x - d)^2 + (y + d)^2 ≤ (x - D)^2 + (y + D)^2
  have he : (x - D)^2 + (y + D)^2 - ((x - d)^2 + (y + d)^2) =
      2 * ((D - d) * (y - x)) + 2 * ((D - d) * (D + d)) := by ring
  have hn : 0 ≤ 2 * ((D - d) * (y - x)) + 2 * ((D - d) * (D + d)) :=
    add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg (by norm_num) h2)
  rw [← he] at hn
  exact sub_nonneg.mp hn

/-- Maximal step for two entries in arbitrary list order. -/
def pairSlack (a b x y : ℝ) : ℝ := optimalSlack a b (min x y) (max x y)

/-- Exact increase in the sum of squares for the optimally moved pair. -/
def pairSpreadGain (a b x y : ℝ) : ℝ :=
  2 * pairSlack a b x y * (max x y - min x y) + 2 * (pairSlack a b x y)^2

/-- Realize the ordered construction at the two original positions,
regardless of their numerical order. The tie case is allowed. -/
theorem optimal_pair_spread (a b x y : ℝ)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    ∃ u v : ℝ,
      0 ≤ pairSlack a b x y ∧
      (a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b) ∧
      ((x ≤ y ∧ u = x - pairSlack a b x y ∧ v = y + pairSlack a b x y) ∨
       (y ≤ x ∧ u = x + pairSlack a b x y ∧ v = y - pairSlack a b x y)) ∧
      u + v = x + y ∧
      u^2 + v^2 - (x^2 + y^2) = pairSpreadGain a b x y ∧
      (u = a ∨ u = b ∨ v = a ∨ v = b) := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨hf, hs, hg, he⟩ := optimal_ordered_pair_spread a b x y hx.1 hxy hy.2
    change outwardFeasible a b x y (optimalSlack a b x y) at hf
    unfold outwardFeasible at hf
    obtain ⟨hd, hua, hub, hva, hvb⟩ := hf
    simp only [pairSpreadGain, pairSlack, min_eq_left hxy, max_eq_right hxy]
    refine ⟨x - optimalSlack a b x y, y + optimalSlack a b x y,
      hd, ⟨hua, hub⟩, ⟨hva, hvb⟩, Or.inl ⟨hxy, rfl, rfl⟩, hs, hg, ?_⟩
    rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inr he))
  · obtain ⟨hf, hs, hg, he⟩ := optimal_ordered_pair_spread a b y x hy.1 hyx hx.2
    change outwardFeasible a b y x (optimalSlack a b y x) at hf
    unfold outwardFeasible at hf
    obtain ⟨hd, hva, hvb, hua, hub⟩ := hf
    simp only [pairSpreadGain, pairSlack, min_eq_right hyx, max_eq_left hyx]
    refine ⟨x + optimalSlack a b y x, y - optimalSlack a b y x,
      hd, ⟨hua, hub⟩, ⟨hva, hvb⟩, Or.inr ⟨hyx, rfl, rfl⟩, by ring, ?_, ?_⟩
    · calc
        _ = (y - optimalSlack a b y x)^2 + (x + optimalSlack a b y x)^2 -
            (y^2 + x^2) := by ring
        _ = _ := hg
    · rcases he with he | he
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inl he)

/-- Two actual occurrences at positions `pre.length` and
`pre.length + 1 + mid.length`. Changing the two displayed entries
leaves the prefix, middle, and suffix untouched. -/
def twoOccurrences (pre mid post : List ℝ) (x y : ℝ) : List ℝ :=
  pre ++ (x :: (mid ++ (y :: post)))

/-- The occurrence indices are genuinely distinct and in range, even
when the two real values happen to coincide. -/
theorem twoOccurrences_indices (pre mid post : List ℝ) (x y : ℝ) :
    pre.length < pre.length + 1 + mid.length ∧
    pre.length + 1 + mid.length < (twoOccurrences pre mid post x y).length := by
  simp only [twoOccurrences, List.length_append, List.length_cons]
  omega

/-- Equal list lengths and sums imply equal means. The original
pointwise variance-gap identity then gives the exact variance change. -/
theorem variance_change_eq_gapSum_change (a b : ℝ) (xs ys : List ℝ)
    (hne : xs ≠ []) (hlen : ys.length = xs.length) (hsum : ys.sum = xs.sum) :
    variance ys - variance xs = (gapSum a b xs - gapSum a b ys) / (xs.length : ℝ) := by
  have hne' : ys ≠ [] := by
    intro hz
    have hzero : xs.length = 0 := by simpa only [hz, List.length_nil] using hlen.symm
    exact hne (List.eq_nil_of_length_eq_zero hzero)
  have hm : mean ys = mean xs := by simp only [mean, hlen, hsum]
  have hx := variance_gap_eq_mean_pointwise xs a b hne
  have hy := variance_gap_eq_mean_pointwise ys a b hne'
  rw [hm, hlen] at hy
  rw [sub_div]
  linarith only [hx, hy]

/-- The actual finite-list extension: only the two selected occurrences
are replaced. Length, sum, interval membership, exact square gain, exact
gap decrease, and exact variance increase are all retained. -/
theorem optimal_spread_two_occurrences (a b x y : ℝ) (pre mid post : List ℝ)
    (hxs : ∀ z ∈ twoOccurrences pre mid post x y, a ≤ z ∧ z ≤ b) :
    ∃ u v : ℝ,
      let xs := twoOccurrences pre mid post x y
      let ys := twoOccurrences pre mid post u v
      ((x ≤ y ∧ u = x - pairSlack a b x y ∧ v = y + pairSlack a b x y) ∨
       (y ≤ x ∧ u = x + pairSlack a b x y ∧ v = y - pairSlack a b x y)) ∧
      (u = a ∨ u = b ∨ v = a ∨ v = b) ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ z ∈ ys, a ≤ z ∧ z ≤ b) ∧
      (ys.map (fun z => z^2)).sum - (xs.map (fun z => z^2)).sum = pairSpreadGain a b x y ∧
      gapSum a b xs - gapSum a b ys = pairSpreadGain a b x y ∧
      variance ys - variance xs = pairSpreadGain a b x y / (xs.length : ℝ) := by
  have hx := hxs x (by simp [twoOccurrences])
  have hy := hxs y (by simp [twoOccurrences])
  obtain ⟨u, v, hd, hu, hv, hmoves, hs, hg, he⟩ := optimal_pair_spread a b x y hx hy
  let xs := twoOccurrences pre mid post x y
  let ys := twoOccurrences pre mid post u v
  have hlen : ys.length = xs.length := by
    simp only [xs, ys, twoOccurrences, List.length_append, List.length_cons]
  have hsum : ys.sum = xs.sum := by
    simp only [xs, ys, twoOccurrences, List.sum_append, List.sum_cons]
    linarith only [hs]
  have hys : ∀ z ∈ ys, a ≤ z ∧ z ≤ b := by
    intro z hz
    have hz' : z ∈ pre ∨ z = u ∨ z ∈ mid ∨ z = v ∨ z ∈ post := by
      simpa only [ys, twoOccurrences, List.mem_append, List.mem_cons, or_assoc] using hz
    rcases hz' with hp | hzu | hm | hzv | ht
    · exact hxs z (by simp [twoOccurrences, hp])
    · simpa only [hzu] using hu
    · exact hxs z (by simp [twoOccurrences, hm])
    · simpa only [hzv] using hv
    · exact hxs z (by simp [twoOccurrences, ht])
  have hsq : (ys.map (fun z => z^2)).sum - (xs.map (fun z => z^2)).sum =
      pairSpreadGain a b x y := by
    simp only [xs, ys, twoOccurrences, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    linarith only [hg]
  have hpairgap : (x - a)*(b - x) + (y - a)*(b - y) -
      ((u - a)*(b - u) + (v - a)*(b - v)) = pairSpreadGain a b x y := by
    calc
      _ = (a + b) * ((x + y) - (u + v)) + (u^2 + v^2 - (x^2 + y^2)) := by ring
      _ = _ := by rw [hs, sub_self, mul_zero, zero_add, hg]
  have hgap : gapSum a b xs - gapSum a b ys = pairSpreadGain a b x y := by
    simp only [xs, ys, twoOccurrences, gapSum, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    linarith only [hpairgap]
  have hne : xs ≠ [] := by
    intro hz
    have hzero : xs.length = 0 := by simp only [hz, List.length_nil]
    simp only [xs, twoOccurrences, List.length_append, List.length_cons] at hzero
    omega
  have hvar := variance_change_eq_gapSum_change a b xs ys hne hlen hsum
  rw [hgap] at hvar
  exact ⟨u, v, hmoves, he, hlen, hsum, hys, hsq, hgap, hvar⟩

end
end HertlingOptimalPairSpread

#print axioms HertlingOptimalPairSpread.outwardFeasible_iff
#print axioms HertlingOptimalPairSpread.optimalSlack_isGreatest
#print axioms HertlingOptimalPairSpread.ordered_pair_spread_identity
#print axioms HertlingOptimalPairSpread.optimalSlack_hits_endpoint
#print axioms HertlingOptimalPairSpread.optimal_ordered_pair_spread
#print axioms HertlingOptimalPairSpread.optimalSlack_maximizes_gain
#print axioms HertlingOptimalPairSpread.optimal_pair_spread
#print axioms HertlingOptimalPairSpread.twoOccurrences_indices
#print axioms HertlingOptimalPairSpread.variance_change_eq_gapSum_change
#print axioms HertlingOptimalPairSpread.optimal_spread_two_occurrences
