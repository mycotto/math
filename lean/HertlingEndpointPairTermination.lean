import HertlingOptimalPairSpread
import HertlingTwoGroupExtremizerRigidity

/-!
# Termination of maximal outward spreads of interior pairs

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

Reuse the actual list decomposition, optimal slack, square gain and
ordered optimal spread from `HertlingOptimalPairSpread`, and the original
`interiorCount` from `HertlingTwoGroupExtremizerRigidity`.
The two selected occurrences may have equal values. Only those positions
are changed. We prove progress and termination, not existence or
classification of maximizers, and make no spectral or novelty claim.
-/

namespace HertlingEndpointPairTermination

open HertlingOptimalPairSpread
open HertlingTwoGroupExtremizerRigidity (interiorCount)

noncomputable section

/-- Strictly interior entries give strictly positive optimal slack. -/
theorem pairSlack_pos_of_interior (a b x y : ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b) :
    0 < pairSlack a b x y := by
  unfold pairSlack optimalSlack
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    exact lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hy.2)
  · rw [min_eq_right hyx, max_eq_left hyx]
    exact lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hx.2)

/-- The existing exact square gain is positive even for equal entries. -/
theorem pairSpreadGain_pos_of_interior (a b x y : ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b) :
    0 < pairSpreadGain a b x y := by
  have hd := pairSlack_pos_of_interior a b x y hx hy
  have hdiff : 0 ≤ max x y - min x y :=
    sub_nonneg.mpr ((min_le_left x y).trans (le_max_left x y))
  have hlin : 0 ≤ 2 * pairSlack a b x y * (max x y - min x y) :=
    mul_nonneg (mul_nonneg (by norm_num) hd.le) hdiff
  have hsq : 0 < 2 * (pairSlack a b x y)^2 :=
    mul_pos (by norm_num) (pow_pos hd 2)
  exact add_pos_of_nonneg_of_pos hlin hsq

private theorem interiorCount_append (a b : ℝ) (xs ys : List ℝ) :
    interiorCount a b (xs ++ ys) =
      interiorCount a b xs + interiorCount a b ys := by
  simp [interiorCount, List.filter_append, List.length_append]

private theorem interiorCount_cons (a b x : ℝ) (xs : List ℝ) :
    interiorCount a b (x :: xs) =
      (if a < x ∧ x < b then 1 else 0) + interiorCount a b xs := by
  by_cases hx : a < x ∧ x < b <;>
    simp [interiorCount, List.filter_cons, hx, Nat.add_comm]

/-- Count occurrences separately in the unchanged pieces and at the two
selected positions. No distinctness condition is imposed on the values. -/
theorem interiorCount_twoOccurrences (a b x y : ℝ) (pre mid post : List ℝ) :
    interiorCount a b (twoOccurrences pre mid post x y) =
      interiorCount a b pre +
        ((if a < x ∧ x < b then 1 else 0) +
          (interiorCount a b mid +
            ((if a < y ∧ y < b then 1 else 0) + interiorCount a b post))) := by
  simp only [twoOccurrences, interiorCount_append, interiorCount_cons]

/-- Replacing two interior occurrences by a pair with an endpoint
occurrence decreases the original interior count by at least one. -/
theorem interiorCount_drop_at_endpoint (a b x y u v : ℝ)
    (pre mid post : List ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (he : u = a ∨ u = b ∨ v = a ∨ v = b) :
    interiorCount a b (twoOccurrences pre mid post u v) + 1 ≤
      interiorCount a b (twoOccurrences pre mid post x y) := by
  have hn : ¬ (a < u ∧ u < b) ∨ ¬ (a < v ∧ v < b) := by
    rcases he with h | h | h | h
    · left
      intro hu
      linarith only [hu.1, h]
    · left
      intro hu
      linarith only [hu.2, h]
    · right
      intro hv
      linarith only [hv.1, h]
    · right
      intro hv
      linarith only [hv.2, h]
  rw [interiorCount_twoOccurrences, interiorCount_twoOccurrences]
  simp only [hx, hy, true_and, if_true]
  rcases hn with hu | hv
  · by_cases hv : a < v ∧ v < b <;>
      simp only [hu, hv, true_and, false_and, and_false, if_true, if_false] <;> omega
  · by_cases hu : a < u ∧ u < b <;>
      simp only [hu, hv, true_and, false_and, and_false, if_true, if_false] <;> omega

/-- A step chooses two strict interior occurrences of the actual list,
then moves them by the existing maximal slack in the correct directions.
The equality of the unchanged prefix, middle and suffix is part of the
relation. The relation does not assume count decrease, sum conservation,
square gain, feasibility of the output, or endpoint contact. -/
def EndpointPairStep (a b : ℝ) (xs ys : List ℝ) : Prop :=
  ∃ (pre mid post : List ℝ) (x y u v : ℝ),
    xs = twoOccurrences pre mid post x y ∧
    ys = twoOccurrences pre mid post u v ∧
    (a < x ∧ x < b) ∧ (a < y ∧ y < b) ∧
    ((x ≤ y ∧ u = x - pairSlack a b x y ∧ v = y + pairSlack a b x y) ∨
     (y ≤ x ∧ u = x + pairSlack a b x y ∧ v = y - pairSlack a b x y))

/-- The old ordered maximal-spread theorem verifies either orientation
of an actual move; even a tie can use either orientation. -/
private theorem moved_pair_properties (a b x y u v : ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (hm : (x ≤ y ∧ u = x - pairSlack a b x y ∧ v = y + pairSlack a b x y) ∨
          (y ≤ x ∧ u = x + pairSlack a b x y ∧ v = y - pairSlack a b x y)) :
    (a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b) ∧
    u + v = x + y ∧
    u^2 + v^2 - (x^2 + y^2) = pairSpreadGain a b x y ∧
    (u = a ∨ u = b ∨ v = a ∨ v = b) := by
  rcases hm with ⟨hxy, hu, hv⟩ | ⟨hyx, hu, hv⟩
  · obtain ⟨hf, hs, hg, he⟩ :=
      optimal_ordered_pair_spread a b x y hx.1.le hxy hy.2.le
    change outwardFeasible a b x y (optimalSlack a b x y) at hf
    obtain ⟨_, hua, hub, hva, hvb⟩ := hf
    rw [hu, hv]
    simp only [pairSlack, pairSpreadGain, min_eq_left hxy, max_eq_right hxy]
    refine ⟨⟨hua, hub⟩, ⟨hva, hvb⟩, hs, hg, ?_⟩
    rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inr he))
  · obtain ⟨hf, hs, hg, he⟩ :=
      optimal_ordered_pair_spread a b y x hy.1.le hyx hx.2.le
    change outwardFeasible a b y x (optimalSlack a b y x) at hf
    obtain ⟨_, hva, hvb, hua, hub⟩ := hf
    rw [hu, hv]
    simp only [pairSlack, pairSpreadGain, min_eq_right hyx, max_eq_left hyx]
    refine ⟨⟨hua, hub⟩, ⟨hva, hvb⟩, ?_, ?_, ?_⟩
    · linarith only [hs]
    · calc
        _ = (y - optimalSlack a b y x)^2 + (x + optimalSlack a b y x)^2 -
            (y^2 + x^2) := by ring
        _ = _ := hg
    · rcases he with he | he
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inl he)

/-- Every specified pair of distinct interior occurrences admits a maximal
outward move with all other positions unchanged. -/
theorem endpoint_pair_step_at_occurrences (a b x y : ℝ) (pre mid post : List ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b) :
    ∃ u v : ℝ, EndpointPairStep a b (twoOccurrences pre mid post x y)
      (twoOccurrences pre mid post u v) := by
  obtain ⟨u, v, _, _, _, hm, _, _, _⟩ := optimal_pair_spread a b x y
    ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩
  refine ⟨u, v, ?_⟩
  unfold EndpointPairStep
  exact ⟨pre, mid, post, x, y, u, v, rfl, rfl, hx, hy, hm⟩

/-- Every step preserves length, sum and feasibility, strictly increases
the actual square sum and decreases the actual interior count by at least
one. Its defining decomposition keeps all other positions unchanged. -/
theorem endpoint_pair_step_properties (a b : ℝ) (xs ys : List ℝ)
    (hs : EndpointPairStep a b xs ys)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b) :
    ys.length = xs.length ∧ ys.sum = xs.sum ∧
    (∀ z ∈ ys, a ≤ z ∧ z ≤ b) ∧
    (xs.map (fun z => z^2)).sum < (ys.map (fun z => z^2)).sum ∧
    interiorCount a b ys + 1 ≤ interiorCount a b xs := by
  unfold EndpointPairStep at hs
  obtain ⟨pre, mid, post, x, y, u, v, hex, hey, hx, hy, hm⟩ := hs
  subst xs
  subst ys
  obtain ⟨hu, hv, hsum, hg, he⟩ := moved_pair_properties a b x y u v hx hy hm
  have hgain : 0 < pairSpreadGain a b x y := pairSpreadGain_pos_of_interior a b x y hx hy
  refine ⟨?_, ?_, ?_, ?_, interiorCount_drop_at_endpoint a b x y u v pre mid post hx hy he⟩
  · simp only [twoOccurrences, List.length_append, List.length_cons]
  · simp only [twoOccurrences, List.sum_append, List.sum_cons]
    linarith only [hsum]
  · intro z hz
    have hz' : z ∈ pre ∨ z = u ∨ z ∈ mid ∨ z = v ∨ z ∈ post := by
      simpa only [twoOccurrences, List.mem_append, List.mem_cons, or_assoc] using hz
    rcases hz' with hp | hzu | hm' | hzv | ht
    · exact hxs z (by simp [twoOccurrences, hp])
    · simpa only [hzu] using hu
    · exact hxs z (by simp [twoOccurrences, hm'])
    · simpa only [hzv] using hv
    · exact hxs z (by simp [twoOccurrences, ht])
  · simp only [twoOccurrences, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    linarith only [hg, hgain]

/-- Convenient one-step statement for the two explicitly given occurrences,
including their in-range distinct indices. -/
theorem endpoint_pair_step_two_occurrences (a b x y : ℝ) (pre mid post : List ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (hxs : ∀ z ∈ twoOccurrences pre mid post x y, a ≤ z ∧ z ≤ b) :
    ∃ u v : ℝ,
      let xs := twoOccurrences pre mid post x y
      let ys := twoOccurrences pre mid post u v
      EndpointPairStep a b xs ys ∧
      pre.length < pre.length + 1 + mid.length ∧
      pre.length + 1 + mid.length < xs.length ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ z ∈ ys, a ≤ z ∧ z ≤ b) ∧
      (xs.map (fun z => z^2)).sum < (ys.map (fun z => z^2)).sum ∧
      interiorCount a b ys + 1 ≤ interiorCount a b xs := by
  obtain ⟨u, v, hs⟩ := endpoint_pair_step_at_occurrences a b x y pre mid post hx hy
  obtain ⟨hi, hj⟩ := twoOccurrences_indices pre mid post x y
  obtain ⟨hlen, hsum, hys, hsq, hc⟩ := endpoint_pair_step_properties a b _ _ hs hxs
  exact ⟨u, v, hs, hi, hj, hlen, hsum, hys, hsq, hc⟩

private theorem extract_interior_occurrence (a b : ℝ) (xs : List ℝ)
    (h : 0 < interiorCount a b xs) :
    ∃ pre post : List ℝ, ∃ x : ℝ,
      xs = pre ++ (x :: post) ∧ (a < x ∧ x < b) := by
  induction xs with
  | nil => simp [interiorCount] at h
  | cons x xs ih =>
    by_cases hx : a < x ∧ x < b
    · exact ⟨[], xs, x, rfl, hx⟩
    · have ht : 0 < interiorCount a b xs := by
        simpa only [interiorCount_cons, hx, if_false, zero_add] using h
      obtain ⟨pre, post, y, he, hy⟩ := ih ht
      exact ⟨x :: pre, post, y, congrArg (List.cons x) he, hy⟩

private theorem extract_two_interior_occurrences (a b : ℝ) (xs : List ℝ)
    (h : 1 < interiorCount a b xs) :
    ∃ pre mid post : List ℝ, ∃ x y : ℝ,
      xs = twoOccurrences pre mid post x y ∧
      (a < x ∧ x < b) ∧ (a < y ∧ y < b) := by
  induction xs with
  | nil => simp [interiorCount] at h
  | cons x xs ih =>
    by_cases hx : a < x ∧ x < b
    · have hc : interiorCount a b (x :: xs) = 1 + interiorCount a b xs := by
        rw [interiorCount_cons, if_pos hx]
      have ht : 0 < interiorCount a b xs := by omega
      obtain ⟨mid, post, y, he, hy⟩ := extract_interior_occurrence a b xs ht
      exact ⟨[], mid, post, x, y, congrArg (List.cons x) he, hx, hy⟩
    · have ht : 1 < interiorCount a b xs := by
        simpa only [interiorCount_cons, hx, if_false, zero_add] using h
      obtain ⟨pre, mid, post, u, v, he, hu, hv⟩ := ih ht
      exact ⟨x :: pre, mid, post, u, v, congrArg (List.cons x) he, hu, hv⟩

/-- A step is possible exactly when the list has at least two interior
occurrences. This equivalence does not require the other entries to lie
in the interval; feasibility is needed only for the global preservation
statement. -/
theorem endpoint_pair_step_exists_iff (a b : ℝ) (xs : List ℝ) :
    (∃ ys, EndpointPairStep a b xs ys) ↔ 1 < interiorCount a b xs := by
  constructor
  · rintro ⟨ys, hs⟩
    unfold EndpointPairStep at hs
    obtain ⟨pre, mid, post, x, y, u, v, hex, _, hx, hy, _⟩ := hs
    rw [hex, interiorCount_twoOccurrences]
    simp only [hx, hy, true_and, if_true]
    omega
  · intro hc
    obtain ⟨pre, mid, post, x, y, hex, hx, hy⟩ :=
      extract_two_interior_occurrences a b xs hc
    obtain ⟨u, v, hs⟩ := endpoint_pair_step_at_occurrences a b x y pre mid post hx hy
    refine ⟨twoOccurrences pre mid post u v, ?_⟩
    rw [hex]
    exact hs

/-- Actual finite chains, with exactly `k` maximal outward moves. -/
inductive EndpointPairSteps (a b : ℝ) : ℕ → List ℝ → List ℝ → Prop where
  | done (xs : List ℝ) : EndpointPairSteps a b 0 xs xs
  | more {k : ℕ} {xs ys zs : List ℝ}
      (hs : EndpointPairStep a b xs ys) (ht : EndpointPairSteps a b k ys zs) :
      EndpointPairSteps a b (k + 1) xs zs

/-- Along ANY actual chain all feasibility constraints are preserved,
square sums are nondecreasing, and `k` is bounded by the decrease of
the original count. In particular no choice of pairs can run indefinitely. -/
theorem endpoint_pair_steps_properties (a b : ℝ) {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys) :
    (∀ z ∈ xs, a ≤ z ∧ z ≤ b) →
    ys.length = xs.length ∧ ys.sum = xs.sum ∧
    (∀ z ∈ ys, a ≤ z ∧ z ≤ b) ∧
    (xs.map (fun z => z^2)).sum ≤ (ys.map (fun z => z^2)).sum ∧
    interiorCount a b ys + k ≤ interiorCount a b xs := by
  induction hp with
  | done xs =>
    intro hxs
    exact ⟨rfl, rfl, hxs, le_rfl, by simp⟩
  | @more k xs ys zs hs ht ih =>
    intro hxs
    obtain ⟨hlen, hsum, hys, hsq, hc⟩ := endpoint_pair_step_properties a b xs ys hs hxs
    obtain ⟨hlen', hsum', hzs, hsq', hc'⟩ := ih hys
    exact ⟨hlen'.trans hlen, hsum'.trans hsum, hzs, hsq.le.trans hsq', by omega⟩

/-- Uniform bound for every finite prefix of any feasible sequence of
maximal pair moves. -/
theorem endpoint_pair_steps_length_bound (a b : ℝ) {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys) (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b) :
    k ≤ interiorCount a b xs := by
  have hc := (endpoint_pair_steps_properties a b hp hxs).2.2.2.2
  omega

private theorem terminal_path_aux (a b : ℝ) (m : ℕ) :
    ∀ xs : List ℝ, interiorCount a b xs ≤ m →
      (∀ z ∈ xs, a ≤ z ∧ z ≤ b) →
      ∃ k : ℕ, ∃ ys : List ℝ,
        EndpointPairSteps a b k xs ys ∧ interiorCount a b ys ≤ 1 := by
  induction m with
  | zero =>
    intro xs hc hxs
    exact ⟨0, xs, EndpointPairSteps.done (a := a) (b := b) xs, by omega⟩
  | succ m ih =>
    intro xs hc hxs
    by_cases hsmall : interiorCount a b xs ≤ 1
    · exact ⟨0, xs, EndpointPairSteps.done (a := a) (b := b) xs, hsmall⟩
    · obtain ⟨ys, hs⟩ := (endpoint_pair_step_exists_iff a b xs).2 (by omega)
      obtain ⟨_, _, hys, _, hdrop⟩ := endpoint_pair_step_properties a b xs ys hs hxs
      have hym : interiorCount a b ys ≤ m := by omega
      obtain ⟨k, zs, hp, hz⟩ := ih ys hym hys
      exact ⟨k + 1, zs, EndpointPairSteps.more (a := a) (b := b) hs hp, hz⟩

/-- A feasible list admits a chain ending at a list with no further
interior-pair step, in at most its original interior count many steps.
No assertion about global maximizers is needed here. -/
theorem endpoint_pair_termination (a b : ℝ) (xs : List ℝ)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b) :
    ∃ k : ℕ, ∃ ys : List ℝ,
      EndpointPairSteps a b k xs ys ∧
      k ≤ interiorCount a b xs ∧
      interiorCount a b ys ≤ 1 ∧
      (¬ ∃ zs : List ℝ, EndpointPairStep a b ys zs) ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ z ∈ ys, a ≤ z ∧ z ≤ b) ∧
      (xs.map (fun z => z^2)).sum ≤ (ys.map (fun z => z^2)).sum := by
  obtain ⟨k, ys, hp, hc⟩ := terminal_path_aux a b (interiorCount a b xs) xs le_rfl hxs
  obtain ⟨hlen, hsum, hys, hsq, hbound⟩ := endpoint_pair_steps_properties a b hp hxs
  have hstop : ¬ ∃ zs : List ℝ, EndpointPairStep a b ys zs := by
    intro h
    have h' := (endpoint_pair_step_exists_iff a b ys).1 h
    omega
  exact ⟨k, ys, hp, by omega, hc, hstop, hlen, hsum, hys, hsq⟩

end
end HertlingEndpointPairTermination

#print axioms HertlingEndpointPairTermination.pairSlack_pos_of_interior
#print axioms HertlingEndpointPairTermination.pairSpreadGain_pos_of_interior
#print axioms HertlingEndpointPairTermination.interiorCount_twoOccurrences
#print axioms HertlingEndpointPairTermination.interiorCount_drop_at_endpoint
#print axioms HertlingEndpointPairTermination.endpoint_pair_step_at_occurrences
#print axioms HertlingEndpointPairTermination.endpoint_pair_step_properties
#print axioms HertlingEndpointPairTermination.endpoint_pair_step_two_occurrences
#print axioms HertlingEndpointPairTermination.endpoint_pair_step_exists_iff
#print axioms HertlingEndpointPairTermination.endpoint_pair_steps_properties
#print axioms HertlingEndpointPairTermination.endpoint_pair_steps_length_bound
#print axioms HertlingEndpointPairTermination.endpoint_pair_termination
