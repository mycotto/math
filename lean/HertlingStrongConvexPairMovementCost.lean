import HertlingStrongConvexEndpointGap

/-!
# Movement cost of one actual maximal endpoint-pair step

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

Use the existing `pairSlack`, `pairSpreadGain`, `twoOccurrences`, and
`EndpointPairStep` without redefining any of them. The two occurrences
can have equal values but are different positions. Only one actual step
is considered; no spectral realization or novelty claim is made.
-/

namespace HertlingStrongConvexPairMovementCost

open HertlingOptimalPairSpread
open HertlingEndpointPairTermination
open HertlingStrongConvexEndpointGap

/-- The existing pair gain dominates twice the square of the actual
maximal slack. The linear term is nonnegative in either orientation. -/
theorem pairSpreadGain_ge_two_slack_sq (a b x y : ℝ)
    (ht : 0 ≤ pairSlack a b x y) :
    2 * (pairSlack a b x y)^2 ≤ pairSpreadGain a b x y := by
  have hdiff : 0 ≤ max x y - min x y :=
    sub_nonneg.mpr ((min_le_left x y).trans (le_max_left x y))
  have hlin : 0 ≤ 2 * pairSlack a b x y * (max x y - min x y) :=
    mul_nonneg (mul_nonneg (by norm_num) ht) hdiff
  unfold pairSpreadGain
  linarith only [hlin]

/-- Apply the already established ordered pair identity in either
orientation. The common prefix, middle and suffix cancel in the actual
list sum, so there is no new formula for the pair gain. -/
theorem two_occurrences_square_gain_ge_movement_cost
    (a b x y u v : ℝ) (pre mid post : List ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (hmoves :
      (x ≤ y ∧ u = x - pairSlack a b x y ∧ v = y + pairSlack a b x y) ∨
      (y ≤ x ∧ u = x + pairSlack a b x y ∧ v = y - pairSlack a b x y)) :
    2 * (pairSlack a b x y)^2 ≤
      ((twoOccurrences pre mid post u v).map (fun z : ℝ => z^2)).sum -
      ((twoOccurrences pre mid post x y).map (fun z : ℝ => z^2)).sum := by
  have ht : 0 ≤ pairSlack a b x y :=
    (pairSlack_pos_of_interior a b x y hx hy).le
  have hg : u^2 + v^2 - (x^2 + y^2) = pairSpreadGain a b x y := by
    rcases hmoves with ⟨hxy, hu, hv⟩ | ⟨hyx, hu, hv⟩
    · rw [hu, hv]
      simpa only [pairSpreadGain, min_eq_left hxy, max_eq_right hxy] using
        (ordered_pair_spread_identity x y (pairSlack a b x y)).2
    · rw [hu, hv]
      calc
        (x + pairSlack a b x y)^2 + (y - pairSlack a b x y)^2 - (x^2 + y^2) =
            (y - pairSlack a b x y)^2 + (x + pairSlack a b x y)^2 - (y^2 + x^2) := by
          ring
        _ = 2 * pairSlack a b x y * (x - y) + 2 * (pairSlack a b x y)^2 :=
          (ordered_pair_spread_identity y x (pairSlack a b x y)).2
        _ = pairSpreadGain a b x y := by
          simp only [pairSpreadGain, min_eq_right hyx, max_eq_left hyx]
  calc
    2 * (pairSlack a b x y)^2 ≤ pairSpreadGain a b x y :=
      pairSpreadGain_ge_two_slack_sq a b x y ht
    _ = u^2 + v^2 - (x^2 + y^2) := hg.symm
    _ = ((twoOccurrences pre mid post u v).map (fun z : ℝ => z^2)).sum -
        ((twoOccurrences pre mid post x y).map (fun z : ℝ => z^2)).sum := by
      simp only [twoOccurrences, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons]
      ring

/-- The same actual movement gives the strong-convex function-sum gain
`m * t^2`. This is valid for every occurrence witness of the step,
including the case of equal selected values. -/
theorem two_occurrences_strongConvex_movement_cost
    (a b x y u v : ℝ) (pre mid post : List ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (hmoves :
      (x ≤ y ∧ u = x - pairSlack a b x y ∧ v = y + pairSlack a b x y) ∨
      (y ≤ x ∧ u = x + pairSlack a b x y ∧ v = y - pairSlack a b x y))
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2)) :
    m * (pairSlack a b x y)^2 ≤
      ((twoOccurrences pre mid post u v).map f).sum -
      ((twoOccurrences pre mid post x y).map f).sum := by
  have hs : EndpointPairStep a b (twoOccurrences pre mid post x y)
      (twoOccurrences pre mid post u v) :=
    ⟨pre, mid, post, x, y, u, v, rfl, rfl, hx, hy, hmoves⟩
  have hsq := two_occurrences_square_gain_ge_movement_cost a b x y u v
    pre mid post hx hy hmoves
  calc
    m * (pairSlack a b x y)^2 = (m / 2) * (2 * (pairSlack a b x y)^2) := by ring
    _ ≤ (m / 2) *
        (((twoOccurrences pre mid post u v).map (fun z : ℝ => z^2)).sum -
         ((twoOccurrences pre mid post x y).map (fun z : ℝ => z^2)).sum) :=
      mul_le_mul_of_nonneg_left hsq (div_nonneg hm (by norm_num))
    _ ≤ _ := endpoint_pair_step_strongConvex_gap a b f m hm _ _ hs hf

/-- Extract the actual occurrence witness of an existing step, with its
original slack `t`, not an independently chosen movement size. Both
bounds hold for that same witness. The function and modulus may be
chosen after the step has been specified. -/
theorem endpoint_pair_step_movement_cost (a b : ℝ) (xs ys : List ℝ)
    (hs : EndpointPairStep a b xs ys) :
    ∃ (pre mid post : List ℝ) (x y u v t : ℝ),
      xs = twoOccurrences pre mid post x y ∧
      ys = twoOccurrences pre mid post u v ∧
      (a < x ∧ x < b) ∧ (a < y ∧ y < b) ∧
      t = pairSlack a b x y ∧ 0 ≤ t ∧
      ((x ≤ y ∧ u = x - t ∧ v = y + t) ∨
       (y ≤ x ∧ u = x + t ∧ v = y - t)) ∧
      2 * t^2 ≤ (ys.map (fun z : ℝ => z^2)).sum -
        (xs.map (fun z : ℝ => z^2)).sum ∧
      (∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
        ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2) →
        m * t^2 ≤ (ys.map f).sum - (xs.map f).sum) := by
  obtain ⟨pre, mid, post, x, y, u, v, hxs, hys, hx, hy, hmoves⟩ := hs
  subst xs
  subst ys
  refine ⟨pre, mid, post, x, y, u, v, pairSlack a b x y,
    rfl, rfl, hx, hy, rfl, (pairSlack_pos_of_interior a b x y hx hy).le,
    hmoves, two_occurrences_square_gain_ge_movement_cost a b x y u v
      pre mid post hx hy hmoves, ?_⟩
  intro f m hm hf
  exact two_occurrences_strongConvex_movement_cost a b x y u v
    pre mid post hx hy hmoves f m hm hf

end HertlingStrongConvexPairMovementCost

#print axioms HertlingStrongConvexPairMovementCost.pairSpreadGain_ge_two_slack_sq
#print axioms HertlingStrongConvexPairMovementCost.two_occurrences_square_gain_ge_movement_cost
#print axioms HertlingStrongConvexPairMovementCost.two_occurrences_strongConvex_movement_cost
#print axioms HertlingStrongConvexPairMovementCost.endpoint_pair_step_movement_cost
