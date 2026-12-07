import HertlingStrongConvexEndpointGap

/-!
# Normalized strong convexity gains in terms of population variance

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

Reuse the actual endpoint paths, their strong-convexity sum comparison,
and the original centered population variance and arithmetic mean.
For a function `f`, the normalized average is `mean (xs.map f)`.
The equal-positive-length transfer is separated from the empty-list case.
No new path or variance definition, spectral realization, or novelty claim.
-/

namespace HertlingStrongConvexVarianceGain

open HertlingUnequalSplitVariance (mean variance gapSum)
open HertlingOptimalPairSpread (variance_change_eq_gapSum_change)
open HertlingEndpointPairTermination
open HertlingConvexEndpointPath (endpoint_pair_steps_zero_eq)
open HertlingStrongConvexEndpointGap
open HertlingTwoGroupExtremizerRigidity (interiorCount)

/-- At endpoints zero and zero, the existing gap sum is the negative
of the actual unnormalized square sum. This is an algebraic identity;
no restriction on the entries of the list is required. -/
private theorem gapSum_zero_zero (xs : List ℝ) :
    gapSum 0 0 xs = -(xs.map (fun x : ℝ => x^2)).sum := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    change (x - 0) * (0 - x) + gapSum 0 0 xs =
      -(x^2 + (xs.map (fun z : ℝ => z^2)).sum)
    rw [ih]
    ring

/-- Equal positive length and equal sum cancel the original centering
term. Reuse the already proved variance-change identity. -/
theorem variance_gain_eq_square_sum_gain_div (xs ys : List ℝ)
    (hpos : 0 < xs.length) (hlen : ys.length = xs.length)
    (hsum : ys.sum = xs.sum) :
    variance ys - variance xs =
      ((ys.map (fun x : ℝ => x^2)).sum -
        (xs.map (fun x : ℝ => x^2)).sum) / (xs.length : ℝ) := by
  have hne : xs ≠ [] := by
    intro he
    simp [he] at hpos
  calc
    variance ys - variance xs =
        (gapSum 0 0 xs - gapSum 0 0 ys) / (xs.length : ℝ) :=
      variance_change_eq_gapSum_change 0 0 xs ys hne hlen hsum
    _ = _ := by
      rw [gapSum_zero_zero xs, gapSum_zero_zero ys]
      ring

/-- Transfer an unnormalized strong-convexity sum inequality into the
normalized inequality for the actual centered population variance.
The denominator is positive; both means use their original definitions. -/
theorem normalized_gain_of_sum_gain (f : ℝ → ℝ) (m : ℝ)
    (xs ys : List ℝ) (hpos : 0 < xs.length)
    (hlen : ys.length = xs.length) (hsum : ys.sum = xs.sum)
    (hg : (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
        (xs.map (fun x : ℝ => x^2)).sum) ≤
      (ys.map f).sum - (xs.map f).sum) :
    (m / 2) * (variance ys - variance xs) ≤
      mean (ys.map f) - mean (xs.map f) := by
  have hN : 0 < (xs.length : ℝ) := by exact_mod_cast hpos
  calc
    (m / 2) * (variance ys - variance xs) =
        ((m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
          (xs.map (fun x : ℝ => x^2)).sum)) / (xs.length : ℝ) := by
      rw [variance_gain_eq_square_sum_gain_div xs ys hpos hlen hsum]
      ring
    _ ≤ ((ys.map f).sum - (xs.map f).sum) / (xs.length : ℝ) :=
      (div_le_div_iff_of_pos_right hN).2 hg
    _ = mean (ys.map f) - mean (xs.map f) := by
      simp only [mean, List.length_map, hlen, sub_div]

/-- The normalized quantitative inequality for the existing one-step
relation, with a genuinely positive sample length. -/
theorem endpoint_pair_step_strongConvex_variance_gain (a b : ℝ)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m) (xs ys : List ℝ)
    (hs : EndpointPairStep a b xs ys)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) (hpos : 0 < xs.length)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2)) :
    (m / 2) * (variance ys - variance xs) ≤
      mean (ys.map f) - mean (xs.map f) := by
  obtain ⟨hlen, hsum, _, _, _⟩ := endpoint_pair_step_properties a b xs ys hs hxs
  exact normalized_gain_of_sum_gain f m xs ys hpos hlen hsum
    (endpoint_pair_step_strongConvex_gap a b f m hm xs ys hs hf)

/-- The empty list has zero variance and zero mapped mean in the
original totalized definitions. These are not averages of a positive
sample, so the positive-denominator argument is not used here. -/
theorem empty_variance_and_mapped_mean (f : ℝ → ℝ) :
    variance ([] : List ℝ) = 0 ∧ mean (([] : List ℝ).map f) = 0 := by
  simp [variance, mean]

/-- An actual endpoint path from an empty list has zero steps and
ends at the same empty list. Reuse the original path length bound. -/
theorem endpoint_pair_steps_empty (a b : ℝ) {k : ℕ} {ys : List ℝ}
    (hp : EndpointPairSteps a b k ([] : List ℝ) ys) :
    k = 0 ∧ ys = [] := by
  have hbound : k ≤ interiorCount a b ([] : List ℝ) :=
    endpoint_pair_steps_length_bound a b hp (by simp)
  have hk : k = 0 := by simpa [interiorCount] using hbound
  subst k
  exact ⟨rfl, endpoint_pair_steps_zero_eq a b hp⟩

/-- For any actual feasible endpoint path with positive sample length,
normalize the established strong-convexity sum comparison. -/
theorem endpoint_pair_steps_strongConvex_variance_gain_of_pos (a b : ℝ)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m) {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) (hpos : 0 < xs.length)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2)) :
    (m / 2) * (variance ys - variance xs) ≤
      mean (ys.map f) - mean (xs.map f) := by
  obtain ⟨hlen, hsum, _, _, _⟩ := endpoint_pair_steps_properties a b hp hxs
  exact normalized_gain_of_sum_gain f m xs ys hpos hlen hsum
    (endpoint_pair_steps_strongConvex_gap a b f m hm hp hf)

/-- Include the empty path explicitly, using zero gain rather than
canceling a zero denominator. -/
theorem endpoint_pair_steps_strongConvex_variance_gain (a b : ℝ)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m) {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2)) :
    (m / 2) * (variance ys - variance xs) ≤
      mean (ys.map f) - mean (xs.map f) := by
  by_cases he : xs = []
  · subst xs
    have hy := (endpoint_pair_steps_empty a b hp).2
    rw [hy]
    simp
  · have hpos : 0 < xs.length := by
      by_contra hn
      exact he (List.eq_nil_of_length_eq_zero (by omega))
    exact endpoint_pair_steps_strongConvex_variance_gain_of_pos a b f m hm hp hxs hpos hf

/-- Apply the normalized bound directly to the original terminal path.
The same terminal witness works for all admissible functions and moduli.
For an empty input we explicitly retain the zero-step, empty-output case. -/
theorem strongConvex_endpoint_variance_path (a b : ℝ) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    ∃ k : ℕ, ∃ ys : List ℝ,
      EndpointPairSteps a b k xs ys ∧
      k ≤ interiorCount a b xs ∧
      interiorCount a b ys ≤ 1 ∧
      (¬ ∃ zs : List ℝ, EndpointPairStep a b ys zs) ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ x ∈ ys, a ≤ x ∧ x ≤ b) ∧
      (xs = [] → k = 0 ∧ ys = []) ∧
      (∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
        ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2) →
        (m / 2) * (variance ys - variance xs) ≤
          mean (ys.map f) - mean (xs.map f)) := by
  obtain ⟨k, ys, hp, hk, hc, hstop, hlen, hsum, hys, _⟩ :=
    endpoint_pair_termination a b xs hxs
  refine ⟨k, ys, hp, hk, hc, hstop, hlen, hsum, hys, ?_, ?_⟩
  · intro he
    subst xs
    exact endpoint_pair_steps_empty a b hp
  · intro f m hm hf
    exact endpoint_pair_steps_strongConvex_variance_gain a b f m hm hp hxs hf

end HertlingStrongConvexVarianceGain

#print axioms HertlingStrongConvexVarianceGain.variance_gain_eq_square_sum_gain_div
#print axioms HertlingStrongConvexVarianceGain.normalized_gain_of_sum_gain
#print axioms HertlingStrongConvexVarianceGain.endpoint_pair_step_strongConvex_variance_gain
#print axioms HertlingStrongConvexVarianceGain.empty_variance_and_mapped_mean
#print axioms HertlingStrongConvexVarianceGain.endpoint_pair_steps_empty
#print axioms HertlingStrongConvexVarianceGain.endpoint_pair_steps_strongConvex_variance_gain_of_pos
#print axioms HertlingStrongConvexVarianceGain.endpoint_pair_steps_strongConvex_variance_gain
#print axioms HertlingStrongConvexVarianceGain.strongConvex_endpoint_variance_path
