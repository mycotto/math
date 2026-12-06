import HertlingIntervalFractionalGap
import HertlingUnequalSplitVariance

/-!
# Exact minimum of the endpoint deficit for two fixed groups

Reference: J. L. Ellis, *The Maximum Variance of a Finite Sequence,
Given Its Mean, Minimum, and Maximum*, American Mathematical Monthly (2026).
DOI: 10.1080/00029890.2026.2708352.

This module combines two independent instances of the existing sharp
single-interval finite-sample result. It reuses `phi`, `gapSum`, and
`intervalSharpSample`; neither the normalization nor the variance is
changed. Only fixed grouped finite real samples are considered. No
spectral conjecture or novelty claim is made.

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace HertlingTwoGroupFractionalGap

open HertlingFiniteSampleFractionalGap
open HertlingIntervalFractionalGap
open HertlingUnequalSplitVariance

noncomputable section

/-- Sharp (unnormalized) gap for one interval, a fixed length, and a fixed sum. -/
def intervalFractionalCost (a b : ℝ) (n : ℕ) (S : ℝ) : ℝ :=
  (b - a) ^ 2 * phi (Int.fract ((S - (n : ℝ) * a) / (b - a)))

/-- Average of the original endpoint gaps on the two actual lists. -/
def averageEndpointDeficit (a c b : ℝ) (lo hi : List ℝ) : ℝ :=
  (gapSum a c lo + gapSum c b hi) / ((lo ++ hi).length : ℝ)

/-- The proposed exact minimum, with the fixed total sample length. -/
def twoGroupFractionalMinimum (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) : ℝ :=
  (intervalFractionalCost a c nL SL + intervalFractionalCost c b nH SH) /
    ((nL + nH : ℕ) : ℝ)

/-- Re-express the existing single-interval bound using fixed length and sum. -/
theorem fixed_interval_fractional_cost_le_gapSum
    (a b : ℝ) (n : ℕ) (S : ℝ) (xs : List ℝ)
    (hab : a < b) (hlen : xs.length = n) (hsum : xs.sum = S)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    intervalFractionalCost a b n S ≤ gapSum a b xs := by
  have h := interval_fractional_gap a b xs hab hxs
  change (b - a) ^ 2 * phi (Int.fract (normalizeSample a b xs).sum) ≤
    gapSum a b xs at h
  rw [normalizeSample_sum, hlen, hsum] at h
  exact h

/-- Lower bound for every pair of lists with the prescribed lengths and sums. -/
theorem two_group_fractional_gap
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b) :
    twoGroupFractionalMinimum a c b nL nH SL SH ≤
      averageEndpointDeficit a c b lo hi := by
  have hlow := fixed_interval_fractional_cost_le_gapSum a c nL SL lo
    hac hlenL hsumL hL
  have hhigh := fixed_interval_fractional_cost_le_gapSum c b nH SH hi
    hcb hlenH hsumH hH
  have hNnat : 0 < nL + nH := by omega
  have hN : (0 : ℝ) < ((nL + nH : ℕ) : ℝ) := by exact_mod_cast hNnat
  unfold twoGroupFractionalMinimum averageEndpointDeficit
  rw [List.length_append, hlenL, hlenH]
  exact div_le_div_of_nonneg_right (add_le_add hlow hhigh) hN.le

/-- Attainment for every pair of feasible sums. The witnesses are the two
existing affine extremizing samples; no extra compatibility is imposed. -/
theorem two_group_fractional_gap_attained
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hSLlo : (nL : ℝ) * a ≤ SL) (hSLhi : SL ≤ (nL : ℝ) * c)
    (hSHlo : (nH : ℝ) * c ≤ SH) (hSHhi : SH ≤ (nH : ℝ) * b) :
    ∃ lo hi : List ℝ,
      lo.length = nL ∧ hi.length = nH ∧ lo.sum = SL ∧ hi.sum = SH ∧
      (∀ x ∈ lo, a ≤ x ∧ x ≤ c) ∧ (∀ x ∈ hi, c ≤ x ∧ x ≤ b) ∧
      averageEndpointDeficit a c b lo hi =
        twoGroupFractionalMinimum a c b nL nH SL SH := by
  let lo := intervalSharpSample a c nL SL
  let hi := intervalSharpSample c b nH SH
  obtain ⟨hlenL, hL, hsumL, hgapL⟩ :=
    intervalSharpSample_spec a c nL SL hac hSLlo hSLhi
  obtain ⟨hlenH, hH, hsumH, hgapH⟩ :=
    intervalSharpSample_spec c b nH SH hcb hSHlo hSHhi
  change lo.length = nL at hlenL
  change hi.length = nH at hlenH
  change lo.sum = SL at hsumL
  change hi.sum = SH at hsumH
  change gapSum a c lo = intervalFractionalCost a c nL SL at hgapL
  change gapSum c b hi = intervalFractionalCost c b nH SH at hgapH
  refine ⟨lo, hi, hlenL, hlenH, hsumL, hsumH, hL, hH, ?_⟩
  unfold averageEndpointDeficit twoGroupFractionalMinimum
  rw [List.length_append, hlenL, hlenH, hgapL, hgapH]

/-- Exact minimum over the set of average endpoint deficits realized by all
admissible pairs of actual lists. `IsLeast` asserts both membership
(attainment) and the lower-bound property. -/
theorem two_group_fractional_gap_isLeast
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hSLlo : (nL : ℝ) * a ≤ SL) (hSLhi : SL ≤ (nL : ℝ) * c)
    (hSHlo : (nH : ℝ) * c ≤ SH) (hSHhi : SH ≤ (nH : ℝ) * b) :
    IsLeast {r : ℝ | ∃ lo hi : List ℝ,
      lo.length = nL ∧ hi.length = nH ∧ lo.sum = SL ∧ hi.sum = SH ∧
      (∀ x ∈ lo, a ≤ x ∧ x ≤ c) ∧ (∀ x ∈ hi, c ≤ x ∧ x ≤ b) ∧
      averageEndpointDeficit a c b lo hi = r}
      (twoGroupFractionalMinimum a c b nL nH SL SH) := by
  constructor
  · exact two_group_fractional_gap_attained a c b nL nH SL SH
      hac hcb hnL hnH hSLlo hSLhi hSHlo hSHhi
  · intro r hr
    rcases hr with ⟨lo, hi, hlenL, hlenH, hsumL, hsumH, hL, hH, heq⟩
    rw [← heq]
    exact two_group_fractional_gap a c b nL nH SL SH lo hi
      hac hcb hnL hnH hlenL hlenH hsumL hsumH hL hH

end
end HertlingTwoGroupFractionalGap

#print axioms HertlingTwoGroupFractionalGap.fixed_interval_fractional_cost_le_gapSum
#print axioms HertlingTwoGroupFractionalGap.two_group_fractional_gap
#print axioms HertlingTwoGroupFractionalGap.two_group_fractional_gap_attained
#print axioms HertlingTwoGroupFractionalGap.two_group_fractional_gap_isLeast
