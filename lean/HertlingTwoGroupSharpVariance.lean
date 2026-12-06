import HertlingTwoGroupFractionalGap
import HertlingUnequalSplitEquality

/-!
# Exact maximum of the population variance for two fixed groups

Reference: J. L. Ellis, *The Maximum Variance of a Finite Sequence,
Given Its Mean, Minimum, and Maximum*, American Mathematical Monthly (2026).
DOI: 10.1080/00029890.2026.2708352.

This file combines the existing exact unequal-split residual identity
with the sharp two-group fractional deficit. All lists, means, weights,
variances and deficit definitions are the original ones. The group lengths,
sums and enclosing interval endpoints are fixed. No spectral realization
or novelty claim is made.

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace HertlingTwoGroupSharpVariance

open HertlingUnequalSplitVariance
open HertlingUnequalSplitEquality
open HertlingIntervalFractionalGap
open HertlingTwoGroupFractionalGap

noncomputable section

/-- The original ideal variance upper bound, evaluated at the fixed
lengths and sums. Its denominator is the combined sample length. -/
def fixedIdealVariance (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) : ℝ :=
  ((SL + SH) / ((nL + nH : ℕ) : ℝ) - a) *
      (b - (SL + SH) / ((nL + nH : ℕ) : ℝ)) -
    ((nL : ℝ) / ((nL + nH : ℕ) : ℝ) * (b - c) * (SL / (nL : ℝ) - a) +
      (1 - (nL : ℝ) / ((nL + nH : ℕ) : ℝ)) * (c - a) *
        (b - SH / (nH : ℝ)))

/-- The ideal bound minus the previously proved exact finite-sample deficit. -/
def twoGroupSharpVariance (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) : ℝ :=
  fixedIdealVariance a c b nL nH SL SH -
    twoGroupFractionalMinimum a c b nL nH SL SH

/-- With lengths and sums fixed, the exact residual identity says that
variance is the fixed ideal bound minus the actual endpoint deficit.
No interval assumptions are needed for this algebraic identity. -/
theorem variance_eq_fixed_ideal_sub_deficit
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH) :
    variance (lo ++ hi) = fixedIdealVariance a c b nL nH SL SH -
      averageEndpointDeficit a c b lo hi := by
  have hlo : lo ≠ [] := by
    intro hz
    have hzero : lo.length = 0 := by simp [hz]
    omega
  have hhi : hi ≠ [] := by
    intro hz
    have hzero : hi.length = 0 := by simp [hz]
    omega
  have hmL : mean lo = SL / (nL : ℝ) := by
    rw [mean, hsumL, hlenL]
  have hmH : mean hi = SH / (nH : ℝ) := by
    rw [mean, hsumH, hlenH]
  have hm : mean (lo ++ hi) = (SL + SH) / ((nL + nH : ℕ) : ℝ) := by
    rw [mean, List.sum_append, List.length_append, hsumL, hsumH, hlenL, hlenH]
  have hw : weight lo hi = (nL : ℝ) / ((nL + nH : ℕ) : ℝ) := by
    rw [weight, List.length_append, hlenL, hlenH]
  have hres := unequal_split_variance_residual lo hi a c b hlo hhi
  rw [hm, hmL, hmH, hw] at hres
  unfold fixedIdealVariance averageEndpointDeficit
  linear_combination -hres

/-- Upper bound on the variance of every admissible pair of actual lists.
The fractional deficit inequality is invoked, not reproved. -/
theorem two_group_variance_le_sharp
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b) :
    variance (lo ++ hi) ≤ twoGroupSharpVariance a c b nL nH SL SH := by
  have hgap := two_group_fractional_gap a c b nL nH SL SH lo hi
    hac hcb hnL hnH hlenL hlenH hsumL hsumH hL hH
  rw [variance_eq_fixed_ideal_sub_deficit a c b nL nH SL SH lo hi
    hnL hnH hlenL hlenH hsumL hsumH]
  unfold twoGroupSharpVariance
  exact sub_le_sub_left hgap _

/-- Explicit maximizers: the two original single-interval sharp samples.
For each group the list has the prescribed length and sum and stays in
its designated interval. Their concatenation attains the variance bound. -/
theorem two_group_sharp_variance_sample_spec
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hSLlo : (nL : ℝ) * a ≤ SL) (hSLhi : SL ≤ (nL : ℝ) * c)
    (hSHlo : (nH : ℝ) * c ≤ SH) (hSHhi : SH ≤ (nH : ℝ) * b) :
    let lo := intervalSharpSample a c nL SL
    let hi := intervalSharpSample c b nH SH
    lo.length = nL ∧ hi.length = nH ∧ lo.sum = SL ∧ hi.sum = SH ∧
      (∀ x ∈ lo, a ≤ x ∧ x ≤ c) ∧ (∀ x ∈ hi, c ≤ x ∧ x ≤ b) ∧
      variance (lo ++ hi) = twoGroupSharpVariance a c b nL nH SL SH := by
  let lo := intervalSharpSample a c nL SL
  let hi := intervalSharpSample c b nH SH
  change lo.length = nL ∧ hi.length = nH ∧ lo.sum = SL ∧ hi.sum = SH ∧
    (∀ x ∈ lo, a ≤ x ∧ x ≤ c) ∧ (∀ x ∈ hi, c ≤ x ∧ x ≤ b) ∧
    variance (lo ++ hi) = twoGroupSharpVariance a c b nL nH SL SH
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
  have hgap : averageEndpointDeficit a c b lo hi =
      twoGroupFractionalMinimum a c b nL nH SL SH := by
    unfold averageEndpointDeficit twoGroupFractionalMinimum
    rw [List.length_append, hlenL, hlenH, hgapL, hgapH]
  refine ⟨hlenL, hlenH, hsumL, hsumH, hL, hH, ?_⟩
  unfold twoGroupSharpVariance
  rw [variance_eq_fixed_ideal_sub_deficit a c b nL nH SL SH lo hi
    hnL hnH hlenL hlenH hsumL hsumH, hgap]

/-- The exact maximum, in the sense of `IsGreatest`, over the set of
population variances of all admissible pairs of actual finite lists. -/
theorem two_group_sharp_variance_isGreatest
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hSLlo : (nL : ℝ) * a ≤ SL) (hSLhi : SL ≤ (nL : ℝ) * c)
    (hSHlo : (nH : ℝ) * c ≤ SH) (hSHhi : SH ≤ (nH : ℝ) * b) :
    IsGreatest {r : ℝ | ∃ lo hi : List ℝ,
      lo.length = nL ∧ hi.length = nH ∧ lo.sum = SL ∧ hi.sum = SH ∧
      (∀ x ∈ lo, a ≤ x ∧ x ≤ c) ∧ (∀ x ∈ hi, c ≤ x ∧ x ≤ b) ∧
      variance (lo ++ hi) = r}
      (twoGroupSharpVariance a c b nL nH SL SH) := by
  constructor
  · obtain ⟨lo, hi, hlenL, hlenH, hsumL, hsumH, hL, hH, hgap⟩ :=
      two_group_fractional_gap_attained a c b nL nH SL SH
        hac hcb hnL hnH hSLlo hSLhi hSHlo hSHhi
    refine ⟨lo, hi, hlenL, hlenH, hsumL, hsumH, hL, hH, ?_⟩
    unfold twoGroupSharpVariance
    rw [variance_eq_fixed_ideal_sub_deficit a c b nL nH SL SH lo hi
      hnL hnH hlenL hlenH hsumL hsumH, hgap]
  · intro r hr
    rcases hr with ⟨lo, hi, hlenL, hlenH, hsumL, hsumH, hL, hH, heq⟩
    rw [← heq]
    exact two_group_variance_le_sharp a c b nL nH SL SH lo hi
      hac hcb hnL hnH hlenL hlenH hsumL hsumH hL hH

end
end HertlingTwoGroupSharpVariance

#print axioms HertlingTwoGroupSharpVariance.variance_eq_fixed_ideal_sub_deficit
#print axioms HertlingTwoGroupSharpVariance.two_group_variance_le_sharp
#print axioms HertlingTwoGroupSharpVariance.two_group_sharp_variance_sample_spec
#print axioms HertlingTwoGroupSharpVariance.two_group_sharp_variance_isGreatest
