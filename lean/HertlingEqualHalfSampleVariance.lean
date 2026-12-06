import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import HertlingSpectrumMergeVarianceCheck

/-!
# Variance bound for two equally sized ordered half-samples

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: mycotto/math, lean/HertlingSpectrumMergeVarianceCheck.lean,
blob 349ffd78da549fbfad952108c1425ce56a92186f.

The scalar bridge follows from the two chord bounds for the second moments.
The list theorem retains all multiplicities, uses the original mean and
populationVariance definitions, and calls the existing change-of-center
and concatenation identities. No assumption of distinct sample values.
Build the original import first.
Validation: compiled with the pinned versions above. The axioms printed
at the end are standard Lean axioms only.
-/

namespace HertlingSpectrumMergeVariance

noncomputable section

/-- Pure real bridge: L,U are the half-means and qL,qU the corresponding
second moments. The two chord inequalities are the only second-moment
hypotheses. The merged mean is (L+U)/2. -/
theorem equalHalfSample_variance_bridge (R m L U qL qU : ℝ)
    (hRL : -R ≤ L) (hLm : L ≤ m) (hmU : m ≤ U) (hUR : U ≤ R)
    (hqL : qL ≤ (m - R) * L + R * m)
    (hqU : qU ≤ (m + R) * U - R * m) :
    (qL + qU) / 2 - ((L + U) / 2) ^ 2 +
      (R - (U - L) / 2) ^ 2 ≤ R ^ 2 := by
  let c : ℝ := (L + U) / 2
  let d : ℝ := (U - L) / 2
  have hd : 0 ≤ d := by
    dsimp [d]
    linarith only [hLm, hmU]
  have hcplus : c ≤ R - d := by
    dsimp [c, d]
    linarith only [hUR]
  have hcminus : -c ≤ R - d := by
    dsimp [c, d]
    linarith only [hRL]
  have hmplus : m - c ≤ d := by
    dsimp [c, d]
    linarith only [hmU]
  have hmminus : c - m ≤ d := by
    dsimp [c, d]
    linarith only [hLm]
  -- |c| ≤ R-d and |m-c| ≤ d; prove the product bound without abs.
  have hp : c * (m - c) ≤ (R - d) * d := by
    by_cases hc : 0 ≤ c
    · calc
        c * (m - c) ≤ c * d := mul_le_mul_of_nonneg_left hmplus hc
        _ ≤ (R - d) * d := mul_le_mul_of_nonneg_right hcplus hd
    · have hnc : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
      calc
        c * (m - c) = (-c) * (c - m) := by ring
        _ ≤ (-c) * d := mul_le_mul_of_nonneg_left hmminus hnc
        _ ≤ (R - d) * d := mul_le_mul_of_nonneg_right hcminus hd
  have hq : (qL + qU) / 2 ≤ m * c + R * d := by
    dsimp [c, d]
    nlinarith only [hqL, hqU]
  change (qL + qU) / 2 - c ^ 2 + (R - d) ^ 2 ≤ R ^ 2
  nlinarith only [hp, hq]

private theorem equalHalfSample_length_pos (S : List ℝ) (hS : S ≠ []) :
    0 < (S.length : ℝ) := by
  have hn : 0 < S.length := by
    cases S with
    | nil => exact (hS rfl).elim
    | cons x xs => simp
  exact_mod_cast hn

/-- Unnormalized chord estimate on a real list, including repetitions.
The chord of x² over [a,b] is (a+b)x-ab. -/
private theorem equalHalfSample_sum_chord (S : List ℝ) (a b : ℝ)
    (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    (S.length : ℝ) * a ≤ S.sum ∧
      S.sum ≤ (S.length : ℝ) * b ∧
      centeredSqSum S 0 ≤ (a + b) * S.sum - (S.length : ℝ) * (a * b) := by
  induction S with
  | nil => simp [centeredSqSum]
  | cons x xs ih =>
    have hx := hsupp x (by simp)
    have htail := ih (fun y hy => hsupp y (List.mem_cons_of_mem x hy))
    have hprod : 0 ≤ (x - a) * (b - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    have hpoint : x ^ 2 ≤ (a + b) * x - a * b := by
      nlinarith only [hprod]
    simp only [centeredSqSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ, sub_zero] at htail ⊢
    exact ⟨by nlinarith only [hx.1, htail.1],
      by nlinarith only [hx.2, htail.2.1],
      by nlinarith only [hpoint, htail.2.2]⟩

/-- Normalize the chord and mean bounds by the positive list length.
`centeredSqSum S 0 / S.length` is the original second-moment expression. -/
private theorem equalHalfSample_mean_chord (S : List ℝ) (a b : ℝ)
    (hS : S ≠ []) (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    a ≤ mean S ∧ mean S ≤ b ∧
      centeredSqSum S 0 / (S.length : ℝ) ≤ (a + b) * mean S - a * b := by
  have hn := equalHalfSample_length_pos S hS
  obtain ⟨hl, hu, hq⟩ := equalHalfSample_sum_chord S a b hsupp
  refine ⟨?_, ?_, ?_⟩
  · unfold mean
    apply (le_div_iff₀ hn).2
    simpa only [mul_comm] using hl
  · unfold mean
    apply (div_le_iff₀ hn).2
    simpa only [mul_comm] using hu
  · apply (div_le_iff₀ hn).2
    calc
      centeredSqSum S 0 ≤ (a + b) * S.sum - (S.length : ℝ) * (a * b) := hq
      _ = ((a + b) * mean S - a * b) * (S.length : ℝ) := by
        unfold mean
        field_simp [ne_of_gt hn]

/-- Second moment equals variance plus the squared mean, by the imported
change-of-center identity rather than a new definition of variance. -/
private theorem equalHalfSample_second_moment (S : List ℝ) (hS : S ≠ []) :
    centeredSqSum S 0 / (S.length : ℝ) =
      populationVariance S + (mean S) ^ 2 := by
  have hn := equalHalfSample_length_pos S hS
  unfold populationVariance
  rw [centeredSqSum_at_mean S hS 0, sub_zero]
  field_simp [ne_of_gt hn]

/-- Full list result for two nonempty equal-size half-samples. Here
L = mean S, U = mean T, d = (U-L)/2. Both samples retain multiplicities.
R ≥ 0 and -R ≤ m ≤ R follow from the hypotheses, so need not be assumed. -/
theorem populationVariance_equalHalfSample_bound
    (S T : List ℝ) (R m : ℝ) (hS : S ≠ []) (hT : T ≠ [])
    (hlen : S.length = T.length)
    (hlower : ∀ x ∈ S, -R ≤ x ∧ x ≤ m)
    (hupper : ∀ x ∈ T, m ≤ x ∧ x ≤ R) :
    populationVariance (S ++ T) +
      (R - (mean T - mean S) / 2) ^ 2 ≤ R ^ 2 := by
  have hl := equalHalfSample_mean_chord S (-R) m hS hlower
  have hu := equalHalfSample_mean_chord T m R hT hupper
  let qL : ℝ := centeredSqSum S 0 / (S.length : ℝ)
  let qU : ℝ := centeredSqSum T 0 / (T.length : ℝ)
  have hql : qL ≤ (m - R) * mean S + R * m := by
    change centeredSqSum S 0 / (S.length : ℝ) ≤ (m - R) * mean S + R * m
    nlinarith only [hl.2.2]
  have hqu : qU ≤ (m + R) * mean T - R * m := by
    change centeredSqSum T 0 / (T.length : ℝ) ≤ (m + R) * mean T - R * m
    nlinarith only [hu.2.2]
  have hbridge := equalHalfSample_variance_bridge R m (mean S) (mean T)
    qL qU hl.1 hl.2.1 hu.1 hu.2.1 hql hqu

  have hn := equalHalfSample_length_pos S hS
  have hn2 : (S.length : ℝ) + (S.length : ℝ) ≠ 0 :=
    ne_of_gt (add_pos hn hn)
  have hw : mergeWeight S T = 1 / 2 := by
    unfold mergeWeight
    rw [← hlen]
    field_simp [hn2, ne_of_gt hn]
    ring
  have hv := populationVariance_append S T hS hT
  rw [hw] at hv
  have hqL : qL = populationVariance S + (mean S) ^ 2 :=
    equalHalfSample_second_moment S hS
  have hqU : qU = populationVariance T + (mean T) ^ 2 :=
    equalHalfSample_second_moment T hT
  have hmerged : populationVariance (S ++ T) =
      (qL + qU) / 2 - ((mean S + mean T) / 2) ^ 2 := by
    rw [hv, hqL, hqU]
    ring
  rw [hmerged]
  exact hbridge

#print axioms equalHalfSample_variance_bridge
#print axioms centeredSqSum_at_mean
#print axioms populationVariance_append
#print axioms populationVariance_equalHalfSample_bound

end
end HertlingSpectrumMergeVariance
