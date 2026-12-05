import Mathlib
import HertlingIntervalQuantitativeStabilityCheck

/-!
# Average distance to the nearest endpoint and the variance deficit

Base repository: mycotto/math @ 9c8692897b869f9dafa267f1ce46f8e535075a6f.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the original imports first. Uses their mean, centeredSqSum,
populationVariance, and centeredSqSum_at_mean. The interval deficit identity
in the imported stability module is private, so only the necessary local
algebra is reconstructed. No interval variance bound is reproved.
Validation: source review only; no local Lean executable. The audit commands
below have not been executed on this new module.
-/

namespace HertlingSpectrumMergeVariance

noncomputable section

/-- Pointwise distance bound, multiplied by the interval width. -/
private theorem endpointDistance_pointwise (a b x : ℝ)
    (hx : a ≤ x ∧ x ≤ b) :
    (b - a) * min (x - a) (b - x) ≤ 2 * ((x - a) * (b - x)) := by
  by_cases h : x - a ≤ b - x
  · rw [min_eq_left h]
    have hp := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h)
    nlinarith only [hp]
  · have h' : b - x ≤ x - a := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h']
    have hp := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h')
    nlinarith only [hp]

/-- Sum the pointwise inequality, retaining every list occurrence. -/
private theorem endpointDistance_sum (S : List ℝ) (a b : ℝ)
    (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    (b - a) * (S.map (fun x => min (x - a) (b - x))).sum ≤
      2 * (S.map (fun x => (x - a) * (b - x))).sum := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    have hx := hsupp x (by simp)
    have ht : ∀ y ∈ xs, a ≤ y ∧ y ≤ b :=
      fun y hy => hsupp y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (endpointDistance_pointwise a b x hx) (ih ht)

private theorem endpointDistance_length_pos (S : List ℝ) (hne : S ≠ []) :
    0 < (S.length : ℝ) := by
  have h : 0 < S.length := by
    cases S with
    | nil => exact (hne rfl).elim
    | cons x xs => simp
  exact_mod_cast h

-- The corresponding identity in the upstream stability file is private.
private theorem endpointDistance_midpoint_sum_identity (S : List ℝ) (a b : ℝ) :
    centeredSqSum S ((a + b) / 2) +
      (S.map (fun x => (x - a) * (b - x))).sum =
        (S.length : ℝ) * ((b - a) ^ 2 / 4) := by
  induction S with
  | nil => simp [centeredSqSum]
  | cons x xs ih =>
    simp only [centeredSqSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ] at ih ⊢
    calc
      _ = ((xs.map (fun y => (y - (a + b) / 2) ^ 2)).sum +
            (xs.map (fun y => (y - a) * (b - y))).sum) +
              ((x - (a + b) / 2) ^ 2 + (x - a) * (b - x)) := by ring
      _ = _ := by rw [ih]; ring

/-- Local form of the private upstream variance-gap identity, obtained from
its algebraic midpoint identity and the public change-of-center theorem. -/
private theorem endpointDistance_gap_identity (S : List ℝ) (a b : ℝ)
    (hne : S ≠ []) :
    (b - a) ^ 2 / 4 - populationVariance S =
      (mean S - (a + b) / 2) ^ 2 +
        (S.map (fun x => (x - a) * (b - x))).sum / (S.length : ℝ) := by
  have hn := endpointDistance_length_pos S hne
  have hg := endpointDistance_midpoint_sum_identity S a b
  rw [centeredSqSum_at_mean S hne] at hg
  change (b - a) ^ 2 / 4 - centeredSqSum S (mean S) / (S.length : ℝ) =
    (mean S - (a + b) / 2) ^ 2 +
      (S.map (fun x => (x - a) * (b - x))).sum / (S.length : ℝ)
  field_simp [ne_of_gt hn]
  nlinarith only [hg]

/-- For a nonempty list supported on a nondegenerate closed interval, its
average distance to the nearer endpoint is bounded by twice the population
variance deficit divided by the interval width. Repetitions count with
multiplicity. On [a,b], min(x-a,b-x) is exactly the nearer-endpoint distance. -/
theorem populationVariance_average_endpointDistance_le
    (S : List ℝ) (a b : ℝ) (hne : S ≠ []) (hab : a < b)
    (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    (S.map (fun x => min (x - a) (b - x))).sum / (S.length : ℝ) ≤
      2 * ((b - a) ^ 2 / 4 - populationVariance S) / (b - a) := by
  let N : ℝ := (S.length : ℝ)
  let F : ℝ := (S.map (fun x => (x - a) * (b - x))).sum
  let M : ℝ := (S.map (fun x => min (x - a) (b - x))).sum
  let δ : ℝ := (b - a) ^ 2 / 4 - populationVariance S
  change M / N ≤ 2 * δ / (b - a)
  have hn : 0 < N := endpointDistance_length_pos S hne
  have hw : 0 < b - a := sub_pos.mpr hab
  have hsum : (b - a) * M ≤ 2 * F := endpointDistance_sum S a b hsupp
  have hgap : δ = (mean S - (a + b) / 2) ^ 2 + F / N :=
    endpointDistance_gap_identity S a b hne
  have hF : F / N ≤ δ := by
    linarith only [hgap, sq_nonneg (mean S - (a + b) / 2)]
  apply (le_div_iff₀ hw).2
  calc
    M / N * (b - a) = ((b - a) * M) / N := by ring
    _ ≤ (2 * F) / N := div_le_div_of_nonneg_right hsum hn.le
    _ = 2 * (F / N) := by ring
    _ ≤ 2 * δ := by linarith only [hF]

#print axioms centeredSqSum_at_mean
#print axioms endpointDistance_gap_identity
#print axioms populationVariance_average_endpointDistance_le

end
end HertlingSpectrumMergeVariance
