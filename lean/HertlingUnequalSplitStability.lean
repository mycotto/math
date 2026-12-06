import HertlingUnequalSplitEquality

/-!
# Quantitative stability for the unequal split variance gap

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The mean, population variance, weight and gapSum are the original definitions
from HertlingUnequalSplitVariance. The exact residual identity is imported
from HertlingUnequalSplitEquality. The distance to the two endpoints is
written explicitly as the minimum of the two ordinary real metric distances.
No alternative list, distribution or normalization is introduced.
-/

namespace HertlingUnequalSplitStability

open HertlingUnequalSplitVariance HertlingUnequalSplitEquality

/-- For nonnegative real numbers, the square of their minimum is bounded
by their product. -/
private theorem min_sq_le_mul_of_nonneg (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : (min u v) ^ 2 ≤ u * v := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, pow_two]
    exact mul_le_mul_of_nonneg_left huv hu
  · rw [min_eq_right hvu, pow_two]
    exact mul_le_mul_of_nonneg_right hvu hv

/-- The squared distance to the nearer endpoint of `[a,b]` is at most
its original pointwise gap `(x-a)*(b-x)`. -/
theorem endpoint_distance_sq_le_gap (a b x : ℝ)
    (ha : a ≤ x) (hb : x ≤ b) :
    (min (dist x a) (dist x b)) ^ 2 ≤ (x - a) * (b - x) := by
  have hda : dist x a = x - a := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha)]
  have hdb : dist x b = b - x := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb), neg_sub]
  rw [hda, hdb]
  exact min_sq_le_mul_of_nonneg (x - a) (b - x)
    (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)

/-- Sum the pointwise inequality over the actual list, preserving repetitions
and using the existing unnormalized `gapSum`. -/
theorem endpoint_distance_sq_sum_le_gapSum (xs : List ℝ) (a b : ℝ)
    (h : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    (xs.map (fun x => (min (dist x a) (dist x b)) ^ 2)).sum ≤
      gapSum a b xs := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    calc
      _ = (min (dist x a) (dist x b)) ^ 2 +
          (xs.map (fun y => (min (dist y a) (dist y b)) ^ 2)).sum := by
        simp only [List.map_cons, List.sum_cons]
      _ ≤ (x - a) * (b - x) + gapSum a b xs :=
        add_le_add (endpoint_distance_sq_le_gap a b x hx.1 hx.2) ht
      _ = gapSum a b (x :: xs) := by
        simp only [gapSum, List.map_cons, List.sum_cons]

/-- Quantitative stability of the original unequal split variance bound.
Its exact excess is at least the sum of squared distances to the respective
endpoint sets, divided by the actual length of the concatenated list.
No equal-size or strict endpoint separation hypothesis is required. -/
theorem unequal_split_variance_residual_ge_endpoint_distance_sq
    (lo hi : List ℝ) (a c b : ℝ)
    (hlo : lo ≠ []) (hhi : hi ≠ [])
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b) :
    ((lo.map (fun x => (min (dist x a) (dist x c)) ^ 2)).sum +
      (hi.map (fun x => (min (dist x c) (dist x b)) ^ 2)).sum) /
        ((lo ++ hi).length : ℝ) ≤
    ((mean (lo ++ hi) - a) * (b - mean (lo ++ hi)) - variance (lo ++ hi)) -
      (weight lo hi * (b - c) * (mean lo - a) +
        (1 - weight lo hi) * (c - a) * (b - mean hi)) := by
  rw [unequal_split_variance_residual lo hi a c b hlo hhi]
  exact div_le_div_of_nonneg_right
    (add_le_add (endpoint_distance_sq_sum_le_gapSum lo a c hL)
      (endpoint_distance_sq_sum_le_gapSum hi c b hH))
    (by positivity)

end HertlingUnequalSplitStability

#print axioms HertlingUnequalSplitStability.endpoint_distance_sq_le_gap
#print axioms HertlingUnequalSplitStability.endpoint_distance_sq_sum_le_gapSum
#print axioms HertlingUnequalSplitStability.unequal_split_variance_residual_ge_endpoint_distance_sq
