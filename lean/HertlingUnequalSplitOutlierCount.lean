import HertlingUnequalSplitStability

/-!
# Outlier counts for the unequal split variance gap

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Reuse the original list mean, population variance, length weight and exact
residual. Count entries whose distance to the nearer endpoint is at least
`δ`, including equality at the threshold and repeated list entries.
-/

namespace HertlingUnequalSplitOutlierCount

open HertlingUnequalSplitVariance HertlingUnequalSplitStability

/-- A finite-sum counting bound for an actual Boolean list filter. -/
private theorem filter_length_mul_le_sum {α : Type*}
    (xs : List α) (q : α → Bool) (f : α → ℝ) (k : ℝ)
    (hn : ∀ x ∈ xs, 0 ≤ f x)
    (hk : ∀ x ∈ xs, q x = true → k ≤ f x) :
    ((xs.filter q).length : ℝ) * k ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => hn y (List.mem_cons_of_mem x hy))
      (fun y hy hq => hk y (List.mem_cons_of_mem x hy) hq)
    have hx : 0 ≤ f x := hn x (by simp)
    cases hqx : q x with
    | false =>
      calc
        _ = ((xs.filter q).length : ℝ) * k := by
          simp [List.filter_cons, hqx]
        _ ≤ (xs.map f).sum := ht
        _ ≤ ((x :: xs).map f).sum := by
          simp only [List.map_cons, List.sum_cons]
          exact le_add_of_nonneg_left hx
    | true =>
      have hxk : k ≤ f x := hk x (by simp) hqx
      calc
        _ = k + ((xs.filter q).length : ℝ) * k := by
          simp [List.filter_cons, hqx, Nat.cast_add, Nat.cast_succ] <;> ring
        _ ≤ f x + (xs.map f).sum := add_le_add hxk ht
        _ = ((x :: xs).map f).sum := by
          simp only [List.map_cons, List.sum_cons]

/-- Each retained entry contributes at least `δ^2` to the squared-distance
sum. The threshold is non-strict, and the filter counts multiplicities. -/
theorem endpoint_outlier_count_mul_sq_le_sum (xs : List ℝ) (a b δ : ℝ)
    (hδ : 0 < δ) :
    ((xs.filter (fun x => decide (δ ≤ min (dist x a) (dist x b)))).length : ℝ)
        * δ ^ 2 ≤
      (xs.map (fun x => (min (dist x a) (dist x b)) ^ 2)).sum := by
  refine filter_length_mul_le_sum xs
    (fun x => decide (δ ≤ min (dist x a) (dist x b)))
    (fun x => (min (dist x a) (dist x b)) ^ 2) (δ ^ 2) ?_ ?_
  · intro x hx
    exact sq_nonneg _
  · intro x hx hqx
    have hd : δ ≤ min (dist x a) (dist x b) := of_decide_eq_true hqx
    exact pow_le_pow_left₀ hδ.le hd 2

/-- The fraction of entries at distance at least `δ` from their respective
endpoint sets is bounded by the exact original residual divided by `δ^2`.
The denominator is the length of the actual concatenated list. -/
theorem unequal_split_outlier_count_le_residual_div_sq
    (lo hi : List ℝ) (a c b δ : ℝ)
    (hlo : lo ≠ []) (hhi : hi ≠ [])
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hδ : 0 < δ) :
    (((lo.filter (fun x => decide (δ ≤ min (dist x a) (dist x c)))).length : ℝ) +
      ((hi.filter (fun x => decide (δ ≤ min (dist x c) (dist x b)))).length : ℝ)) /
        ((lo ++ hi).length : ℝ) ≤
    (((mean (lo ++ hi) - a) * (b - mean (lo ++ hi)) - variance (lo ++ hi)) -
      (weight lo hi * (b - c) * (mean lo - a) +
        (1 - weight lo hi) * (c - a) * (b - mean hi))) / δ ^ 2 := by
  have hδsq : 0 < δ ^ 2 := pow_pos hδ 2
  have hlen : 0 ≤ ((lo ++ hi).length : ℝ) := by positivity
  have hcount := add_le_add
    (endpoint_outlier_count_mul_sq_le_sum lo a c δ hδ)
    (endpoint_outlier_count_mul_sq_le_sum hi c b δ hδ)
  rw [← add_mul] at hcount
  have hnormalized := div_le_div_of_nonneg_right hcount hlen
  have hstab := unequal_split_variance_residual_ge_endpoint_distance_sq
    lo hi a c b hlo hhi hL hH
  apply (le_div_iff₀ hδsq).2
  rw [div_mul_eq_mul_div]
  exact hnormalized.trans hstab

end HertlingUnequalSplitOutlierCount

#print axioms HertlingUnequalSplitOutlierCount.endpoint_outlier_count_mul_sq_le_sum
#print axioms HertlingUnequalSplitOutlierCount.unequal_split_outlier_count_le_residual_div_sq
