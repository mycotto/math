import HertlingUnequalSplitVariance

/-!
# Equality in the unequal split variance bound

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This module uses the exact `mean`, `variance`, `weight`, and `gapSum`
definitions of `HertlingUnequalSplitVariance`. It introduces no alternative
normalization or probability distribution.
-/

namespace HertlingUnequalSplitEquality

open HertlingUnequalSplitVariance

noncomputable section

private theorem length_pos_real (xs : List ℝ) (hne : xs ≠ []) :
    0 < (xs.length : ℝ) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    positivity

private theorem append_ne_nil_of_left (lo hi : List ℝ) (hlo : lo ≠ []) :
    lo ++ hi ≠ [] := by
  cases lo with
  | nil => exact (hlo rfl).elim
  | cons x xs => simp

private theorem mean_times_length (xs : List ℝ) (hne : xs ≠ []) :
    mean xs * (xs.length : ℝ) = xs.sum := by
  unfold mean
  exact div_mul_cancel₀ _ (ne_of_gt (length_pos_real xs hne))

/-- Exact pointwise residual identity, summed over the lower list. -/
private theorem lower_residual_sum (xs : List ℝ) (a c b : ℝ) :
    gapSum a b xs = (b - c) * (xs.sum - (xs.length : ℝ) * a) + gapSum a c xs := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    simp only [gapSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    simp only [gapSum] at ih
    linear_combination ih

/-- Exact pointwise residual identity, summed over the upper list. -/
private theorem upper_residual_sum (xs : List ℝ) (a c b : ℝ) :
    gapSum a b xs = (c - a) * ((xs.length : ℝ) * b - xs.sum) + gapSum c b xs := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    simp only [gapSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    simp only [gapSum] at ih
    linear_combination ih

/-- For a real list contained in `[u,v]`, the sum of the nonnegative
pointwise gaps vanishes exactly when every entry lies at an endpoint.
This also handles empty lists and degenerate intervals. -/
private theorem gapSum_nonneg_zero_iff (xs : List ℝ) (u v : ℝ)
    (h : ∀ x ∈ xs, u ≤ x ∧ x ≤ v) :
    0 ≤ gapSum u v xs ∧
      (gapSum u v xs = 0 ↔ ∀ x ∈ xs, x = u ∨ x = v) := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hxnn : 0 ≤ (x - u) * (v - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    have hsplit : gapSum u v (x :: xs) = (x - u) * (v - x) + gapSum u v xs := by
      simp only [gapSum, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      exact add_nonneg hxnn ht.1
    · constructor
      · intro hz
        rw [hsplit] at hz
        have hxz : (x - u) * (v - x) = 0 := by
          apply le_antisymm _ hxnn
          calc
            (x - u) * (v - x) ≤ (x - u) * (v - x) + gapSum u v xs :=
              le_add_of_nonneg_right ht.1
            _ = 0 := hz
        have htz : gapSum u v xs = 0 := by
          rw [hxz, zero_add] at hz
          exact hz
        have hxe : x = u ∨ x = v := by
          rcases mul_eq_zero.mp hxz with hu | hv
          · exact Or.inl (sub_eq_zero.mp hu)
          · exact Or.inr (sub_eq_zero.mp hv).symm
        intro y hy
        rcases List.mem_cons.mp hy with hxy | hy'
        · subst y
          exact hxe
        · exact (ht.2.mp htz) y hy'
      · intro he
        have hxe : x = u ∨ x = v := he x (by simp)
        have htz : gapSum u v xs = 0 :=
          ht.2.mpr (fun y hy => he y (List.mem_cons_of_mem x hy))
        have hxz : (x - u) * (v - x) = 0 := by
          rcases hxe with hu | hv
          · simp [hu]
          · simp [hv]
        rw [hsplit, hxz, htz, add_zero]

/-- Exact excess over the bound in `unequal_split_variance_gap`.
The only assumptions are the same positive list lengths. The residuals
are precisely the original pointwise interval gaps on each group. -/
theorem unequal_split_variance_residual (lo hi : List ℝ) (a c b : ℝ)
    (hlo : lo ≠ []) (hhi : hi ≠ []) :
    ((mean (lo ++ hi) - a) * (b - mean (lo ++ hi)) - variance (lo ++ hi)) -
      (weight lo hi * (b - c) * (mean lo - a) +
        (1 - weight lo hi) * (c - a) * (b - mean hi)) =
      (gapSum a c lo + gapSum c b hi) / ((lo ++ hi).length : ℝ) := by
  have hne := append_ne_nil_of_left lo hi hlo
  have hNpos := length_pos_real (lo ++ hi) hne
  have hN : ((lo ++ hi).length : ℝ) ≠ 0 := ne_of_gt hNpos
  have hlen : ((lo ++ hi).length : ℝ) = (lo.length : ℝ) + (hi.length : ℝ) := by
    simp only [List.length_append, Nat.cast_add]
  have hmL := mean_times_length lo hlo
  have hmH := mean_times_length hi hhi
  have hLs : gapSum a b lo =
      (lo.length : ℝ) * (b - c) * (mean lo - a) + gapSum a c lo := by
    calc
      _ = (b - c) * (lo.sum - (lo.length : ℝ) * a) + gapSum a c lo :=
        lower_residual_sum lo a c b
      _ = (b - c) * (mean lo * (lo.length : ℝ) - (lo.length : ℝ) * a) + gapSum a c lo := by
        rw [hmL]
      _ = _ := by ring
  have hHs : gapSum a b hi =
      (hi.length : ℝ) * (c - a) * (b - mean hi) + gapSum c b hi := by
    calc
      _ = (c - a) * ((hi.length : ℝ) * b - hi.sum) + gapSum c b hi :=
        upper_residual_sum hi a c b
      _ = (c - a) * ((hi.length : ℝ) * b - mean hi * (hi.length : ℝ)) + gapSum c b hi := by
        rw [hmH]
      _ = _ := by ring
  have hsum : gapSum a b (lo ++ hi) =
      (lo.length : ℝ) * (b - c) * (mean lo - a) +
      (hi.length : ℝ) * (c - a) * (b - mean hi) +
      (gapSum a c lo + gapSum c b hi) := by
    calc
      _ = gapSum a b lo + gapSum a b hi := by
        simp only [gapSum, List.map_append, List.sum_append]
      _ = _ := by rw [hLs, hHs]; ring
  have hw : 1 - weight lo hi = (hi.length : ℝ) / ((lo ++ hi).length : ℝ) := by
    unfold weight
    apply (eq_div_iff hN).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hN, hlen]
    ring
  rw [variance_gap_eq_mean_pointwise (lo ++ hi) a b hne, hw, hsum]
  unfold weight
  field_simp [hN] <;> ring

/-- Equality holds in the original unequal split variance bound if and
only if every lower entry is `a` or `c` and every upper entry is `c` or `b`.
The two lists may have different lengths, and endpoints may coincide. -/
theorem unequal_split_variance_gap_eq_iff (lo hi : List ℝ) (a c b : ℝ)
    (hlo : lo ≠ []) (hhi : hi ≠ [])
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b) :
    ((mean (lo ++ hi) - a) * (b - mean (lo ++ hi)) - variance (lo ++ hi) =
      weight lo hi * (b - c) * (mean lo - a) +
        (1 - weight lo hi) * (c - a) * (b - mean hi)) ↔
      (∀ x ∈ lo, x = a ∨ x = c) ∧ (∀ x ∈ hi, x = c ∨ x = b) := by
  have hN : ((lo ++ hi).length : ℝ) ≠ 0 :=
    ne_of_gt (length_pos_real (lo ++ hi) (append_ne_nil_of_left lo hi hlo))
  have hres := unequal_split_variance_residual lo hi a c b hlo hhi
  have hl := gapSum_nonneg_zero_iff lo a c hL
  have hh := gapSum_nonneg_zero_iff hi c b hH
  constructor
  · intro he
    have hz : (gapSum a c lo + gapSum c b hi) / ((lo ++ hi).length : ℝ) = 0 := by
      rw [← hres, he, sub_self]
    have hs : gapSum a c lo + gapSum c b hi = 0 := by
      have h := (div_eq_iff hN).1 hz
      simpa only [zero_mul] using h
    have hzl : gapSum a c lo = 0 := by
      apply le_antisymm _ hl.1
      calc
        gapSum a c lo ≤ gapSum a c lo + gapSum c b hi := le_add_of_nonneg_right hh.1
        _ = 0 := hs
    have hzh : gapSum c b hi = 0 := by
      rw [hzl, zero_add] at hs
      exact hs
    exact ⟨hl.2.mp hzl, hh.2.mp hzh⟩
  · rintro ⟨heL, heH⟩
    have hzl := hl.2.mpr heL
    have hzh := hh.2.mpr heH
    rw [hzl, hzh] at hres
    simp only [add_zero, zero_div] at hres
    exact sub_eq_zero.mp hres

end
end HertlingUnequalSplitEquality

#print axioms HertlingUnequalSplitEquality.unequal_split_variance_residual
#print axioms HertlingUnequalSplitEquality.unequal_split_variance_gap_eq_iff
