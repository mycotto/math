import Mathlib

/-!
# Unequal split variance gap for real lists

Target environment:
* Lean 4.33.1
* Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

All averages are population averages (division by the actual list length).
Only nonemptiness and the two interval membership conditions are required.
-/

namespace HertlingUnequalSplitVariance

noncomputable section

/-- The arithmetic mean of a list, with its actual length as denominator. -/
def mean (xs : List ℝ) : ℝ := xs.sum / (xs.length : ℝ)

/-- Population variance, centered at the mean of the same list. -/
def variance (xs : List ℝ) : ℝ :=
  (xs.map (fun x => (x - mean xs) ^ 2)).sum / (xs.length : ℝ)

/-- The mass of the lower group in the concatenated list. -/
def weight (lo hi : List ℝ) : ℝ :=
  (lo.length : ℝ) / ((lo ++ hi).length : ℝ)

/-- The unnormalized sum of the pointwise interval gaps. -/
def gapSum (a b : ℝ) (xs : List ℝ) : ℝ :=
  (xs.map (fun x => (x - a) * (b - x))).sum

private theorem length_real_pos (xs : List ℝ) (hne : xs ≠ []) :
    0 < (xs.length : ℝ) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    positivity

private theorem mean_mul_length (xs : List ℝ) (h : 0 < (xs.length : ℝ)) :
    mean xs * (xs.length : ℝ) = xs.sum := by
  unfold mean
  exact div_mul_cancel₀ _ (ne_of_gt h)

/-- Sum the pointwise identity
`(x-a)*(b-x) + (x-m)^2 = (a+b-2*m)*x + (m^2-a*b)`.
The centering value `m` is fixed while taking the sum. -/
private theorem sum_gap_add_squares (xs : List ℝ) (a b m : ℝ) :
    gapSum a b xs + (xs.map (fun x => (x - m) ^ 2)).sum =
      (a + b - 2 * m) * xs.sum + (xs.length : ℝ) * (m ^ 2 - a * b) := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    simp only [gapSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    simp only [gapSum] at ih
    linear_combination ih

/-- Exact identity: the variance gap is the mean of `(x-a)*(b-x)`.
No interval hypothesis is needed for this identity. -/
theorem variance_gap_eq_mean_pointwise (xs : List ℝ) (a b : ℝ)
    (hne : xs ≠ []) :
    (mean xs - a) * (b - mean xs) - variance xs =
      gapSum a b xs / (xs.length : ℝ) := by
  have hlen := length_real_pos xs hne
  have hm := mean_mul_length xs hlen
  have hsum :
      gapSum a b xs + (xs.map (fun x => (x - mean xs) ^ 2)).sum =
        (xs.length : ℝ) * ((mean xs - a) * (b - mean xs)) := by
    calc
      _ = (a + b - 2 * mean xs) * xs.sum +
          (xs.length : ℝ) * ((mean xs) ^ 2 - a * b) :=
        sum_gap_add_squares xs a b (mean xs)
      _ = (a + b - 2 * mean xs) * (mean xs * (xs.length : ℝ)) +
          (xs.length : ℝ) * ((mean xs) ^ 2 - a * b) := by rw [hm]
      _ = _ := by ring
  unfold variance
  apply (eq_div_iff (ne_of_gt hlen)).2
  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hlen)]
  linear_combination -hsum

/-- Pointwise lower-group inequality, from `(x-a)*(c-x) ≥ 0`. -/
private theorem lower_pointwise (a c b x : ℝ) (ha : a ≤ x) (hc : x ≤ c) :
    (b - c) * (x - a) ≤ (x - a) * (b - x) := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)
  nlinarith only [h]

/-- Pointwise upper-group inequality, from `(x-c)*(b-x) ≥ 0`. -/
private theorem upper_pointwise (a c b x : ℝ) (hc : c ≤ x) (hb : x ≤ b) :
    (c - a) * (b - x) ≤ (x - a) * (b - x) := by
  have h := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hb)
  nlinarith only [h]

/-- Sum the pointwise lower-group inequality over the actual list. -/
private theorem lower_gap_sum (xs : List ℝ) (a c b : ℝ)
    (h : ∀ x ∈ xs, a ≤ x ∧ x ≤ c) :
    (b - c) * (xs.sum - (xs.length : ℝ) * a) ≤ gapSum a b xs := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    calc
      _ = (b - c) * (x - a) +
          (b - c) * (xs.sum - (xs.length : ℝ) * a) := by
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        ring
      _ ≤ (x - a) * (b - x) + gapSum a b xs :=
        add_le_add (lower_pointwise a c b x hx.1 hx.2) ht
      _ = _ := by simp only [gapSum, List.map_cons, List.sum_cons]

/-- Sum the pointwise upper-group inequality over the actual list. -/
private theorem upper_gap_sum (xs : List ℝ) (a c b : ℝ)
    (h : ∀ x ∈ xs, c ≤ x ∧ x ≤ b) :
    (c - a) * ((xs.length : ℝ) * b - xs.sum) ≤ gapSum a b xs := by
  induction xs with
  | nil => simp [gapSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    calc
      _ = (c - a) * (b - x) +
          (c - a) * ((xs.length : ℝ) * b - xs.sum) := by
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        ring
      _ ≤ (x - a) * (b - x) + gapSum a b xs :=
        add_le_add (upper_pointwise a c b x hx.1 hx.2) ht
      _ = _ := by simp only [gapSum, List.map_cons, List.sum_cons]

/-- Unequal split variance bound, with population normalization.

The lower and upper lists can have arbitrary, different positive lengths.
The weights are their actual relative lengths. No spectral assumptions occur.
-/
theorem unequal_split_variance_gap (lo hi : List ℝ) (a c b : ℝ)
    (hlo : lo ≠ []) (hhi : hi ≠ [])
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b) :
    (mean (lo ++ hi) - a) * (b - mean (lo ++ hi)) - variance (lo ++ hi) ≥
      weight lo hi * (b - c) * (mean lo - a) +
        (1 - weight lo hi) * (c - a) * (b - mean hi) := by
  have hLpos := length_real_pos lo hlo
  have hHpos := length_real_pos hi hhi
  have hne : lo ++ hi ≠ [] := by
    cases lo with
    | nil => exact (hlo rfl).elim
    | cons x xs => simp
  have hNpos := length_real_pos (lo ++ hi) hne
  have hlen : ((lo ++ hi).length : ℝ) = (lo.length : ℝ) + (hi.length : ℝ) := by
    simp only [List.length_append, Nat.cast_add]
  have hmL := mean_mul_length lo hLpos
  have hmH := mean_mul_length hi hHpos
  have hLsum : (lo.length : ℝ) * (b - c) * (mean lo - a) ≤ gapSum a b lo := by
    calc
      _ = (b - c) * (mean lo * (lo.length : ℝ) - (lo.length : ℝ) * a) := by ring
      _ = (b - c) * (lo.sum - (lo.length : ℝ) * a) := by rw [hmL]
      _ ≤ _ := lower_gap_sum lo a c b hL
  have hHsum : (hi.length : ℝ) * (c - a) * (b - mean hi) ≤ gapSum a b hi := by
    calc
      _ = (c - a) * ((hi.length : ℝ) * b - mean hi * (hi.length : ℝ)) := by ring
      _ = (c - a) * ((hi.length : ℝ) * b - hi.sum) := by rw [hmH]
      _ ≤ _ := upper_gap_sum hi a c b hH
  have hsum :
      (lo.length : ℝ) * (b - c) * (mean lo - a) +
        (hi.length : ℝ) * (c - a) * (b - mean hi) ≤ gapSum a b (lo ++ hi) := by
    calc
      _ ≤ gapSum a b lo + gapSum a b hi := add_le_add hLsum hHsum
      _ = _ := by simp only [gapSum, List.map_append, List.sum_append]
  have hweight : 1 - weight lo hi = (hi.length : ℝ) / ((lo ++ hi).length : ℝ) := by
    unfold weight
    apply (eq_div_iff (ne_of_gt hNpos)).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hNpos), hlen]
    ring
  rw [variance_gap_eq_mean_pointwise (lo ++ hi) a b hne, hweight]
  unfold weight
  calc
    _ = ((lo.length : ℝ) * (b - c) * (mean lo - a) +
          (hi.length : ℝ) * (c - a) * (b - mean hi)) / ((lo ++ hi).length : ℝ) := by
      field_simp [ne_of_gt hNpos] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hsum hNpos.le

end

end HertlingUnequalSplitVariance

#print axioms HertlingUnequalSplitVariance.variance_gap_eq_mean_pointwise
#print axioms HertlingUnequalSplitVariance.unequal_split_variance_gap
