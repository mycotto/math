import Mathlib
import HertlingIntervalEqualityCheck

/-!
# Quantitative stability for interval population variance

Requested toolchain: Lean 4.33.1
Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

INTEGRATION CANDIDATE, NOT COMPILED.
The preceding project module and its exact gap-identity declaration were not
retrievable. The sole project-specific proof lookup is `stability_gap`.
It must resolve to the existing gap identity (possibly after rewriting).
No definition of the existing population variance or mean is introduced.
The mean is written as its standard list formula `S.sum / S.length`;
check its definitional agreement with the imported mean in the original
project. No equality classification is proved here.
-/

noncomputable section
namespace HertlingSpectrumMergeVariance
set_option autoImplicit false

private theorem stability_length_pos (S : List ℝ) (hne : S ≠ []) :
    0 < (S.length : ℝ) := by
  have h : 0 < S.length := by
    cases S with
    | nil => exact (hne rfl).elim
    | cons x T => simp
  exact_mod_cast h

private theorem stability_defect_sum_nonneg (S : List ℝ) (a b : ℝ)
    (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    0 ≤ (S.map (fun x => (x - a) * (b - x))).sum := by
  induction S with
  | nil => simp
  | cons x T ih =>
    have hx : a ≤ x ∧ x ≤ b := hsupp x (by simp)
    have ht : ∀ y ∈ T, a ≤ y ∧ y ≤ b := by
      intro y hy
      exact hsupp y (List.mem_cons_of_mem x hy)
    simpa only [List.map_cons, List.sum_cons] using
      add_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
        (ih ht)

/-- Each interior occurrence contributes at least eta*(b-a-eta).
    Induction is on the actual list, not on its set of distinct values. -/
private theorem stability_count_mul_le_sum (S : List ℝ) (a b η : ℝ)
    (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    ((S.filter (fun x => decide (a + η ≤ x ∧ x ≤ b - η))).length : ℝ) *
        (η * (b - a - η)) ≤
      (S.map (fun x => (x - a) * (b - x))).sum := by
  classical
  induction S with
  | nil => simp
  | cons x T ih =>
    have hx : a ≤ x ∧ x ≤ b := hsupp x (by simp)
    have ht : ∀ y ∈ T, a ≤ y ∧ y ≤ b := by
      intro y hy
      exact hsupp y (List.mem_cons_of_mem x hy)
    have htail := ih ht
    by_cases hm : a + η ≤ x ∧ x ≤ b - η
    · have hprod : 0 ≤ (x - a - η) * (b - η - x) := by
        apply mul_nonneg <;> linarith only [hm.1, hm.2]
      have hpoint : η * (b - a - η) ≤ (x - a) * (b - x) := by
        nlinarith only [hprod]
      have hcount :
          (((x :: T).filter
              (fun y => decide (a + η ≤ y ∧ y ≤ b - η))).length : ℝ) =
            ((T.filter (fun y => decide (a + η ≤ y ∧ y ≤ b - η))).length : ℝ) + 1 := by
        simp [List.filter, hm, Nat.cast_add, Nat.cast_succ]
      rw [hcount, List.map_cons, List.sum_cons, add_mul, one_mul]
      calc
        _ = η * (b - a - η) +
            ((T.filter (fun y => decide (a + η ≤ y ∧ y ≤ b - η))).length : ℝ) *
              (η * (b - a - η)) := add_comm _ _
        _ ≤ _ := add_le_add hpoint htail
    · have hpoint : 0 ≤ (x - a) * (b - x) :=
        mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
      have hcount :
          (((x :: T).filter
              (fun y => decide (a + η ≤ y ∧ y ≤ b - η))).length : ℝ) =
            ((T.filter (fun y => decide (a + η ≤ y ∧ y ≤ b - η))).length : ℝ) := by
        simp [List.filter, hm]
      rw [hcount, List.map_cons, List.sum_cons]
      calc
        _ ≤ (T.map (fun y => (y - a) * (b - y))).sum := htail
        _ ≤ _ := by linarith only [hpoint]


private theorem interval_midpoint_sum_gap (S : List ℝ) (a b : ℝ) :
    centeredSqSum S ((a + b) / 2) +
      (S.map (fun x => (x - a) * (b - x))).sum =
      (S.length : ℝ) * ((b - a)^2 / 4) := by
  induction S with
  | nil => simp [centeredSqSum]
  | cons x xs ih =>
    simp only [centeredSqSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ] at ih ⊢
    calc
      _ = ((xs.map (fun y => (y - (a+b)/2)^2)).sum +
            (xs.map (fun y => (y - a) * (b - y))).sum) +
              ((x - (a+b)/2)^2 + (x - a) * (b - x)) := by ring
      _ = _ := by rw [ih]; ring

private theorem stability_gap (S : List ℝ) (a b : ℝ)
    (hne : S ≠ []) (_hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    (b - a)^2 / 4 - populationVariance S =
      (S.sum / (S.length : ℝ) - (a + b) / 2)^2 +
        (S.map (fun x => (x - a) * (b - x))).sum / (S.length : ℝ) := by
  have hn := stability_length_pos S hne
  have hg := interval_midpoint_sum_gap S a b
  rw [centeredSqSum_at_mean S hne] at hg
  change (b-a)^2/4 - centeredSqSum S (mean S) / (S.length : ℝ) =
    (mean S - (a+b)/2)^2 +
      (S.map (fun x => (x-a)*(b-x))).sum / (S.length : ℝ)
  field_simp [ne_of_gt hn]
  nlinarith only [hg]

/-- Mean displacement is bounded by the square root of the variance deficit.
    Includes the degenerate interval a = b. -/
theorem populationVariance_mean_midpoint_stability
    (S : List ℝ) (a b : ℝ) (hne : S ≠ [])
    (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    |S.sum / (S.length : ℝ) - (a + b) / 2| ≤
      Real.sqrt ((b - a)^2 / 4 - populationVariance S) := by
  let δ : ℝ := (b - a)^2 / 4 - populationVariance S
  let d : ℝ := S.sum / (S.length : ℝ) - (a + b) / 2
  change |d| ≤ Real.sqrt δ
  have hn := stability_length_pos S hne
  have hgap : δ = d^2 +
      (S.map (fun x => (x - a) * (b - x))).sum / (S.length : ℝ) :=
    stability_gap S a b hne hsupp
  have hsum := div_nonneg (stability_defect_sum_nonneg S a b hsupp) hn.le
  have hsq : d^2 ≤ δ := by linarith only [hgap, hsum]
  have hδ : 0 ≤ δ := (sq_nonneg d).trans hsq
  have hsqrt := Real.sq_sqrt hδ
  have habs : |d|^2 = d^2 := by
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd]
    · rw [abs_of_neg (lt_of_not_ge hd)]
      ring
  by_contra! hbad
  have hpos : 0 < |d| - Real.sqrt δ := sub_pos.mpr hbad
  have hplus : 0 < |d| + Real.sqrt δ := by
    linarith only [hbad, Real.sqrt_nonneg δ]
  have hprod := mul_pos hpos hplus
  nlinarith only [hprod, habs, hsqrt, hsq]

/-- The fraction of entries in the closed eta-interior is at most the
    variance deficit divided by eta*(b-a-eta). List.filter retains every
    occurrence, including repeated values. -/
theorem populationVariance_interior_fraction_stability
    (S : List ℝ) (a b η : ℝ) (hne : S ≠ [])
    (hsupp : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (hη : 0 < η) (hηmax : η ≤ (b - a) / 2) :
    ((S.filter (fun x => decide (a + η ≤ x ∧ x ≤ b - η))).length : ℝ) /
      (S.length : ℝ) ≤
        ((b - a)^2 / 4 - populationVariance S) / (η * (b - a - η)) := by
  let n : ℝ := (S.length : ℝ)
  let m : ℝ := ((S.filter (fun x => decide (a + η ≤ x ∧ x ≤ b - η))).length : ℝ)
  let c : ℝ := η * (b - a - η)
  let δ : ℝ := (b - a)^2 / 4 - populationVariance S
  let d : ℝ := S.sum / n - (a + b) / 2
  let F : ℝ := (S.map (fun x => (x - a) * (b - x))).sum
  change m / n ≤ δ / c
  have hn : 0 < n := stability_length_pos S hne
  have hc : 0 < c := mul_pos hη (by linarith only [hη, hηmax])
  have hgap : δ = d^2 + F / n := stability_gap S a b hne hsupp
  have hcount : m * c ≤ F := stability_count_mul_le_sum S a b η hsupp
  have hF : F / n ≤ δ := by linarith only [hgap, sq_nonneg d]
  apply (le_div_iff₀ hc).2
  calc
    m / n * c = (m * c) / n := by ring
    _ ≤ F / n := div_le_div_of_nonneg_right hcount hn.le
    _ ≤ δ := hF

#print axioms stability_gap
#print axioms populationVariance_mean_midpoint_stability
#print axioms populationVariance_interior_fraction_stability

end HertlingSpectrumMergeVariance
end
