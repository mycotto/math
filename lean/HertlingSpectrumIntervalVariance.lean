import HertlingSpectrumMergeVarianceCheck
import Mathlib.Tactic.Linarith

/-!
# Interval bound for the population variance of a real spectrum

Target environment: Lean 4.33.1, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

This is the general Popoviciu bound, not the Hertling variance conjecture.
The existing centeredSqSum_at_mean identity is used directly.
Compilation status: not run; the imported module was not accessible here.
-/

namespace HertlingSpectrumMergeVariance

private theorem midpoint_map_sq_sum_le (S : List ℝ) (a b : ℝ)
    (h : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    (S.map (fun x => (x - (a + b) / 2)^2)).sum ≤
      (S.length : ℝ) * ((b - a)^2 / 4) := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    have hx : a ≤ x ∧ x ≤ b := h x (by simp)
    have hxs : ∀ y ∈ xs, a ≤ y ∧ y ≤ b := by
      intro y hy
      exact h y (by simp [hy])
    have hprod : 0 ≤ (x - a) * (b - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    have hx_sq : (x - (a + b) / 2)^2 ≤ (b - a)^2 / 4 := by
      nlinarith [hprod]
    have htail := ih hxs
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc
      (x - (a + b) / 2)^2 +
          (xs.map (fun y => (y - (a + b) / 2)^2)).sum
          ≤ (b - a)^2 / 4 + (xs.length : ℝ) * ((b - a)^2 / 4) :=
            add_le_add hx_sq htail
      _ = ((xs.length : ℝ) + 1) * ((b - a)^2 / 4) := by ring

/-- Every nonempty real spectrum contained in [a,b] has population variance
at most (b-a)^2/4. Repeated entries count with their multiplicities. -/
theorem populationVariance_le_interval (S : List ℝ) (hS : S ≠ [])
    (a b : ℝ) (h : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    populationVariance S ≤ (b - a)^2 / 4 := by
  have hlenNat : 0 < S.length := by
    cases S with
    | nil => exact (hS rfl).elim
    | cons x xs => simp
  have hlen : 0 < (S.length : ℝ) := by
    exact_mod_cast hlenNat
  have hmid : centeredSqSum S ((a + b) / 2) ≤
      (S.length : ℝ) * ((b - a)^2 / 4) := by
    first
    | exact midpoint_map_sq_sum_le S a b h
    | simpa [centeredSqSum, pow_two] using midpoint_map_sq_sum_le S a b h
  have hshift : centeredSqSum S ((a + b) / 2) =
      centeredSqSum S (mean S) +
        (S.length : ℝ) * (mean S - (a + b) / 2)^2 := by
    first
    | exact centeredSqSum_at_mean S hS ((a + b) / 2)
    | exact centeredSqSum_at_mean S hlenNat ((a + b) / 2)
    | exact centeredSqSum_at_mean S hlen ((a + b) / 2)
  have hnonneg : 0 ≤ (S.length : ℝ) * (mean S - (a + b) / 2)^2 :=
    mul_nonneg (le_of_lt hlen) (sq_nonneg _)
  have hmin : centeredSqSum S (mean S) ≤
      centeredSqSum S ((a + b) / 2) := by
    rw [hshift]
    linarith only [hnonneg]
  have hbound := le_trans hmin hmid
  have hdiv : centeredSqSum S (mean S) / (S.length : ℝ) ≤
      (b - a)^2 / 4 := by
    apply (div_le_iff₀ hlen).2
    calc
      centeredSqSum S (mean S) ≤
          (S.length : ℝ) * ((b - a)^2 / 4) := hbound
      _ = ((b - a)^2 / 4) * (S.length : ℝ) := mul_comm _ _
  first
  | exact hdiv
  | simpa [populationVariance, div_eq_mul_inv, mul_comm] using hdiv
  | simpa [populationVariance, centeredSqSum, pow_two,
      div_eq_mul_inv, mul_comm] using hdiv

#print axioms centeredSqSum_at_mean
#print axioms populationVariance_le_interval

end HertlingSpectrumMergeVariance
