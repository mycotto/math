import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-- Finite quadratic variation bound for nonnegative decreasing samples.
Source: James-space manuscript, Section 1. Gemini draft, corrected and kernel-checked. -/
theorem james_monotone_variation_le
    (x : ℕ → ℝ)
    (hx_dec : Antitone x)
    (hx_nonneg : ∀ n, 0 ≤ x n)
    (i : ℕ → ℕ)
    (hi : StrictMono i)
    (m : ℕ) :
    (∑ k ∈ Finset.range m, (x (i k) - x (i (k + 1))) ^ 2) ≤ (x (i 0)) ^ 2 := by
  let y (k : ℕ) := x (i k)
  have hy_nonneg : ∀ k, 0 ≤ y k := fun k => hx_nonneg (i k)
  have hy_dec : ∀ k, y (k + 1) ≤ y k := by
    intro k
    apply hx_dec
    exact (hi (Nat.lt_succ_self k)).le
  have h_ineq : ∀ k, (y k - y (k + 1)) ^ 2 ≤ (y k) ^ 2 - (y (k + 1)) ^ 2 := by
    intro k
    have hab : y (k + 1) ≤ y k := hy_dec k
    have h_diff : 0 ≤ y k - y (k + 1) := sub_nonneg.mpr hab
    have h_eq : (y k) ^ 2 - (y (k + 1)) ^ 2 - (y k - y (k + 1)) ^ 2 = 2 * y (k + 1) * (y k - y (k + 1)) := by ring
    have h_prod : 0 ≤ 2 * y (k + 1) * (y k - y (k + 1)) := by
      apply mul_nonneg
      · linarith [hy_nonneg (k + 1)]
      · exact h_diff
    linarith
  have h_sum_ineq : (∑ k ∈ Finset.range m, (y k - y (k + 1)) ^ 2) ≤ ∑ k ∈ Finset.range m, ((y k) ^ 2 - (y (k + 1)) ^ 2) := by
    apply Finset.sum_le_sum
    intro k _
    exact h_ineq k
  have h_tele : (∑ k ∈ Finset.range m, ((y k) ^ 2 - (y (k + 1)) ^ 2)) = (y 0) ^ 2 - (y m) ^ 2 := by
    clear h_sum_ineq
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h_tele_ineq : (∑ k ∈ Finset.range m, ((y k) ^ 2 - (y (k + 1)) ^ 2)) ≤ (y 0) ^ 2 := by
    rw [h_tele]
    have : 0 ≤ (y m) ^ 2 := sq_nonneg (y m)
    linarith
  exact le_trans h_sum_ineq h_tele_ineq

#print axioms james_monotone_variation_le
