import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

theorem james_telescoping_weights
    (a : ℕ → ℝ) (ha : Monotone a) (h₀ : a 0 = 0) (m : ℕ) :
    (∀ k < m, 0 ≤ a (k + 1) - a k) ∧
      (∑ k ∈ Finset.range m, (a (k + 1) - a k)) = a m := by
  refine ⟨fun k _ => sub_nonneg.mpr (ha (Nat.le_succ k)), ?_⟩
  induction m with
  | zero => simp [h₀]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms james_telescoping_weights
