import Mathlib.Data.Real.Basic
import Mathlib.Tactic

theorem james_diagonal_fixed_coordinate
    (j : ℕ) (hj : 0 < j) (x : ℝ)
    (h : x = 1 - (1 - 1 / (j : ℝ)) * (1 - x)) :
    x = 1 := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have h1 : (1 - x) / (j : ℝ) = 0 := by
    calc
      (1 - x) / (j : ℝ) = (1 - (1 - 1 / (j : ℝ)) * (1 - x)) - x := by ring
      _ = x - x := by rw [← h]
      _ = 0 := sub_self x
  have h2 : 1 - x = 0 := (div_eq_zero_iff.mp h1).resolve_right hj0
  linarith

#print axioms james_diagonal_fixed_coordinate
