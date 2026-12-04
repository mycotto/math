-- Target: Lean 4.33.1
-- Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

theorem james_diagonal_iterate_formula (a x : ℕ → ℝ) (n j : ℕ) :
    ((fun y : ℕ → ℝ => fun k => 1 - a k * (1 - y k))^[n] x) j =
      1 - a j ^ n * (1 - x j) := by
  induction n with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      ring
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change
        1 - a j * (1 - ((fun y : ℕ → ℝ => fun k => 1 - a k * (1 - y k))^[n] x) j) =
          1 - a j ^ (n + 1) * (1 - x j)
      rw [ih, pow_succ]
      ring

#print axioms james_diagonal_iterate_formula
