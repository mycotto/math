import Mathlib

/-!
# Brélivet–Hertling: negative value implies a negative coefficient

Target: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This file is a standalone analytic bridge, not a spectral computation or
verification of any counterexample. Compilation and kernel axiom audit have
not been run in the authoring environment.
-/

set_option autoImplicit false

namespace BrelivetHertling

/-- A summable even-power series with negative sum and nonnegative constant
    coefficient must have a strictly negative coefficient of positive index. -/
theorem exists_negative_coefficient_of_tsum_neg
    (a : ℕ → ℝ) (x : ℝ)
    (hx : 0 < x)
    (hs : Summable (fun k : ℕ => a k * x ^ (2 * k)))
    (hneg : (∑' k : ℕ, a k * x ^ (2 * k)) < 0)
    (ha0 : 0 ≤ a 0) :
    ∃ k : ℕ, 1 ≤ k ∧ a k < 0 := by
  classical
  by_contra h
  have ha : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    cases k with
    | zero => exact ha0
    | succ n =>
      exact le_of_not_gt (fun hn =>
        h ⟨n.succ, Nat.succ_le_succ (Nat.zero_le n), hn⟩)
  have hterm : ∀ k : ℕ, 0 ≤ a k * x ^ (2 * k) := by
    intro k
    exact mul_nonneg (ha k) (pow_nonneg (le_of_lt hx) _)
  have hsum : 0 ≤ (∑' k : ℕ, a k * x ^ (2 * k)) :=
    HasSum.nonneg hterm hs.hasSum
  exact (not_lt_of_ge hsum) hneg

end BrelivetHertling

#print axioms BrelivetHertling.exists_negative_coefficient_of_tsum_neg
