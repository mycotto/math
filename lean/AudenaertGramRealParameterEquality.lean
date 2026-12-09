import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-- Exact equality criterion for the real two-coordinate bound. -/
theorem gram_real_parameter_equality (c u w : ℝ) :
    u ^ 2 = (1 + c ^ 2) * ((u - c * w) ^ 2 + w ^ 2) ↔
      c * (u - c * w) = w := by
  have hs : (1 + c ^ 2) * ((u - c * w) ^ 2 + w ^ 2) - u ^ 2 =
      (c * (u - c * w) - w) ^ 2 := by
    ring
  constructor
  · intro h
    have hz : (c * (u - c * w) - w) ^ 2 = 0 := by
      rw [← hs, ← h, sub_self]
    rw [pow_two] at hz
    rcases mul_eq_zero.mp hz with h0 | h0 <;> exact sub_eq_zero.mp h0
  · intro h
    apply (sub_eq_zero.mp (show
      (1 + c ^ 2) * ((u - c * w) ^ 2 + w ^ 2) - u ^ 2 = 0 by
        rw [hs, h, sub_self, zero_pow (by decide)])).symm

#print axioms gram_real_parameter_equality
