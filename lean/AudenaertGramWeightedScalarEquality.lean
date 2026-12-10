import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted scalar Gram equality criterion

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Independent of local Audenaert modules. No sign assumption on `lam`.
-/

/-- The weighted Gram identity has equality exactly when its square remainder
vanishes. This holds for every real `lam`, including zero and negative values. -/
theorem gram_weighted_scalar_equality (lam c u w : ℝ) :
    lam * u ^ 2 = (lam + c ^ 2) * ((u - c * w) ^ 2 + lam * w ^ 2) ↔
      c * (u - c * w) = lam * w := by
  have hs :
      (lam + c ^ 2) * ((u - c * w) ^ 2 + lam * w ^ 2) - lam * u ^ 2 =
        (c * (u - c * w) - lam * w) ^ 2 := by
    ring
  constructor
  · intro h
    have hz : (c * (u - c * w) - lam * w) ^ 2 = 0 := by
      rw [← hs, ← h, sub_self]
    rw [pow_two] at hz
    rcases mul_eq_zero.mp hz with h0 | h0 <;> exact sub_eq_zero.mp h0
  · intro h
    apply (sub_eq_zero.mp (show
      (lam + c ^ 2) * ((u - c * w) ^ 2 + lam * w ^ 2) - lam * u ^ 2 = 0 by
        rw [hs, h, sub_self, zero_pow (by decide)])).symm

#print axioms gram_weighted_scalar_equality
