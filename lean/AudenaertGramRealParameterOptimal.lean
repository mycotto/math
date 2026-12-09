import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-- The scalar bound with parameter `c` cannot have a constant below `1 + c^2`. -/
theorem gram_real_parameter_optimal (c C : ℝ)
    (h : ∀ u w : ℝ, u ^ 2 ≤ C * ((u - c * w) ^ 2 + w ^ 2)) :
    1 + c ^ 2 ≤ C := by
  have hw := h (1 + c ^ 2) c
  have hsub : 1 + c ^ 2 - c * c = 1 := by ring
  rw [hsub, one_pow, pow_two (1 + c ^ 2)] at hw
  have hp : 0 < 1 + c ^ 2 := by positivity
  exact (mul_le_mul_iff_left₀ hp).mp hw

#print axioms gram_real_parameter_optimal
