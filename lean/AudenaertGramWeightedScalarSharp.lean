import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-- The scalar test pair `u = λ + c²`, `w = c` forces the sharp lower
bound on a uniform weighted coercivity constant. -/
theorem gram_weighted_scalar_sharp (lam c C : ℝ) (hlam : 0 < lam)
    (h : ∀ u w : ℝ, lam * u ^ 2 ≤ C * ((u - c * w) ^ 2 + lam * w ^ 2)) :
    lam + c ^ 2 ≤ C := by
  have hpos : 0 < lam * (lam + c ^ 2) :=
    mul_pos hlam (add_pos_of_pos_of_nonneg hlam (sq_nonneg c))
  have ht := h (lam + c ^ 2) c
  have he : (lam + c ^ 2 - c * c) ^ 2 + lam * c ^ 2 =
      lam * (lam + c ^ 2) := by ring
  rw [he] at ht
  refine (mul_le_mul_iff_left₀ hpos).mp ?_
  calc
    (lam + c ^ 2) * (lam * (lam + c ^ 2)) = lam * (lam + c ^ 2) ^ 2 := by ring
    _ ≤ C * (lam * (lam + c ^ 2)) := ht

#print axioms gram_weighted_scalar_sharp
