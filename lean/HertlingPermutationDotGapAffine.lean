import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace HertlingPermutationDotGapAffine

open scoped BigOperators

theorem permutation_dot_gap_affine {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (x y : ι → ℝ) (a b c d : ℝ) :
    (∑ i : ι, (a * x i + b) * (c * y i + d)) -
      (∑ i : ι, (a * x i + b) * (c * y (σ i) + d)) =
      a * c * ((∑ i : ι, x i * y i) - (∑ i : ι, x i * y (σ i))) := by
  classical
  have hy : (∑ i : ι, y (σ i)) = ∑ i : ι, y i :=
    Equiv.sum_comp σ y
  calc
    _ = ∑ i : ι, ((a * x i + b) * (c * y i + d) -
        (a * x i + b) * (c * y (σ i) + d)) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ i : ι, (a * c * (x i * y i - x i * y (σ i)) +
        b * c * (y i - y (σ i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib, hy, sub_self, mul_zero, add_zero]

#print axioms permutation_dot_gap_affine

end HertlingPermutationDotGapAffine
