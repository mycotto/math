import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace HertlingAffineMatchingCostInvariant

open scoped BigOperators

/-- Affine difference costs have the same finite sum for every permutation. -/
theorem affine_matching_cost_invariant {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (x y : ι → ℝ) (c b : ℝ) :
    (∑ i : ι, (c * (x i - y (σ i)) + b)) =
      ∑ i : ι, (c * (x i - y i) + b) := by
  classical
  have hy : (∑ i : ι, c * y (σ i)) = ∑ i : ι, c * y i :=
    Equiv.sum_comp σ (fun i : ι => c * y i)
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hy]

#print axioms affine_matching_cost_invariant

end HertlingAffineMatchingCostInvariant
