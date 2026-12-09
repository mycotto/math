import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace HertlingPermutationInverseCost

open scoped BigOperators

theorem permutation_inverse_cost {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (x y : ι → ℝ) :
    (∑ i : ι, (x i - y (σ i)) ^ 2) =
      ∑ j : ι, (y j - x (σ.symm j)) ^ 2 := by
  classical
  calc
    (∑ i : ι, (x i - y (σ i)) ^ 2) =
        ∑ i : ι, (y (σ i) - x (σ.symm (σ i))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [σ.symm_apply_apply]
      ring
    _ = ∑ j : ι, (y j - x (σ.symm j)) ^ 2 :=
      Equiv.sum_comp σ (fun j : ι => (y j - x (σ.symm j)) ^ 2)

#print axioms permutation_inverse_cost

end HertlingPermutationInverseCost
