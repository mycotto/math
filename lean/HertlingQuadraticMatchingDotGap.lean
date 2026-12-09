import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace HertlingQuadraticMatchingDotGap

open scoped BigOperators

theorem quadratic_matching_dot_gap {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (x y : ι → ℝ) :
    (∑ i : ι, (x i - y (σ i)) ^ 2) -
        (∑ i : ι, (x i - y i) ^ 2) =
      2 * ((∑ i : ι, x i * y i) - (∑ i : ι, x i * y (σ i))) := by
  classical
  have hy : (∑ i : ι, y (σ i) ^ 2) = ∑ i : ι, y i ^ 2 :=
    Equiv.sum_comp σ (fun i : ι => y i ^ 2)
  have hexpand (z : ι → ℝ) :
      (∑ i : ι, (x i - z i) ^ 2) =
        (∑ i : ι, x i ^ 2) + (∑ i : ι, z i ^ 2) -
          2 * (∑ i : ι, x i * z i) := by
    calc
      (∑ i : ι, (x i - z i) ^ 2) =
          ∑ i : ι, (x i ^ 2 + z i ^ 2 - 2 * (x i * z i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand (fun i => y (σ i)), hexpand y]
  change ((∑ i : ι, x i ^ 2) + (∑ i : ι, y (σ i) ^ 2) -
      2 * (∑ i : ι, x i * y (σ i))) -
    ((∑ i : ι, x i ^ 2) + (∑ i : ι, y i ^ 2) -
      2 * (∑ i : ι, x i * y i)) =
    2 * ((∑ i : ι, x i * y i) - (∑ i : ι, x i * y (σ i)))
  rw [hy]
  ring

#print axioms quadratic_matching_dot_gap

end HertlingQuadraticMatchingDotGap
