import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace HertlingInvolutionDotGap

open scoped BigOperators

theorem involution_dot_gap {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ) (x y : ι → ℝ) :
    (∑ i : ι, x i * y i) - (∑ i : ι, x i * y (σ i)) =
      (1 / 2 : ℝ) * ∑ i : ι, (x i - x (σ i)) * (y i - y (σ i)) := by
  classical
  have hσσ (i : ι) : σ (σ i) = i := hσ i
  have hdiag : (∑ i : ι, x (σ i) * y (σ i)) = ∑ i : ι, x i * y i :=
    Equiv.sum_comp σ (fun i : ι => x i * y i)
  have hcross : (∑ i : ι, x (σ i) * y i) = ∑ i : ι, x i * y (σ i) := by
    simpa only [hσσ] using
      (Equiv.sum_comp σ (fun i : ι => x i * y (σ i)))
  have hexpand :
      (∑ i : ι, (x i - x (σ i)) * (y i - y (σ i))) =
        (∑ i : ι, x i * y i) - (∑ i : ι, x i * y (σ i)) -
          (∑ i : ι, x (σ i) * y i) + (∑ i : ι, x (σ i) * y (σ i)) := by
    calc
      (∑ i : ι, (x i - x (σ i)) * (y i - y (σ i))) =
          ∑ i : ι, (x i * y i - x i * y (σ i) -
            x (σ i) * y i + x (σ i) * y (σ i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexpand, hcross, hdiag]
  ring

#print axioms involution_dot_gap

end HertlingInvolutionDotGap
