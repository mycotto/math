import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace HertlingMatchingCompositionDotGap

open scoped BigOperators

noncomputable def dotGap {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (σ : Equiv.Perm ι) : ℝ :=
  (∑ i : ι, x i * y i) - (∑ i : ι, x i * y (σ i))

theorem matching_composition_dot_gap {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (σ τ : Equiv.Perm ι) :
    dotGap x y (σ.trans τ) =
      dotGap x y σ + dotGap (x ∘ σ.symm) y τ := by
  classical
  have h₁ : (∑ i : ι, x i * y (σ i)) =
      ∑ i : ι, (x ∘ σ.symm) i * y i := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      Equiv.sum_comp σ (fun i : ι => (x ∘ σ.symm) i * y i)
  have h₂ : (∑ i : ι, x i * y ((σ.trans τ) i)) =
      ∑ i : ι, (x ∘ σ.symm) i * y (τ i) := by
    change (∑ i : ι, x i * y (τ (σ i))) = _
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      Equiv.sum_comp σ (fun i : ι => (x ∘ σ.symm) i * y (τ i))
  unfold dotGap
  rw [h₁, h₂]
  ring

#print axioms matching_composition_dot_gap

end HertlingMatchingCompositionDotGap
