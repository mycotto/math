import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

namespace HertlingSwapDotGapFinite

open scoped BigOperators

/-- Split the finite sum into two distinct positions and the remainder. -/
private theorem sum_split_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    (∑ i : ι, f i) =
      (∑ i ∈ ((Finset.univ : Finset ι).erase a).erase b, f i) + f b + f a := by
  have ha : a ∈ (Finset.univ : Finset ι) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset ι).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  calc
    (∑ i : ι, f i) = (∑ i ∈ (Finset.univ : Finset ι).erase a, f i) + f a :=
      (Finset.sum_erase_add _ f ha).symm
    _ = _ := by rw [Finset.sum_erase_add _ f hb]

/-- Exact dot-product deficit of exchanging two distinct positions. -/
theorem swap_dot_gap_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (a b : ι) (hab : a ≠ b) :
    (∑ i : ι, x i * y i) - (∑ i : ι, x i * y (Equiv.swap a b i)) =
      (x a - x b) * (y a - y b) := by
  let f : ι → ℝ := fun i => x i * y i
  let g : ι → ℝ := fun i => x i * y (Equiv.swap a b i)
  change (∑ i : ι, f i) - (∑ i : ι, g i) = _
  have hrest :
      (∑ i ∈ ((Finset.univ : Finset ι).erase a).erase b, f i) =
        ∑ i ∈ ((Finset.univ : Finset ι).erase a).erase b, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp only [f, g, Equiv.swap_apply_of_ne_of_ne hia hib]
  rw [sum_split_two f hab, sum_split_two g hab, hrest]
  simp only [f, g, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

#print axioms swap_dot_gap_finite

end HertlingSwapDotGapFinite
