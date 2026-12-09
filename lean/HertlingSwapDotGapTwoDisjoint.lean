import HertlingSwapDotGapFinite
import HertlingMatchingCompositionDotGap

namespace HertlingSwapDotGapTwoDisjoint

open scoped BigOperators
open HertlingMatchingCompositionDotGap

/-- Two disjoint transpositions have additive dot-product deficits. -/
theorem swap_dot_gap_two_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (a b c d : ι)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (∑ i : ι, x i * y i) -
        (∑ i : ι, x i * y (((Equiv.swap a b).trans (Equiv.swap c d)) i)) =
      (x a - x b) * (y a - y b) + (x c - x d) * (y c - y d) := by
  have hc : (Equiv.swap a b).symm c = c := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have hd : (Equiv.swap a b).symm d = d := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm
  change dotGap x y ((Equiv.swap a b).trans (Equiv.swap c d)) = _
  rw [matching_composition_dot_gap]
  unfold dotGap
  rw [HertlingSwapDotGapFinite.swap_dot_gap_finite x y a b hab,
    HertlingSwapDotGapFinite.swap_dot_gap_finite
      (x ∘ (Equiv.swap a b).symm) y c d hcd]
  simp only [Function.comp_apply, hc, hd]

#print axioms swap_dot_gap_two_disjoint

end HertlingSwapDotGapTwoDisjoint
