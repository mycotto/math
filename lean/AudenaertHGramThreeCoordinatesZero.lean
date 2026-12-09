import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Real.Basic

namespace AudenaertHGramThreeCoordinatesZero

/-- The three triangular coordinates vanish exactly when the original
three vectors vanish. No norm or inner product is required. -/
theorem three_coordinates_zero_iff {E : Type*} [AddCommGroup E]
    [Module ℝ E] (u v w : E) :
    (u - (4 / 5 : ℝ) • w = 0 ∧ v = 0 ∧ w = 0) ↔
      (u = 0 ∧ v = 0 ∧ w = 0) := by
  constructor
  · rintro ⟨hu, hv, hw⟩
    exact ⟨by simpa [hw] using hu, hv, hw⟩
  · rintro ⟨hu, hv, hw⟩
    simp [hu, hv, hw]

end AudenaertHGramThreeCoordinatesZero

#print axioms AudenaertHGramThreeCoordinatesZero.three_coordinates_zero_iff
