import GoebelMidpointLimitData
import GoebelMidpointRetraction

open Function Filter
open scoped NNReal Topology

namespace GoebelMidpointIterationRetraction
open GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The midpoint iterates converge to a continuous retraction onto the fixed
points in the original closed convex invariant subset. -/
theorem exists_continuous_midpoint_retraction
    (T : E → E) {K : ℝ≥0} (hT : LipschitzWith K T)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ x : E,
      dist (T (midpointMap T x)) (midpointMap T x) ≤ q * dist (T x) x)
    (C : Set E) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hTC : Set.MapsTo T C C) :
    ∃ R : E → E, Continuous R ∧
      (∀ x : E, Tendsto (fun n : ℕ => (midpointMap T)^[n] x)
        atTop (𝓝 (R x))) ∧
      ∃ r : C → {x : E // x ∈ C ∧ T x = x},
        Continuous r ∧ (∀ x, (r x).val = R x.val) ∧
        (∀ z, r ⟨z.val, z.property.1⟩ = z) := by
  obtain ⟨R, hlim, _hfix, herr, hRC, hidentity, hiter⟩ :=
    GoebelMidpointLimitData.exists_midpoint_limit_data_on_closed_convex
      T hT.continuous q hq0 hq1 hcontract C hclosed hconv hTC
  have hM : Continuous (midpointMap T) := by simpa using hiter 1
  have hR : Continuous R :=
    GoebelMidpointRetraction.continuous_of_geometric_error hT hM hq0 hq1
      (fun n x => herr x n)
  let r (x : C) : {y : E // y ∈ C ∧ T y = y} := ⟨R x.val, hRC x.property⟩
  refine ⟨R, hR, hlim, r, ?_, fun _ => rfl, ?_⟩
  · exact (hR.comp continuous_subtype_val).subtype_mk _
  · intro z
    exact Subtype.ext (hidentity z.val z.property.2)

end GoebelMidpointIterationRetraction

#print axioms GoebelMidpointIterationRetraction.exists_continuous_midpoint_retraction
