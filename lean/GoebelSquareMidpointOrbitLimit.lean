import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Geometric coordinate sequence in the product topology

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Independent of the iteration formula and all projection results.
-/

open Filter
open scoped Topology

namespace GoebelMidpointIteration

/-- The first coordinate is constant and the second tends to zero by
geometric decay. Pair the coordinate limits in the product topology. -/
theorem square_midpoint_orbit_coordinate_limit :
    Tendsto (fun n : ℕ => ((1 / 2 : ℝ), (1 / 2 : ℝ) ^ n))
      atTop (𝓝 ((1 / 2 : ℝ), (0 : ℝ))) := by
  have hfirst : Tendsto (fun _ : ℕ => (1 / 2 : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := tendsto_const_nhds
  have hsecond : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact hfirst.prodMk_nhds hsecond

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.square_midpoint_orbit_coordinate_limit
