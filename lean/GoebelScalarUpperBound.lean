import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Zenodo24819707

/-- Scalar bound requested from §1, including the endpoint `s = 0`. -/
theorem scalar_upper_bound (s : ℝ) (hs : 0 ≤ s) :
    1 / Real.sqrt (1 + s) ≤ 1 - s / 2 + 3 * s ^ 2 / 8 := by
  let t : ℝ := Real.sqrt (1 + s)
  have ht_sq : t ^ 2 = 1 + s :=
    Real.sq_sqrt (by linarith only [hs])
  have ht_ge : 1 ≤ t := by
    change (1 : ℝ) ≤ Real.sqrt (1 + s)
    calc
      (1 : ℝ) = Real.sqrt 1 := by rw [Real.sqrt_one]
      _ ≤ Real.sqrt (1 + s) :=
        Real.sqrt_le_sqrt (by linarith only [hs])
  have ht_pos : 0 < t := by linarith only [ht_ge]
  have hs_eq : s = t ^ 2 - 1 := by nlinarith only [ht_sq]
  have hfactor :
      8 * ((1 - s / 2 + 3 * s ^ 2 / 8) * t - 1) =
        (t - 1) ^ 3 * (3 * t ^ 2 + 9 * t + 8) := by
    rw [hs_eq]
    ring
  have hcoeff : 0 ≤ 3 * t ^ 2 + 9 * t + 8 := by
    have h3 : 0 ≤ 3 * t ^ 2 := mul_nonneg (by norm_num) (sq_nonneg t)
    have h9 : 0 ≤ 9 * t := mul_nonneg (by norm_num) ht_pos.le
    linarith only [h3, h9]
  have hprod : 0 ≤ (t - 1) ^ 3 * (3 * t ^ 2 + 9 * t + 8) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr ht_ge) 3) hcoeff
  have hgap : 0 ≤ 8 * ((1 - s / 2 + 3 * s ^ 2 / 8) * t - 1) := by
    rw [hfactor]
    exact hprod
  change 1 / t ≤ 1 - s / 2 + 3 * s ^ 2 / 8
  apply (div_le_iff₀ ht_pos).2
  nlinarith only [hgap]

end Zenodo24819707

#print axioms Zenodo24819707.scalar_upper_bound
