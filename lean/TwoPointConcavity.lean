import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

set_option autoImplicit false

namespace Zenodo24819496

/-- Symmetric two-point inequality for a concave real function.
The degenerate case `b = 0` is included. -/
theorem two_point_concavity (f : ℝ → ℝ) (c a b : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) (2 * c)) f) :
    f (c + b) + f (c - b) ≤ f (c + a) + f (c - a) := by
  by_cases hz : b = 0
  · have ha0 : a = 0 := by linarith
    simp [hz, ha0]
  have hb : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hz)
  have hx : c + b ∈ Set.Icc (0 : ℝ) (2 * c) := by
    constructor <;> linarith
  have hy : c - b ∈ Set.Icc (0 : ℝ) (2 * c) := by
    constructor <;> linarith
  let t : ℝ := a / b
  have ht0 : 0 ≤ t := by
    change 0 ≤ a / b
    exact div_nonneg ha hb.le
  have ht1 : t ≤ 1 := by
    change a / b ≤ 1
    apply (div_le_iff₀ hb).2
    simpa using hab
  have htb : t * b = a := by
    change a / b * b = a
    field_simp [ne_of_gt hb] <;> ring
  have hu : 0 ≤ (1 + t) / 2 := by linarith
  have hv : 0 ≤ (1 - t) / 2 := by linarith
  have huv : (1 + t) / 2 + (1 - t) / 2 = 1 := by ring
  have hvu : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
  have hp : (1 + t) / 2 * (c + b) + (1 - t) / 2 * (c - b) = c + a := by
    calc
      _ = c + t * b := by ring
      _ = c + a := by rw [htb]
  have hm : (1 - t) / 2 * (c + b) + (1 + t) / 2 * (c - b) = c - a := by
    calc
      _ = c - t * b := by ring
      _ = c - a := by rw [htb]
  have hplus : (1 + t) / 2 * f (c + b) + (1 - t) / 2 * f (c - b) ≤ f (c + a) := by
    have h := hf.2 hx hy hu hv huv
    simpa only [smul_eq_mul, hp] using h
  have hminus : (1 - t) / 2 * f (c + b) + (1 + t) / 2 * f (c - b) ≤ f (c - a) := by
    have h := hf.2 hx hy hv hu hvu
    simpa only [smul_eq_mul, hm] using h
  calc
    f (c + b) + f (c - b) =
        ((1 + t) / 2 * f (c + b) + (1 - t) / 2 * f (c - b)) +
        ((1 - t) / 2 * f (c + b) + (1 + t) / 2 * f (c - b)) := by ring
    _ ≤ f (c + a) + f (c - a) := add_le_add hplus hminus

end Zenodo24819496

#print axioms Zenodo24819496.two_point_concavity
