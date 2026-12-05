import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar consequence of the two width estimates in the appendix to
DOI 10.5281/zenodo.24837989. No spectral assertion is formalized here. -/

noncomputable section

namespace LandauScalarAppendix

def L (t : ℝ) : ℝ := (3 - Real.sqrt 3) * t

def B (t : ℝ) : ℝ := (3 + Real.sqrt 3) * t ^ 2

private theorem error_radius_lt_signal
    (t : ℝ) (ht0 : 0 < t) (ht : t < 1 / 250) :
    18 * t ^ 4 < 2 * B t := by
  have ht1 : t < 1 := by linarith
  have hprod : 0 < t * (1 - t) :=
    mul_pos ht0 (sub_pos.mpr ht1)
  have ht2 : t ^ 2 < (1 : ℝ) / 3 := by
    nlinarith [hprod]
  have ht2pos : 0 < t ^ 2 := by positivity
  have hfac : 0 < 1 - 3 * t ^ 2 := by nlinarith
  have hsmall : 18 * t ^ 4 < 6 * t ^ 2 := by
    nlinarith [mul_pos ht2pos hfac]
  have hroot : 0 < Real.sqrt (3 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  have hlarge : 6 * t ^ 2 < 2 * B t := by
    dsimp [B]
    nlinarith [mul_pos hroot ht2pos]
  exact hsmall.trans hlarge

theorem appendix_scalar_inference
    (t : ℝ) (ht0 : 0 < t) (ht : t < 1 / 250)
    (p : ℕ) (g₁ g₂ : ℝ)
    (h₁ : |g₁ - L t - (-1 : ℝ) ^ p * B t| ≤ 9 * t ^ 4)
    (h₂ : |g₂ - L t + (-1 : ℝ) ^ p * B t| ≤ 9 * t ^ 4) :
    |(g₁ - g₂) - 2 * (-1 : ℝ) ^ p * B t| ≤ 18 * t ^ 4 ∧
      (Even p → g₁ > g₂) ∧
      (Odd p → g₁ < g₂) := by
  let s : ℝ := (-1 : ℝ) ^ p
  have h₁' : |g₁ - L t - s * B t| ≤ 9 * t ^ 4 := by
    simpa [s] using h₁
  have h₂' : |g₂ - L t + s * B t| ≤ 9 * t ^ 4 := by
    simpa [s] using h₂
  have hdecomp :
      (g₁ - g₂) - 2 * s * B t =
        (g₁ - L t - s * B t) - (g₂ - L t + s * B t) := by
    ring
  have hmain : |(g₁ - g₂) - 2 * s * B t| ≤ 18 * t ^ 4 := by
    rw [hdecomp]
    calc
      |(g₁ - L t - s * B t) - (g₂ - L t + s * B t)|
          ≤ |g₁ - L t - s * B t| + |g₂ - L t + s * B t| :=
            abs_sub _ _
      _ ≤ 9 * t ^ 4 + 9 * t ^ 4 := add_le_add h₁' h₂'
      _ = 18 * t ^ 4 := by ring
  have hbounds := abs_le.mp hmain
  have hsignal := error_radius_lt_signal t ht0 ht
  refine ⟨?_, ?_, ?_⟩
  · simpa [s] using hmain
  · intro he
    have hs : s = 1 := by
      dsimp [s]
      exact Even.neg_one_pow he
    have hpos : 0 < g₁ - g₂ := by
      have hlow := hbounds.1
      rw [hs] at hlow
      nlinarith [hlow, hsignal]
    linarith
  · intro ho
    have hs : s = -1 := by
      dsimp [s]
      exact Odd.neg_one_pow ho
    have hneg : g₁ - g₂ < 0 := by
      have hupper := hbounds.2
      rw [hs] at hupper
      nlinarith [hupper, hsignal]
    linarith

end LandauScalarAppendix

#print axioms LandauScalarAppendix.appendix_scalar_inference
