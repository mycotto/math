import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A real rotation with prescribed error-bound parameter.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Independent of all local modules. -/

namespace GoebelMidpointIteration

theorem rotation_error_bound_witness (κ : ℝ) (hκ : (1 / 2 : ℝ) ≤ κ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ 2 * (1 - a) * κ ^ 2 = 1 := by
  have hκsq : (1 / 4 : ℝ) ≤ κ ^ 2 := by
    nlinarith [sq_nonneg (κ - 1 / 2)]
  have hden : 0 < 2 * κ ^ 2 := by linarith
  have hfrac0 : 0 ≤ 1 / (2 * κ ^ 2) :=
    div_nonneg (by norm_num) hden.le
  have hfrac2 : 1 / (2 * κ ^ 2) ≤ 2 := by
    apply (div_le_iff₀ hden).2
    linarith
  let a : ℝ := 1 - 1 / (2 * κ ^ 2)
  have ha_lower : -1 ≤ a := by
    dsimp [a]
    linarith
  have ha_upper : a ≤ 1 := by
    dsimp [a]
    linarith
  have hrad : 0 ≤ 1 - a ^ 2 := by
    have h₁ : 0 ≤ 1 - a := by linarith
    have h₂ : 0 ≤ 1 + a := by linarith
    nlinarith only [mul_nonneg h₁ h₂]
  refine ⟨a, Real.sqrt (1 - a ^ 2), ?_, ?_⟩
  · rw [Real.sq_sqrt hrad]
    ring
  · calc
      2 * (1 - a) * κ ^ 2 = (1 / (2 * κ ^ 2)) * (2 * κ ^ 2) := by
        dsimp [a]
        ring
      _ = 1 := div_mul_cancel₀ _ (ne_of_gt hden)

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.rotation_error_bound_witness
