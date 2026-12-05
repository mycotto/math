import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace WeakEvenOrderNormalization

def lhs (U δ : ℝ) : ℝ :=
  (51 : ℝ) / 100 * (1 - U) - δ * ((1 : ℝ) / 8 + 5 * U / 2)

theorem lower_bound_and_equality
    (U δ : ℝ)
    (hU₀ : 0 ≤ U) (hUhalf : U ≤ (1 : ℝ) / 2)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 - 2 * U) :
    (103 : ℝ) / 25000 ≤ lhs U δ ∧
      (lhs U δ = (103 : ℝ) / 25000 ↔
        U = (69 : ℝ) / 250 ∧ δ = (56 : ℝ) / 125) := by
  have hslack : 0 ≤ 1 - 2 * U - δ := by linarith
  have hcoef : 0 < (1 : ℝ) / 8 + 5 * U / 2 := by positivity
  have hsquare : 0 ≤ 5 * (U - (69 : ℝ) / 250) ^ 2 := by positivity
  have hproduct :
      0 ≤ (1 - 2 * U - δ) * ((1 : ℝ) / 8 + 5 * U / 2) :=
    mul_nonneg hslack hcoef.le
  have hidentity :
      lhs U δ - (103 : ℝ) / 25000 =
        5 * (U - (69 : ℝ) / 250) ^ 2 +
          (1 - 2 * U - δ) * ((1 : ℝ) / 8 + 5 * U / 2) := by
    unfold lhs
    ring
  constructor
  · linarith [hidentity, hsquare, hproduct]
  · constructor
    · intro heq
      have hsum :
          5 * (U - (69 : ℝ) / 250) ^ 2 +
            (1 - 2 * U - δ) * ((1 : ℝ) / 8 + 5 * U / 2) = 0 := by
        rw [← hidentity]
        linarith
      have hsquare_zero :
          5 * (U - (69 : ℝ) / 250) ^ 2 = 0 := by
        linarith [hsum, hsquare, hproduct]
      have hU_square : (U - (69 : ℝ) / 250) ^ 2 = 0 := by
        nlinarith [hsquare_zero]
      have hU : U = (69 : ℝ) / 250 := by
        have hz : U - (69 : ℝ) / 250 = 0 :=
          eq_zero_of_pow_eq_zero hU_square
        linarith
      have hproduct_zero :
          (1 - 2 * U - δ) * ((1 : ℝ) / 8 + 5 * U / 2) = 0 := by
        linarith [hsum, hsquare, hproduct]
      rcases mul_eq_zero.mp hproduct_zero with hslack_zero | hcoef_zero
      · have hδ : δ = 1 - 2 * U := by linarith
        refine ⟨hU, ?_⟩
        rw [hU] at hδ
        norm_num at hδ
        exact hδ
      · linarith [hcoef, hcoef_zero]
    · rintro ⟨rfl, rfl⟩
      norm_num [lhs]

end WeakEvenOrderNormalization

#print axioms WeakEvenOrderNormalization.lower_bound_and_equality
