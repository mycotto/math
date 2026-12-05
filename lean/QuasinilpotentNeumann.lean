import Mathlib.Analysis.SpecificLimits.Normed

/-! Neumann-series ingredient of DOI 10.5281/zenodo.24740511. -/
namespace QuasinilpotentNeumann

open scoped BigOperators

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem neumann_series_of_power_bound
    {A : Type*} [NormedRing A] [CompleteSpace A]
    (S : A) (C r : ℝ) (_hC : 1 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpow : ∀ n : ℕ, ‖S ^ n‖ ≤ C * r ^ n) :
    (1 - S) * (∑' n : ℕ, (S ^ n : A)) = 1 ∧
      (∑' n : ℕ, (S ^ n : A)) * (1 - S) = 1 ∧
      ‖∑' n : ℕ, (S ^ n : A)‖ ≤ C / (1 - r) := by
  let B : A := ∑' n : ℕ, (S ^ n : A)

  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hr0 hr1
  have hmajor : Summable (fun n : ℕ => C * r ^ n) :=
    Summable.mul_left C hgeom
  have hseries : Summable (fun n : ℕ => (S ^ n : A)) :=
    Summable.of_norm_bounded hmajor hpow
  have hnormseries : Summable (fun n : ℕ => ‖(S ^ n : A)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (S ^ n)) hpow hmajor

  have hshift :
      (1 : A) + ∑' n : ℕ, (S ^ (n + 1) : A) = B := by
    dsimp [B]
    simpa using Summable.sum_add_tsum_nat_add 1 hseries

  have hleftsum :
      S * B = ∑' n : ℕ, (S ^ (n + 1) : A) := by
    dsimp [B]
    rw [← Summable.tsum_mul_left S hseries]
    apply tsum_congr
    intro n
    simp [pow_succ']

  have hrightsum :
      B * S = ∑' n : ℕ, (S ^ (n + 1) : A) := by
    dsimp [B]
    rw [← Summable.tsum_mul_right S hseries]
    apply tsum_congr
    intro n
    simp [pow_succ]

  have hnormB : ‖B‖ ≤ C / (1 - r) := by
    calc
      ‖B‖ = ‖∑' n : ℕ, (S ^ n : A)‖ := rfl
      _ ≤ ∑' n : ℕ, ‖(S ^ n : A)‖ :=
        norm_tsum_le_tsum_norm hnormseries
      _ ≤ ∑' n : ℕ, C * r ^ n :=
        Summable.tsum_le_tsum (fun n => hpow n) hnormseries hmajor
      _ = C * (1 - r)⁻¹ := by
        rw [Summable.tsum_mul_left C hgeom,
          tsum_geometric_of_lt_one hr0 hr1]
      _ = C / (1 - r) := by rw [div_eq_mul_inv]

  change (1 - S) * B = 1 ∧ B * (1 - S) = 1 ∧ ‖B‖ ≤ C / (1 - r)
  refine ⟨?_, ?_, hnormB⟩
  · calc
      (1 - S) * B = B - S * B := by simp [sub_mul]
      _ = B - ∑' n : ℕ, (S ^ (n + 1) : A) := by rw [hleftsum]
      _ = 1 := by
        rw [← hshift]
        simp
  · calc
      B * (1 - S) = B - B * S := by simp [mul_sub]
      _ = B - ∑' n : ℕ, (S ^ (n + 1) : A) := by rw [hrightsum]
      _ = 1 := by
        rw [← hshift]
        simp

#print axioms neumann_series_of_power_bound

end QuasinilpotentNeumann
