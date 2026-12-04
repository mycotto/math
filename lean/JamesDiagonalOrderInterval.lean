import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem james_diagonal_preserves_order_interval
    (a x : ℕ → ℝ) (ha : Monotone a) (hx : Antitone x)
    (ha01 : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1)
    (hx01 : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    let y : ℕ → ℝ := fun j => 1 - a j * (1 - x j)
    Antitone y ∧ ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hmul : a i * (1 - x i) ≤ a j * (1 - x j) :=
      mul_le_mul (ha hij) (by linarith [hx hij]) (by linarith [(hx01 i).2]) (ha01 j).1
    dsimp
    linarith
  · intro j
    have h0 : 0 ≤ a j * (1 - x j) :=
      mul_nonneg (ha01 j).1 (by linarith [(hx01 j).2])
    have h1 : a j * (1 - x j) ≤ 1 * 1 :=
      mul_le_mul (ha01 j).2 (by linarith [(hx01 j).1]) (by linarith [(hx01 j).2]) zero_le_one
    refine ⟨?_, ?_⟩ <;> dsimp <;> linarith

#print axioms james_diagonal_preserves_order_interval
