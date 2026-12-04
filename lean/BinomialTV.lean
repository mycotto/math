import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! The zero-extended binomial total variation identity, from §2 of
DOI 10.5281/zenodo.24791222. The sole final claim is `total_variation`. -/

open scoped BigOperators

set_option autoImplicit false

noncomputable section

namespace BinomialTV

/-- The normalized binomial mass at a natural index. -/
def mass (n k : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹ * (n.choose k : ℝ)

/-- Integer indexing, with zero extension outside `[0,n]`.
The upper zero extension follows from `Nat.choose_eq_zero_of_lt`. -/
def b (n : ℕ) (j : ℤ) : ℝ :=
  if j < 0 then 0 else mass n j.toNat

@[simp] theorem b_of_nat (n j : ℕ) : b n (j : ℤ) = mass n j := by
  have h : ¬ (j : ℤ) < 0 := by omega
  simp [b, h]

theorem b_zero_of_neg (n : ℕ) {j : ℤ} (hj : j < 0) : b n j = 0 := by
  simp [b, hj]

theorem b_zero_of_gt (n : ℕ) {j : ℤ} (hj : (n : ℤ) < j) : b n j = 0 := by
  have hnonneg : ¬ j < 0 := by omega
  have hchoose : n < j.toNat := by omega
  simp [b, hnonneg, mass, Nat.choose_eq_zero_of_lt hchoose]

/-- The increasing side, derived from the adjacent-coefficient product
identity rather than from a pre-existing unimodality theorem. -/
private theorem choose_step_up (n k : ℕ) (hk : k < n / 2) :
    n.choose k ≤ n.choose (k + 1) := by
  have hfactor : k + 1 ≤ n - k := by omega
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < k + 1)
  calc
    n.choose k * (k + 1) ≤ n.choose k * (n - k) :=
      Nat.mul_le_mul_left _ hfactor
    _ = n.choose (k + 1) * (k + 1) := (Nat.choose_succ_right_eq n k).symm

/-- The decreasing side includes the equal central pair for odd `n`
and all indices beyond `n`. -/
private theorem choose_step_down (n k : ℕ) (hk : n / 2 ≤ k) :
    n.choose (k + 1) ≤ n.choose k := by
  have hfactor : n - k ≤ k + 1 := by omega
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < k + 1)
  calc
    n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    _ ≤ n.choose k * (k + 1) := Nat.mul_le_mul_left _ hfactor

/-- Shift the integer-indexed sequence by one so that the left zero is
represented by the natural index zero. -/
private def shifted (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => mass n k

private theorem b_prev (n j : ℕ) : b n ((j : ℤ) - 1) = shifted n j := by
  cases j with
  | zero =>
      change b n (-1) = 0
      exact b_zero_of_neg n (by omega)
  | succ k =>
      have h : ((Nat.succ k : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [h]
      exact b_of_nat n k

private theorem b_current (n j : ℕ) : b n (j : ℤ) = shifted n (j + 1) :=
  b_of_nat n j

private theorem shifted_up (n j : ℕ) (hj : j < n / 2 + 1) :
    shifted n j ≤ shifted n (j + 1) := by
  cases j with
  | zero =>
      change 0 ≤ mass n 0
      unfold mass
      positivity
  | succ k =>
      change mass n k ≤ mass n (k + 1)
      have hk : k < n / 2 := by omega
      have hc : (n.choose k : ℝ) ≤ (n.choose (k + 1) : ℝ) := by
        exact_mod_cast choose_step_up n k hk
      unfold mass
      exact mul_le_mul_of_nonneg_left hc (by positivity)

private theorem shifted_down (n j : ℕ) (hj : n / 2 + 1 ≤ j) :
    shifted n (j + 1) ≤ shifted n j := by
  cases j with
  | zero => omega
  | succ k =>
      change mass n (k + 1) ≤ mass n k
      have hk : n / 2 ≤ k := by omega
      have hc : (n.choose (k + 1) : ℝ) ≤ (n.choose k : ℝ) := by
        exact_mod_cast choose_step_down n k hk
      unfold mass
      exact mul_le_mul_of_nonneg_left hc (by positivity)

private theorem shifted_end (n : ℕ) : shifted n (n + 2) = 0 := by
  change mass n (n + 1) = 0
  simp [mass, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]

/-- Exact telescoping for a sequence with a peak at index `p`.
The hypotheses here are discharged by the above binomial proofs. -/
private theorem variation_prefix (a : ℕ → ℝ) (p : ℕ)
    (hup : ∀ j : ℕ, j < p → a j ≤ a (j + 1))
    (hdown : ∀ j : ℕ, p ≤ j → a (j + 1) ≤ a j) (m : ℕ) :
    (∑ j ∈ Finset.range m, |a j - a (j + 1)|) =
      if m ≤ p then a m - a 0 else 2 * a p - a 0 - a m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hm : m < p
      · have h₁ : m ≤ p := by omega
        have h₂ : m + 1 ≤ p := by omega
        simp only [if_pos h₁, if_pos h₂,
          abs_of_nonpos (sub_nonpos.mpr (hup m hm))]
        ring
      · have h₁ : p ≤ m := by omega
        have h₂ : ¬ m + 1 ≤ p := by omega
        simp only [if_neg h₂, abs_of_nonneg (sub_nonneg.mpr (hdown m h₁))]
        by_cases h₃ : m ≤ p
        · have heq : m = p := by omega
          rw [if_pos h₃, heq]
          ring
        · rw [if_neg h₃]
          ring

/-- The requested identity for every natural `n`, with exactly `n+2`
terms indexed by `j = 0, ..., n+1` and actual integer predecessor `j-1`. -/
theorem total_variation (n : ℕ) :
    (∑ j ∈ Finset.range (n + 2), |b n ((j : ℤ) - 1) - b n (j : ℤ)|) =
      2 * ((2 : ℝ) ^ n)⁻¹ * (n.choose (n / 2) : ℝ) := by
  have hsum := variation_prefix (shifted n) (n / 2 + 1)
    (shifted_up n) (shifted_down n) (n + 2)
  have hlen : ¬ n + 2 ≤ n / 2 + 1 := by omega
  rw [if_neg hlen] at hsum
  calc
    (∑ j ∈ Finset.range (n + 2), |b n ((j : ℤ) - 1) - b n (j : ℤ)|) =
        ∑ j ∈ Finset.range (n + 2), |shifted n j - shifted n (j + 1)| := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [b_prev n j, b_current n j]
    _ = 2 * ((2 : ℝ) ^ n)⁻¹ * (n.choose (n / 2) : ℝ) := by
      rw [hsum, shifted_end n]
      change 2 * mass n (n / 2) - 0 - 0 = _
      unfold mass
      ring

-- Kernel dependency queries. Run this file to obtain their actual output.
#print axioms b_zero_of_gt
#print axioms choose_step_up
#print axioms choose_step_down
#print axioms shifted_up
#print axioms shifted_down
#print axioms variation_prefix
#print axioms total_variation

end BinomialTV
