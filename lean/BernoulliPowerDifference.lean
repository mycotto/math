import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real power-difference bound

Scope: the real scalar inequality requested from §3 of *Bernoulli Moments of
Plane Branches*, DOI 10.5281/zenodo.24822374. No centered sine sums.

The adjacent-exponent identity is first proved with an index shift, so that
it does not require natural-number subtraction in the induction.
-/

set_option autoImplicit false

namespace BernoulliPowerDifference

/-- Order of nonnegative real powers, proved directly by induction. -/
private theorem pow_order (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (k : ℕ) : b ^ k ≤ a ^ k := by
  have ha : 0 ≤ a := hb.trans hba
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ b k, pow_succ a k]
      exact mul_le_mul ih hba hb (pow_nonneg ha k)

/-- The adjacent-exponent identity, indexed from zero. It is algebraic and
needs only `a + b = 1`, not positivity or order. -/
theorem adjacent_pow_sub (a b : ℝ) (hsum : a + b = 1) (k : ℕ) :
    (a ^ (k + 1) - b ^ (k + 1)) - (a ^ (k + 2) - b ^ (k + 2)) =
      a * b * (a ^ k - b ^ k) := by
  have ha : 1 - a = b := by linarith only [hsum]
  have hb : 1 - b = a := by linarith only [hsum]
  calc
    _ = a ^ (k + 1) * (1 - a) - b ^ (k + 1) * (1 - b) := by
      change (a ^ (k + 1) - b ^ (k + 1)) -
        (a ^ ((k + 1) + 1) - b ^ ((k + 1) + 1)) = _
      rw [pow_succ a (k + 1), pow_succ b (k + 1)]
      ring
    _ = _ := by
      rw [ha, hb, pow_succ a k, pow_succ b k]
      ring

/-- The same identity in the original positive-index form. -/
theorem adjacent_pow_sub_of_one_le (a b : ℝ) (hsum : a + b = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    (a ^ n - b ^ n) - (a ^ (n + 1) - b ^ (n + 1)) =
      a * b * (a ^ (n - 1) - b ^ (n - 1)) := by
  cases n with
  | zero => omega
  | succ k =>
      have hk : Nat.succ k - 1 = k := by omega
      rw [hk]
      exact adjacent_pow_sub a b hsum k

/-- The positive-index sequence of power differences is nonincreasing. -/
theorem pow_sub_succ_le (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (hsum : a + b = 1) (k : ℕ) :
    a ^ (k + 2) - b ^ (k + 2) ≤ a ^ (k + 1) - b ^ (k + 1) := by
  have ha : 0 ≤ a := hb.trans hba
  apply sub_nonneg.mp
  rw [adjacent_pow_sub a b hsum k]
  exact mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (pow_order a b hb hba k))

/-- Equality at exponent two, including the boundary cases. -/
theorem pow_sub_two_eq (a b : ℝ) (hsum : a + b = 1) :
    a ^ 2 - b ^ 2 = a - b := by
  calc
    a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    _ = a - b := by rw [hsum, mul_one]

/-- Main non-strict inequality for every natural exponent at least one. -/
theorem pow_sub_le (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a)
    (hsum : a + b = 1) (n : ℕ) (hn : 1 ≤ n) :
    a ^ n - b ^ n ≤ a - b := by
  have h : ∀ k : ℕ, a ^ (k + 1) - b ^ (k + 1) ≤ a - b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        exact (pow_sub_succ_le a b hb hba hsum k).trans ih
  cases n with
  | zero => omega
  | succ k => exact h k

/-- The first strict drop occurs between exponents two and three. -/
theorem pow_sub_three_lt_two (a b : ℝ) (hb : 0 < b) (hba : b < a)
    (hsum : a + b = 1) :
    a ^ 3 - b ^ 3 < a ^ 2 - b ^ 2 := by
  have ha : 0 < a := hb.trans hba
  have hprod : 0 < a * b * (a - b) :=
    mul_pos (mul_pos ha hb) (sub_pos.mpr hba)
  apply sub_pos.mp
  rw [adjacent_pow_sub a b hsum 1]
  simpa only [pow_one] using hprod

/-- Main strict inequality, with all requested strict hypotheses. -/
theorem pow_sub_lt (a b : ℝ) (hb : 0 < b) (hba : b < a)
    (hsum : a + b = 1) (n : ℕ) (hn : 3 ≤ n) :
    a ^ n - b ^ n < a - b := by
  have hbase : a ^ 3 - b ^ 3 < a - b := by
    calc
      a ^ 3 - b ^ 3 < a ^ 2 - b ^ 2 := pow_sub_three_lt_two a b hb hba hsum
      _ = a - b := pow_sub_two_eq a b hsum
  have h : ∀ k : ℕ, a ^ (k + 3) - b ^ (k + 3) < a - b := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
        exact (pow_sub_succ_le a b hb.le hba.le hsum (k + 2)).trans_lt ih
  have hk : n - 3 + 3 = n := by omega
  simpa only [hk] using h (n - 3)

-- Audit commands: their actual output must be obtained from Lean.
#print axioms adjacent_pow_sub
#print axioms adjacent_pow_sub_of_one_le
#print axioms pow_sub_succ_le
#print axioms pow_sub_two_eq
#print axioms pow_sub_le
#print axioms pow_sub_three_lt_two
#print axioms pow_sub_lt

end BernoulliPowerDifference
