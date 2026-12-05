import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! High-order scalar comparison in §3 of DOI 10.5281/zenodo.24837418. -/
namespace YomdinCoefficientLowerBound

theorem nat_power_bound (j : ℕ) (hj : 2 ≤ j) :
    2 ^ (2 * j) + 1 ≤ 3 ^ (2 * j - 1) := by
  have hgen : ∀ n : ℕ, 4 ≤ n → 2 ^ n + 1 ≤ 3 ^ (n - 1) := by
    intro n
    induction n with
    | zero =>
        intro hn
        omega
    | succ n ih =>
        intro hn
        by_cases hn4 : 4 ≤ n
        · have hh := ih hn4
          have hpow2 : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := by
            rw [pow_succ]
          have hnsub : (n + 1) - 1 = (n - 1) + 1 := by
            omega
          have hpow3 : (3 : ℕ) ^ ((n + 1) - 1) = 3 ^ (n - 1) * 3 := by
            calc
              3 ^ ((n + 1) - 1) = 3 ^ ((n - 1) + 1) := by rw [hnsub]
              _ = 3 ^ (n - 1) * 3 := by rw [pow_succ]
          rw [hpow2, hpow3]
          have hb : 0 < (3 : ℕ) ^ (n - 1) := by positivity
          nlinarith
        · have hn_eq : n = 3 := by omega
          subst n
          norm_num
  have hsize : 4 ≤ 2 * j := by omega
  exact hgen (2 * j) hsize

theorem real_coefficient_lower_bound
    (j : ℕ) (m z : ℝ) (hj : 2 ≤ j) (hm : 3 ≤ m)
    (hz : 1 + 1 / (2 : ℝ) ^ (2 * j) ≤ z) :
    2 * z * (1 - 1 / m ^ (2 * j - 1)) ≥ 2 := by
  let a : ℝ := (2 : ℝ) ^ (2 * j)
  let d : ℝ := m ^ (2 * j - 1)

  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hm0 : 0 ≤ m := by linarith
  have hnat := nat_power_bound j hj
  have hcast : (2 : ℝ) ^ (2 * j) + 1 ≤ (3 : ℝ) ^ (2 * j - 1) := by
    exact_mod_cast hnat

  have hpow_mono : ∀ q : ℕ, (3 : ℝ) ^ q ≤ m ^ q := by
    intro q
    induction q with
    | zero =>
        simp
    | succ q ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hm (by norm_num) (by positivity)

  have hden : a + 1 ≤ d := by
    dsimp [a, d]
    exact le_trans hcast (hpow_mono (2 * j - 1))

  have hd : 0 < d := by
    dsimp [d]
    positivity
  have ha1 : a + 1 ≠ 0 := ne_of_gt (by linarith)
  have hrec : 1 / d ≤ 1 / (a + 1) := by
    gcongr

  have hfactor_eq : a / (a + 1) = 1 - 1 / (a + 1) := by
    field_simp [ne_of_gt ha, ha1]
    ring
  have hfactor : a / (a + 1) ≤ 1 - 1 / d := by
    rw [hfactor_eq]
    linarith
  have hfactor_nonneg : 0 ≤ a / (a + 1) := by positivity
  have hz_nonneg : 0 ≤ z := by
    have : 0 < 1 + 1 / a := by positivity
    linarith

  have hproduct :
      (1 + 1 / a) * (a / (a + 1)) = 1 := by
    field_simp [ne_of_gt ha, ha1]
  have hproduct_le :
      (1 + 1 / a) * (a / (a + 1)) ≤ z * (1 - 1 / d) :=
    le_trans
      (mul_le_mul_of_nonneg_right hz hfactor_nonneg)
      (mul_le_mul_of_nonneg_left hfactor hz_nonneg)

  calc
    (2 : ℝ) = 2 * ((1 + 1 / a) * (a / (a + 1))) := by rw [hproduct, mul_one]
    _ ≤ 2 * (z * (1 - 1 / d)) :=
      mul_le_mul_of_nonneg_left hproduct_le (by norm_num)
    _ = 2 * z * (1 - 1 / d) := by ring

#print axioms nat_power_bound
#print axioms real_coefficient_lower_bound

end YomdinCoefficientLowerBound
