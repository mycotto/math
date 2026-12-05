import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Coefficientwise lower bound for the cube in §3 of DOI 10.5281/zenodo.24837418. -/
namespace YomdinCubeBound

open scoped BigOperators

-- Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

theorem powerSeries_coeff_mul_range (f g : PowerSeries ℝ) (k : ℕ) :
    PowerSeries.coeff k (f * g) =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i f * PowerSeries.coeff (k - i) g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i f * PowerSeries.coeff j g) k]

theorem powerSeries_coeff_square_lower
    (r : PowerSeries ℝ)
    (hr : ∀ i, (2 : ℝ) ≤ PowerSeries.coeff i r)
    (k : ℕ) :
    4 * ((k + 1 : ℕ) : ℝ) ≤ PowerSeries.coeff k (r ^ 2) := by
  calc
    4 * ((k + 1 : ℕ) : ℝ) =
        ∑ i ∈ Finset.range (k + 1), (4 : ℝ) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i r * PowerSeries.coeff (k - i) r := by
        apply Finset.sum_le_sum
        intro i hi
        have hleft := hr i
        have hright := hr (k - i)
        have hleft0 : 0 ≤ PowerSeries.coeff i r := by linarith
        have hmul := mul_le_mul hleft hright (by norm_num) hleft0
        nlinarith
    _ = PowerSeries.coeff k (r ^ 2) := by
        rw [pow_two]
        exact (powerSeries_coeff_mul_range r r k).symm

theorem sum_tail_linear (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      (8 : ℝ) * ((k - i + 1 : ℕ) : ℝ)) =
      4 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
  induction k with
  | zero =>
      norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have htop :
          (8 : ℝ) * (((k + 1) - (k + 1) + 1 : ℕ) : ℝ) = 8 := by
        norm_num
      rw [htop]
      have hsum :
          (∑ i ∈ Finset.range (k + 1),
            (8 : ℝ) * (((k + 1) - i + 1 : ℕ) : ℝ)) =
          (∑ i ∈ Finset.range (k + 1),
            (8 : ℝ) * ((k - i + 1 : ℕ) : ℝ)) +
            8 * ((k + 1 : ℕ) : ℝ) := by
        calc
          _ = ∑ i ∈ Finset.range (k + 1),
                ((8 : ℝ) * (((k - i + 1 : ℕ) : ℝ)) + 8) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hi' : i ≤ k := by
                    have hx := Finset.mem_range.mp hi
                    omega
                  have hsub : (k + 1) - i = (k - i) + 1 := by omega
                  rw [hsub]
                  push_cast
                  ring
          _ = _ := by
              rw [Finset.sum_add_distrib]
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
      rw [hsum, ih]
      push_cast
      ring

theorem powerSeries_coeff_cube_lower
    (r : PowerSeries ℝ)
    (hr : ∀ i, (2 : ℝ) ≤ PowerSeries.coeff i r)
    (k : ℕ) :
    4 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤
      PowerSeries.coeff k (r ^ 3) := by
  have hpow : r * r ^ 2 = r ^ 3 := by ring
  calc
    4 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) =
        ∑ i ∈ Finset.range (k + 1),
          (8 : ℝ) * ((k - i + 1 : ℕ) : ℝ) :=
      (sum_tail_linear k).symm
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i r * PowerSeries.coeff (k - i) (r ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hleft := hr i
        have hright := powerSeries_coeff_square_lower r hr (k - i)
        have hleft0 : 0 ≤ PowerSeries.coeff i r := by linarith
        have hmul :=
          mul_le_mul hleft hright (by positivity) hleft0
        nlinarith
    _ = PowerSeries.coeff k (r ^ 3) := by
        calc
          _ = PowerSeries.coeff k (r * r ^ 2) :=
            (powerSeries_coeff_mul_range r (r ^ 2) k).symm
          _ = PowerSeries.coeff k (r ^ 3) := by rw [hpow]

theorem cubic_coeff_lower_by_L
    (Q : PowerSeries ℝ) (n : ℝ)
    (h0 : PowerSeries.coeff 0 Q = n)
    (hn : 0 ≤ n)
    (hpos : ∀ i, 0 < i → (2 : ℝ) ≤ PowerSeries.coeff i Q)
    (L : ℕ) :
    6 * n ^ 2 + 12 * n * (L : ℝ) +
        4 * (L : ℝ) * ((L : ℝ) - 1) ≤
      PowerSeries.coeff (L + 1) (Q ^ 3) := by
  let R : PowerSeries ℝ :=
    PowerSeries.mk fun i => PowerSeries.coeff (i + 1) Q

  have hconst : PowerSeries.constantCoeff Q = n := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply Q]
    exact h0

  have hsplit : Q = PowerSeries.X * R + PowerSeries.C n := by
    simpa [R, hconst] using PowerSeries.eq_X_mul_shift_add_const Q

  have hR : ∀ i, (2 : ℝ) ≤ PowerSeries.coeff i R := by
    intro i
    simpa [R] using hpos (i + 1) (by omega)

  have hC3 : PowerSeries.C (3 : ℝ) = (3 : PowerSeries ℝ) := by
    simpa only [Nat.cast_ofNat] using (map_natCast (PowerSeries.C : ℝ →+* PowerSeries ℝ) 3)

  have hsc1 :
      (3 : PowerSeries ℝ) * (PowerSeries.C n) ^ 2 =
        PowerSeries.C (3 * n ^ 2) := by
    rw [← hC3, ← map_pow, ← map_mul]

  have hsc2 :
      (3 : PowerSeries ℝ) * PowerSeries.C n =
        PowerSeries.C (3 * n) := by
    rw [← hC3, ← map_mul]

  have hCpow3 :
      (PowerSeries.C n) ^ 3 = PowerSeries.C (n ^ 3) := by
    rw [← map_pow]

  have hXsq :
      (PowerSeries.X * R) ^ 2 =
        PowerSeries.X ^ 2 * R ^ 2 := by ring

  have hXcube :
      (PowerSeries.X * R) ^ 3 =
        PowerSeries.X ^ 3 * R ^ 3 := by ring

  have hcube :
      Q ^ 3 =
        PowerSeries.C (n ^ 3) +
          PowerSeries.C (3 * n ^ 2) * (PowerSeries.X * R) +
          PowerSeries.C (3 * n) * (PowerSeries.X ^ 2 * R ^ 2) +
          PowerSeries.X ^ 3 * R ^ 3 := by
    have hbase :
        Q ^ 3 =
          (PowerSeries.C n) ^ 3 +
            (3 : PowerSeries ℝ) * (PowerSeries.C n) ^ 2 *
              (PowerSeries.X * R) +
            (3 : PowerSeries ℝ) * PowerSeries.C n *
              (PowerSeries.X * R) ^ 2 +
            (PowerSeries.X * R) ^ 3 := by
      rw [hsplit]
      ring
    calc
      Q ^ 3 =
          (PowerSeries.C n) ^ 3 +
            (3 : PowerSeries ℝ) * (PowerSeries.C n) ^ 2 *
              (PowerSeries.X * R) +
            (3 : PowerSeries ℝ) * PowerSeries.C n *
              (PowerSeries.X * R) ^ 2 +
            (PowerSeries.X * R) ^ 3 := hbase
      _ = _ := by rw [hCpow3, hsc1, hsc2, hXsq, hXcube]

  have hcoef :
      PowerSeries.coeff (L + 1) (Q ^ 3) =
        3 * n ^ 2 * PowerSeries.coeff L R +
          3 * n *
            (if 2 ≤ L + 1 then
              PowerSeries.coeff ((L + 1) - 2) (R ^ 2) else 0) +
          (if 3 ≤ L + 1 then
            PowerSeries.coeff ((L + 1) - 3) (R ^ 3) else 0) := by
    rw [hcube]
    simp only [map_add, PowerSeries.coeff_C, Nat.add_one_ne_zero, if_false, zero_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']

  have hbase (i : ℕ) :
      6 * n ^ 2 ≤ 3 * n ^ 2 * PowerSeries.coeff i R := by
    have hfac : 0 ≤ 3 * n ^ 2 := by positivity
    calc
      6 * n ^ 2 = (3 * n ^ 2) * 2 := by ring
      _ ≤ (3 * n ^ 2) * PowerSeries.coeff i R :=
        mul_le_mul_of_nonneg_left (hR i) hfac

  by_cases hL0 : L = 0
  · subst L
    have heq :
        PowerSeries.coeff 1 (Q ^ 3) =
          3 * n ^ 2 * PowerSeries.coeff 0 R := by
      simpa using hcoef
    rw [heq]
    simpa using hbase 0
  · by_cases hL1 : L = 1
    · subst L
      have heq :
          PowerSeries.coeff 2 (Q ^ 3) =
            3 * n ^ 2 * PowerSeries.coeff 1 R +
              3 * n * PowerSeries.coeff 0 (R ^ 2) := by
        simpa using hcoef
      have hsq := powerSeries_coeff_square_lower R hR 0
      have hsq0 : (4 : ℝ) ≤ PowerSeries.coeff 0 (R ^ 2) := by
        simpa using hsq
      have hfac : 0 ≤ 3 * n := by positivity
      have hterm :
          12 * n ≤ 3 * n * PowerSeries.coeff 0 (R ^ 2) := by
        calc
          12 * n = (3 * n) * 4 := by ring
          _ ≤ (3 * n) * PowerSeries.coeff 0 (R ^ 2) :=
            mul_le_mul_of_nonneg_left hsq0 hfac
      rw [heq]
      simpa using add_le_add (hbase 1) hterm
    · have hL2 : 2 ≤ L := by omega
      have hcond2 : 2 ≤ L + 1 := by omega
      have hcond3 : 3 ≤ L + 1 := by omega
      have hsub2 : (L + 1) - 2 = L - 1 := by omega
      have hsub3 : (L + 1) - 3 = L - 2 := by omega
      have heq :
          PowerSeries.coeff (L + 1) (Q ^ 3) =
            3 * n ^ 2 * PowerSeries.coeff L R +
              3 * n * PowerSeries.coeff (L - 1) (R ^ 2) +
              PowerSeries.coeff (L - 2) (R ^ 3) := by
        simpa [hcond2, hcond3, hsub2, hsub3] using hcoef
      have hsub1' : (L - 1) + 1 = L := by omega
      have hsq := powerSeries_coeff_square_lower R hR (L - 1)
      have hsqL :
          4 * (L : ℝ) ≤ PowerSeries.coeff (L - 1) (R ^ 2) := by
        rw [hsub1'] at hsq
        exact hsq
      have hsubC1 : (L - 2) + 1 = L - 1 := by omega
      have hsubC2 : (L - 2) + 2 = L := by omega
      have hcubeR := powerSeries_coeff_cube_lower R hR (L - 2)
      have hcubeL :
          4 * ((L - 1 : ℕ) : ℝ) * (L : ℝ) ≤
            PowerSeries.coeff (L - 2) (R ^ 3) := by
        rw [hsubC1, hsubC2] at hcubeR
        exact hcubeR
      have hcastSub :
          ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      have hterm2 :
          12 * n * (L : ℝ) ≤
            3 * n * PowerSeries.coeff (L - 1) (R ^ 2) := by
        calc
          12 * n * (L : ℝ) = (3 * n) * (4 * (L : ℝ)) := by ring
          _ ≤ (3 * n) * PowerSeries.coeff (L - 1) (R ^ 2) :=
            mul_le_mul_of_nonneg_left hsqL (by positivity)
      have hterm3 :
          4 * (L : ℝ) * ((L : ℝ) - 1) ≤
            PowerSeries.coeff (L - 2) (R ^ 3) := by
        calc
          4 * (L : ℝ) * ((L : ℝ) - 1) =
              4 * ((L - 1 : ℕ) : ℝ) * (L : ℝ) := by
                rw [← hcastSub]
                ring
          _ ≤ PowerSeries.coeff (L - 2) (R ^ 3) := hcubeL
      have hsum :
          6 * n ^ 2 + 12 * n * (L : ℝ) +
              4 * (L : ℝ) * ((L : ℝ) - 1) ≤
            3 * n ^ 2 * PowerSeries.coeff L R +
              3 * n * PowerSeries.coeff (L - 1) (R ^ 2) +
              PowerSeries.coeff (L - 2) (R ^ 3) := by
        exact add_le_add (add_le_add (hbase L) hterm2) hterm3
      rw [heq]
      exact hsum

theorem cubic_coeff_lower_bound
    (Q : PowerSeries ℝ) (n : ℝ)
    (h0 : PowerSeries.coeff 0 Q = n)
    (hn : 0 ≤ n)
    (hpos : ∀ i, 0 < i → (2 : ℝ) ≤ PowerSeries.coeff i Q)
    (k : ℕ) (hk : 1 ≤ k) :
    6 * n ^ 2 + 12 * n * ((k - 1 : ℕ) : ℝ) +
        4 * ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1) ≤
      PowerSeries.coeff k (Q ^ 3) := by
  simpa [Nat.sub_add_cancel hk] using
    cubic_coeff_lower_by_L Q n h0 hn hpos (k - 1)

#print axioms cubic_coeff_lower_bound

end YomdinCubeBound
