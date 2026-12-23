-- Target: Lean 4.33.1
-- Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- Bernoulli inequality `(1 + u)^n ≥ 1 + n * u` for `u ≥ -1`. -/
private lemma real_bernoulli (u : ℝ) (hu : -1 ≤ u) (n : ℕ) :
    1 + (n : ℝ) * u ≤ (1 + u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1u : 0 ≤ 1 + u := by linarith
    have hmul : (1 + (n : ℝ) * u) * (1 + u) ≤ (1 + u) ^ n * (1 + u) :=
      mul_le_mul_of_nonneg_right ih h1u
    have hsq : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    push_cast
    calc
      1 + ((n : ℝ) + 1) * u ≤ (1 + (n : ℝ) * u) * (1 + u) := by linarith
      _ ≤ (1 + u) ^ n * (1 + u) := hmul
      _ = (1 + u) ^ (n + 1) := by rw [pow_succ]

/-- Section 2 (JAMES-05) unimodality of the step profile `t ↦ (1 - t) * t ^ n`
on `[0, 1]`: monotone on `[0, n / (n + 1)]` and antitone on `[n / (n + 1), 1]`. -/
theorem james_power_step_unimodal (n : ℕ) (hn : 1 ≤ n) :
    MonotoneOn (fun t : ℝ => (1 - t) * t ^ n)
      (Set.Icc 0 ((n : ℝ) / ((n : ℝ) + 1))) ∧
    AntitoneOn (fun t : ℝ => (1 - t) * t ^ n)
      (Set.Icc ((n : ℝ) / ((n : ℝ) + 1)) 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpeak_pos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hn1_pos
  refine ⟨?_, ?_⟩
  · intro s hs t ht hst
    dsimp only
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : (1 - (0 : ℝ)) * (0 : ℝ) ^ n = 0 := by
        cases n with
        | zero => omega
        | succ k => simp
      rw [h0]
      have ht1 : 0 ≤ 1 - t := by
        have hle1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
          (div_le_one hn1_pos).mpr (by linarith)
        linarith [ht.2]
      exact mul_nonneg ht1 (pow_nonneg ht.1 n)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hu : -1 ≤ (t - s) / s := by
        have : 0 ≤ (t - s) / s := div_nonneg (sub_nonneg.mpr hst) hs_pos.le
        linarith
      have hbern : 1 + (n : ℝ) * ((t - s) / s) ≤ (1 + (t - s) / s) ^ n :=
        real_bernoulli _ hu n
      have hdiv_eq : 1 + (t - s) / s = t / s := by
        field_simp [hs_pos.ne']
        ring
      rw [hdiv_eq] at hbern
      have ht1 : 0 ≤ 1 - t := by
        have hle1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
          (div_le_one hn1_pos).mpr (by linarith)
        linarith [ht.2]
      have hmul := mul_le_mul_of_nonneg_left hbern (mul_nonneg ht1 (pow_nonneg hs_pos.le n))
      have hspow_ne : s ^ n ≠ 0 := pow_ne_zero n hs_pos.ne'
      have hkey : (1 - s) * s ^ n ≤ (1 - t) * s ^ n * (1 + (n : ℝ) * ((t - s) / s)) := by
        have hpow_split : s ^ n = s ^ (n - 1) * s := by
          cases n with
          | zero => omega
          | succ k => simp [pow_succ]
        have hdiff : 0 ≤ (t - s) * ((n : ℝ) - ((n : ℝ) + 1) * t) :=
          mul_nonneg (sub_nonneg.mpr hst) (by linarith [(le_div_iff₀ hn1_pos).mp ht.2])
        have hsq : 0 ≤ (t - s) ^ 2 := sq_nonneg (t - s)
        have hlin : (1 - s) * s ≤ (1 - t) * (s + (n : ℝ) * (t - s)) := by linarith
        have hlin_mul := mul_le_mul_of_nonneg_left hlin (pow_nonneg hs_pos.le (n - 1))
        calc
          (1 - s) * s ^ n = s ^ (n - 1) * ((1 - s) * s) := by rw [hpow_split]; ring
          _ ≤ s ^ (n - 1) * ((1 - t) * (s + (n : ℝ) * (t - s))) := hlin_mul
          _ = (1 - t) * s ^ n * (1 + (n : ℝ) * ((t - s) / s)) := by
            rw [hpow_split]
            field_simp [hs_pos.ne']
      calc
        (1 - s) * s ^ n ≤ (1 - t) * s ^ n * (1 + (n : ℝ) * ((t - s) / s)) := hkey
        _ ≤ (1 - t) * s ^ n * (t / s) ^ n := hmul
        _ = (1 - t) * t ^ n := by
          rw [div_pow]
          field_simp [hspow_ne]
  · intro s hs t ht hst
    dsimp only
    have ht_pos : 0 < t := lt_of_lt_of_le hpeak_pos hs.1 |>.trans_le hst
    have hs_nonneg : 0 ≤ s := le_trans hpeak_pos.le hs.1
    have hu : -1 ≤ (s - t) / t := by
      have h1 : 0 ≤ s / t := div_nonneg hs_nonneg ht_pos.le
      have h2 : (s - t) / t = s / t - 1 := by
        field_simp [ht_pos.ne']
      linarith
    have hbern : 1 + (n : ℝ) * ((s - t) / t) ≤ (1 + (s - t) / t) ^ n :=
      real_bernoulli _ hu n
    have hdiv_eq : 1 + (s - t) / t = s / t := by
      field_simp [ht_pos.ne']
      ring
    rw [hdiv_eq] at hbern
    have hs1 : 0 ≤ 1 - s := by linarith [hst, ht.2]
    have hmul := mul_le_mul_of_nonneg_left hbern (mul_nonneg hs1 (pow_nonneg ht_pos.le n))
    have htpow_ne : t ^ n ≠ 0 := pow_ne_zero n ht_pos.ne'
    have hkey : (1 - t) * t ^ n ≤ (1 - s) * t ^ n * (1 + (n : ℝ) * ((s - t) / t)) := by
      have hpow_split : t ^ n = t ^ (n - 1) * t := by
        cases n with
        | zero => omega
        | succ k => simp [pow_succ]
      have hdiff : 0 ≤ (t - s) * (((n : ℝ) + 1) * s - (n : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hst) (by linarith [(div_le_iff₀ hn1_pos).mp hs.1])
      have hsq : 0 ≤ (t - s) ^ 2 := sq_nonneg (t - s)
      have hlin : (1 - t) * t ≤ (1 - s) * (t + (n : ℝ) * (s - t)) := by linarith
      have hlin_mul := mul_le_mul_of_nonneg_left hlin (pow_nonneg ht_pos.le (n - 1))
      calc
        (1 - t) * t ^ n = t ^ (n - 1) * ((1 - t) * t) := by rw [hpow_split]; ring
        _ ≤ t ^ (n - 1) * ((1 - s) * (t + (n : ℝ) * (s - t))) := hlin_mul
        _ = (1 - s) * t ^ n * (1 + (n : ℝ) * ((s - t) / t)) := by
          rw [hpow_split]
          field_simp [ht_pos.ne']
    calc
      (1 - t) * t ^ n ≤ (1 - s) * t ^ n * (1 + (n : ℝ) * ((s - t) / t)) := hkey
      _ ≤ (1 - s) * t ^ n * (s / t) ^ n := hmul
      _ = (1 - s) * s ^ n := by
        rw [div_pow]
        field_simp [htpow_ne]

/-- Section 2 (JAMES-05) of `james-space-fixed-point.tex`:
For every `n ≥ 1` and `t ∈ [0, 1]`, the step profile `(1 - t) * t ^ n`
attains its maximum `n ^ n / (n + 1) ^ (n + 1)` at `t = n / (n + 1)`. -/
theorem james_power_step_peak (n : ℕ) (hn : 1 ≤ n) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * t ^ n ≤ (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) ∧
    (1 - (n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n =
      (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpeak_nonneg : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := (div_pos hn_pos hn1_pos).le
  have hpeak_eq :
      (1 - (n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n =
        (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) := by
    have hsub : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp [hn1_pos.ne']
      ring
    rw [hsub, div_pow, pow_succ']
    field_simp [hn1_pos.ne']
  have hpeak_mem_L : (n : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) ((n : ℝ) / ((n : ℝ) + 1)) :=
    ⟨hpeak_nonneg, le_rfl⟩
  have hpeak_mem_R : (n : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc ((n : ℝ) / ((n : ℝ) + 1)) (1 : ℝ) :=
    ⟨le_rfl, (div_le_one hn1_pos).mpr (by linarith)⟩
  obtain ⟨hmono, hanti⟩ := james_power_step_unimodal n hn
  refine ⟨?_, hpeak_eq⟩
  intro t ht
  rw [← hpeak_eq]
  rcases le_total t ((n : ℝ) / ((n : ℝ) + 1)) with hle | hge
  · exact hmono ⟨ht.1, hle⟩ hpeak_mem_L hle
  · exact hanti hpeak_mem_R ⟨hge, ht.2⟩ hge

#print axioms james_power_step_peak
#print axioms james_power_step_unimodal
