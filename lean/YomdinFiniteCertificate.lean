import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The discrete positivity certificate in §4 of DOI 10.5281/zenodo.24837418.
This file assumes the second-difference bound; it does not prove the spectral estimate. -/

namespace YomdinFiniteCertificate

noncomputable section

def forwardDiff (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  A (i + 1) - A i

theorem exists_tail_nonneg_forwardDiff
    (A : ℕ → ℝ) (K : ℕ)
    (hsecond : ∀ i, K ≤ i →
      4 ≤ forwardDiff A (i + 1) - forwardDiff A i) :
    ∃ i, K ≤ i ∧ 0 ≤ forwardDiff A i := by
  let Δ := forwardDiff A
  have hlinear : ∀ m : ℕ, Δ K + (m : ℝ) * 4 ≤ Δ (K + m) := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        have hKm : K ≤ K + m := by omega
        have hsec : 4 ≤ Δ ((K + m) + 1) - Δ (K + m) := by
          simpa [Δ] using hsecond (K + m) hKm
        have hidx : K + Nat.succ m = (K + m) + 1 := by omega
        have hstep : Δ (K + Nat.succ m) ≥ Δ (K + m) + 4 := by
          rw [hidx]
          linarith
        calc
          Δ K + (Nat.succ m : ℝ) * 4
              = Δ K + (m : ℝ) * 4 + 4 := by
                  push_cast
                  ring
          _ ≤ Δ (K + m) + 4 := by linarith
          _ ≤ Δ (K + Nat.succ m) := hstep
  obtain ⟨m, hm⟩ := exists_nat_gt (-Δ K / 4)
  have hnonneg : 0 ≤ Δ (K + m) := by
    nlinarith [hlinear m, hm]
  exact ⟨K + m, by omega, hnonneg⟩

theorem sequence_chain_antitone
    (A : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → A (i + 1) ≤ A i) :
    A b ≤ A a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hstep' := hstep (a + d) (by omega) (by omega)
      calc
        A (a + Nat.succ d) = A ((a + d) + 1) := by rfl
        _ ≤ A (a + d) := by simpa using hstep'
        _ ≤ A a := ih (by omega) (fun i hai hid => hstep i hai (by omega))

theorem sequence_chain_monotone
    (A : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → A i ≤ A (i + 1)) :
    A a ≤ A b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hstep' := hstep (a + d) (by omega)
      have hidx : a + Nat.succ d = (a + d) + 1 := by omega
      calc
        A a ≤ A (a + d) := ih (by omega)
        _ ≤ A (a + Nat.succ d) := by simpa [hidx] using hstep'

noncomputable def firstNonnegativeForwardDiffIndex
    (A : ℕ → ℝ) (K : ℕ)
    (hsecond : ∀ i, K ≤ i →
      4 ≤ forwardDiff A (i + 1) - forwardDiff A i) : ℕ := by
  classical
  exact Nat.find (exists_tail_nonneg_forwardDiff A K hsecond)

theorem discrete_tail_minimum_and_positivity
    (A : ℕ → ℝ) (K : ℕ)
    (hsecond : ∀ i, K ≤ i →
      4 ≤ forwardDiff A (i + 1) - forwardDiff A i) :
    ∃ j : ℕ,
      j = firstNonnegativeForwardDiffIndex A K hsecond ∧
      (∀ n, K ≤ n → A j ≤ A n) ∧
      ((∀ n, 0 < A n) ↔ ((∀ i, i ≤ K → 0 < A i) ∧ 0 < A j)) := by
  classical
  let Δ := forwardDiff A
  let hex := exists_tail_nonneg_forwardDiff A K hsecond
  let j := Nat.find hex

  have hj : K ≤ j ∧ 0 ≤ Δ j := by
    simpa [j, Δ] using (Nat.find_spec hex)

  have hΔmono : ∀ i m, K ≤ i → i ≤ m → Δ i ≤ Δ m := by
    intro i m hi
    induction m with
    | zero =>
        intro him
        have hi0 : i = 0 := by omega
        subst i
        exact le_rfl
    | succ m ih =>
        intro him
        by_cases hieq : i = m + 1
        · simp [hieq]
        · have him' : i ≤ m := by omega
          have hprev : Δ i ≤ Δ m := ih him'
          have hKm : K ≤ m := by omega
          have hsec : 4 ≤ Δ (m + 1) - Δ m := by
            simpa [Δ] using hsecond m hKm
          have hstep : Δ m ≤ Δ (m + 1) := by linarith
          exact le_trans hprev hstep

  have hΔafter : ∀ i, j ≤ i → 0 ≤ Δ i := by
    intro i hji
    exact le_trans hj.2 (hΔmono j i hj.1 hji)

  have hΔbefore : ∀ i, K ≤ i → i < j → Δ i < 0 := by
    intro i hKi hij
    have hmin : ¬ (K ≤ i ∧ 0 ≤ Δ i) := by
      have hlt : i < Nat.find hex := by
        simpa [j] using hij
      have hnot := Nat.find_min hex hlt
      simpa [Δ] using hnot
    exact lt_of_not_ge (fun hi => hmin ⟨hKi, hi⟩)

  have hdown : ∀ i, K ≤ i → i < j → A (i + 1) ≤ A i := by
    intro i hKi hij
    have hneg := hΔbefore i hKi hij
    change A (i + 1) - A i < 0 at hneg
    linarith

  have hup : ∀ i, j ≤ i → A i ≤ A (i + 1) := by
    intro i hji
    have hnonneg := hΔafter i hji
    change A (i + 1) - A i ≥ 0 at hnonneg
    linarith

  have hbefore : ∀ n, K ≤ n → n < j → A j ≤ A n := by
    intro n hnK hnj
    exact sequence_chain_antitone A (Nat.le_of_lt hnj)
      (fun i hni hij => hdown i (le_trans hnK hni) hij)

  have hafter : ∀ n, j ≤ n → A j ≤ A n := by
    intro n hjn
    exact sequence_chain_monotone A hjn (fun i hji => hup i hji)

  have hminimum : ∀ n, K ≤ n → A j ≤ A n := by
    intro n hnK
    by_cases hnj : n < j
    · exact hbefore n hnK hnj
    · exact hafter n (by omega)

  refine ⟨j, ?_, hminimum, ?_⟩
  · dsimp [j, hex, firstNonnegativeForwardDiffIndex]
  · constructor
    · intro hall
      exact ⟨fun i hi => hall i, hall j⟩
    · rintro ⟨hfinite, hjpos⟩ n
      by_cases hnK : n ≤ K
      · exact hfinite n hnK
      · have hKn : K ≤ n := by omega
        exact lt_of_lt_of_le hjpos (hminimum n hKn)

#print axioms exists_tail_nonneg_forwardDiff
#print axioms sequence_chain_antitone
#print axioms sequence_chain_monotone
#print axioms firstNonnegativeForwardDiffIndex
#print axioms discrete_tail_minimum_and_positivity

end
end YomdinFiniteCertificate

/-! Scalar truncation threshold in §4 of DOI 10.5281/zenodo.24837418. -/
namespace YomdinTruncation

-- Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

def truncationK (μ d : ℕ) : ℕ :=
  3 * d + Nat.clog 3 (1 + μ)

theorem integer_truncation_lower_bound
    (μ d k : ℕ) (hk : truncationK μ d ≤ k) :
    27 ^ d * (1 + μ) ≤ 3 ^ k := by
  have hclog : 1 + μ ≤ 3 ^ Nat.clog 3 (1 + μ) :=
    Nat.le_pow_clog (by norm_num) (1 + μ)
  have hmul := Nat.mul_le_mul_left (27 ^ d) hclog
  have hexp : 3 * d + Nat.clog 3 (1 + μ) ≤ k := by
    simpa [truncationK] using hk
  calc
    27 ^ d * (1 + μ) ≤ 27 ^ d * 3 ^ Nat.clog 3 (1 + μ) := hmul
    _ = 3 ^ (3 * d + Nat.clog 3 (1 + μ)) := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_add]
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hexp

theorem scalar_truncation_lower_bound
    (μ d k : ℕ) (hd : 2 ≤ d) (hk : truncationK μ d ≤ k)
    (D : ℝ)
    (hD :
      |D / (2 : ℝ) ^ d - 1| ≤
        ((μ * 27 ^ d + 1 : ℕ) : ℝ) / (2 * (3 : ℝ) ^ k)) :
    (2 : ℝ) ^ (d - 1) ≤ D := by
  have hint := integer_truncation_lower_bound μ d k hk
  have hpow27 : 1 ≤ 27 ^ d := Nat.one_le_pow d 27 (by norm_num)
  have hnum : μ * 27 ^ d + 1 ≤ 27 ^ d * (1 + μ) := by
    calc
      μ * 27 ^ d + 1 ≤ μ * 27 ^ d + 27 ^ d :=
        Nat.add_le_add_left hpow27 _
      _ = 27 ^ d * (1 + μ) := by ring
  have hnumR :
      ((μ * 27 ^ d + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ k := by
    exact_mod_cast le_trans hnum hint
  have hfrac :
      ((μ * 27 ^ d + 1 : ℕ) : ℝ) / (2 * (3 : ℝ) ^ k) ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ (3 : ℝ) ^ k / (2 * (3 : ℝ) ^ k) :=
        div_le_div_of_nonneg_right hnumR (by positivity)
      _ = 1 / 2 := by
        field_simp [ne_of_gt (show 0 < (3 : ℝ) ^ k by positivity)]

  have habs : |D / (2 : ℝ) ^ d - 1| ≤ (1 / 2 : ℝ) :=
    le_trans hD hfrac
  have hratio : (1 / 2 : ℝ) ≤ D / (2 : ℝ) ^ d := by
    have hlow := (abs_le.mp habs).1
    linarith
  have hDhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ d ≤ D := by
    calc
      (1 / 2 : ℝ) * (2 : ℝ) ^ d ≤
          (D / (2 : ℝ) ^ d) * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = D := by
        field_simp [ne_of_gt (show 0 < (2 : ℝ) ^ d by positivity)]
  have hdrepr : d - 1 + 1 = d := by omega
  have hhalfpow : (1 / 2 : ℝ) * (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) := by
    nth_rewrite 1 [← hdrepr]
    rw [pow_succ]
    ring
  rw [hhalfpow] at hDhalf
  exact hDhalf

#print axioms integer_truncation_lower_bound
#print axioms scalar_truncation_lower_bound

end YomdinTruncation

namespace YomdinFiniteCertificate

/-- The scalar coefficient estimate at index `i+2` yields the finite positivity test.
The analytic estimate is a hypothesis, not an asserted result of this file. -/
theorem finite_positivity_of_coefficient_error (A : ℕ → ℝ) (μ : ℕ)
    (h : ∀ i : ℕ, YomdinTruncation.truncationK μ 3 ≤ i →
      |(forwardDiff A (i + 1) - forwardDiff A i) / (2 : ℝ)^3 - 1| ≤
        ((μ * 27^3 + 1 : ℕ) : ℝ) / (2 * (3 : ℝ)^(i + 2))) :
    ∃ j : ℕ, (∀ i, YomdinTruncation.truncationK μ 3 ≤ i → A j ≤ A i) ∧
      ((∀ i, 0 < A i) ↔
        ((∀ i, i ≤ YomdinTruncation.truncationK μ 3 → 0 < A i) ∧ 0 < A j)) := by
  let K := YomdinTruncation.truncationK μ 3
  have hcurv : ∀ i : ℕ, K ≤ i → 4 ≤ forwardDiff A (i + 1) - forwardDiff A i := by
    intro i hi
    have hik : YomdinTruncation.truncationK μ 3 ≤ i + 2 := by
      change K ≤ i + 2
      omega
    have hbound := YomdinTruncation.scalar_truncation_lower_bound μ 3 (i + 2)
      (by norm_num) hik _ (h i hi)
    norm_num at hbound
    exact hbound
  obtain ⟨j, _, hmin, htest⟩ := discrete_tail_minimum_and_positivity A K hcurv
  exact ⟨j, hmin, htest⟩

#print axioms finite_positivity_of_coefficient_error

end YomdinFiniteCertificate
