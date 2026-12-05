import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace BernoulliSawtooth

noncomputable section

def sawtoothY (n : ℕ) (t : ℝ) : ℝ :=
  2 * Int.fract ((n : ℝ) * t) - 1

def sawtoothH {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (u : ι → ℝ) (t : ℝ) : ℝ :=
  2 * t - 1 - ∑ i, u i * sawtoothY (n i) t

private lemma sawtooth_floor_bounds {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ (Int.floor ((n : ℝ) * t) : ℝ) ∧
      (Int.floor ((n : ℝ) * t) : ℝ) ≤ (n : ℝ) - 1 := by
  let x : ℝ := (n : ℝ) * t
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn
  have hx0 : 0 ≤ x := by
    dsimp [x]
    exact mul_nonneg (Nat.cast_nonneg _) ht0
  have hxn : x < (n : ℝ) := by
    dsimp [x]
    calc
      (n : ℝ) * t < (n : ℝ) * 1 :=
        mul_lt_mul_of_pos_left ht1 hnR
      _ = (n : ℝ) := by ring
  have hxn' : x < ((n : ℤ) : ℝ) := by
    exact_mod_cast hxn
  have hfloor0 : 0 ≤ Int.floor x :=
    (Int.floor_nonneg).2 hx0
  have hfloor_lt : Int.floor x < (n : ℤ) :=
    (Int.floor_lt).2 hxn'
  have hfloor_le : Int.floor x ≤ (n : ℤ) - 1 := by
    omega
  constructor
  · exact_mod_cast hfloor0
  · exact_mod_cast hfloor_le

theorem sawtooth_endpoint_bound
    {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (u : ι → ℝ) (t : ℝ)
    (hn : ∀ i, 0 < n i)
    (hu : ∀ i, 0 ≤ u i)
    (hS : (∑ i, (n i : ℝ) * u i) ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |sawtoothH n u t| ≤ 1 - ∑ i, u i := by
  let U : ℝ := ∑ i, u i
  let S : ℝ := ∑ i, (n i : ℝ) * u i
  let P : ℝ := ∑ i, u i * Int.fract ((n i : ℝ) * t)
  let Q : ℝ := ∑ i, u i * (Int.floor ((n i : ℝ) * t) : ℝ)

  have hS' : S ≤ 1 := by
    simpa [S] using hS

  have hFloor (i : ι) :
      0 ≤ (Int.floor ((n i : ℝ) * t) : ℝ) ∧
        (Int.floor ((n i : ℝ) * t) : ℝ) ≤ (n i : ℝ) - 1 :=
    sawtooth_floor_bounds (hn i) ht0 ht1

  have hFracSum : P = t * S - Q := by
    dsimp [P, S, Q]
    calc
      (∑ i, u i * Int.fract ((n i : ℝ) * t)) =
          ∑ i, (u i * ((n i : ℝ) * t) -
            u i * (Int.floor ((n i : ℝ) * t) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Int.fract]
        ring
      _ = (∑ i, u i * ((n i : ℝ) * t)) -
          ∑ i, u i * (Int.floor ((n i : ℝ) * t) : ℝ) := by
        rw [Finset.sum_sub_distrib]
      _ = t * (∑ i, (n i : ℝ) * u i) -
          ∑ i, u i * (Int.floor ((n i : ℝ) * t) : ℝ) := by
        congr 1
        calc
          (∑ i, u i * ((n i : ℝ) * t)) =
              ∑ i, t * ((n i : ℝ) * u i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = t * (∑ i, (n i : ℝ) * u i) := by
            rw [Finset.mul_sum]

  have hD : t - P = t * (1 - S) + Q := by
    rw [hFracSum]
    ring

  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hu i) (hFloor i).1

  have hQle : Q ≤ S - U := by
    calc
      Q ≤ ∑ i, u i * ((n i : ℝ) - 1) := by
        dsimp [Q]
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hFloor i).2 (hu i)
      _ = S - U := by
        dsimp [S, U]
        calc
          (∑ i, u i * ((n i : ℝ) - 1)) =
              ∑ i, ((n i : ℝ) * u i - u i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = (∑ i, (n i : ℝ) * u i) - ∑ i, u i := by
            rw [Finset.sum_sub_distrib]

  have hD0 : 0 ≤ t - P := by
    rw [hD]
    exact add_nonneg (mul_nonneg ht0 (by linarith [hS'])) hQ0

  have hDle : t - P ≤ 1 - U := by
    rw [hD]
    have hcoef : 0 ≤ 1 - S := by linarith [hS']
    have htpart : t * (1 - S) ≤ 1 - S :=
      by simpa using mul_le_mul_of_nonneg_right ht1.le hcoef
    linarith [hQle, htpart]

  have hYsum :
      (∑ i, u i * sawtoothY (n i) t) = 2 * P - U := by
    dsimp [P, U]
    calc
      (∑ i, u i * sawtoothY (n i) t) =
          ∑ i, (2 * (u i * Int.fract ((n i : ℝ) * t)) - u i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [sawtoothY]
        ring
      _ = (∑ i, 2 * (u i * Int.fract ((n i : ℝ) * t))) -
          ∑ i, u i := by
        rw [Finset.sum_sub_distrib]
      _ = 2 * (∑ i, u i * Int.fract ((n i : ℝ) * t)) -
          ∑ i, u i := by
        rw [← Finset.mul_sum]

  have hH :
      sawtoothH n u t = 2 * (t - P) - 1 + U := by
    change
      2 * t - 1 - (∑ i, u i * sawtoothY (n i) t) =
        2 * (t - P) - 1 + U
    rw [hYsum]
    ring

  rw [abs_le]
  constructor
  · rw [hH]
    linarith [hD0]
  · rw [hH]
    linarith [hDle]

private lemma sawtooth_fract_nat_mul_one_sub {n : ℕ} {t : ℝ}
    (hfrac : Int.fract ((n : ℝ) * t) ≠ 0) :
    Int.fract ((n : ℝ) * (1 - t)) =
      1 - Int.fract ((n : ℝ) * t) := by
  let x : ℝ := (n : ℝ) * t
  have hx_fract : Int.fract x = x - (Int.floor x : ℝ) := by
    rfl
  have hfrac0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfrac1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfrac_pos : 0 < Int.fract x :=
    lt_of_le_of_ne hfrac0 (Ne.symm hfrac)
  have hx_floor_lt : (Int.floor x : ℝ) < x := by
    have h : 0 < x - (Int.floor x : ℝ) := by
      rw [← hx_fract]
      exact hfrac_pos
    linarith
  have hx_lt_floor_add_one : x < (Int.floor x : ℝ) + 1 := by
    have h : x - (Int.floor x : ℝ) < 1 := by
      rw [← hx_fract]
      exact hfrac1
    linarith
  let k : ℤ := (n : ℤ) - Int.floor x - 1
  have hk_cast : (k : ℝ) = (n : ℝ) - (Int.floor x : ℝ) - 1 := by
    simp [k]
  have hk_le : (k : ℝ) ≤ (n : ℝ) - x := by
    rw [hk_cast]
    linarith
  have h_lt_k_add_one : (n : ℝ) - x < (k : ℝ) + 1 := by
    rw [hk_cast]
    linarith
  have hk_floor : k ≤ Int.floor ((n : ℝ) - x) :=
    (Int.le_floor).2 hk_le
  have hfloor_k : Int.floor ((n : ℝ) - x) ≤ k :=
    (Int.floor_le_iff).2 h_lt_k_add_one
  have hfloor_eq : Int.floor ((n : ℝ) - x) = k :=
    le_antisymm hfloor_k hk_floor
  have harg : (n : ℝ) * (1 - t) = (n : ℝ) - x := by
    dsimp [x]
    ring
  rw [harg]
  change
    (n : ℝ) - x - (Int.floor ((n : ℝ) - x) : ℝ) =
      1 - (x - (Int.floor x : ℝ))
  rw [hfloor_eq]
  dsimp [k]
  push_cast
  rw [hx_fract]
  ring

theorem sawtooth_reflection
    {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (u : ι → ℝ) (t : ℝ)
    (hfract : ∀ i, u i ≠ 0 →
      Int.fract ((n i : ℝ) * t) ≠ 0) :
    sawtoothH n u (1 - t) = -sawtoothH n u t := by
  have hterm (i : ι) :
      u i * sawtoothY (n i) (1 - t) =
        -(u i * sawtoothY (n i) t) := by
    by_cases hu : u i = 0
    · simp [hu]
    · simp only [sawtoothY]
      rw [sawtooth_fract_nat_mul_one_sub (hfract i hu)]
      ring

  have hsum :
      (∑ i, u i * sawtoothY (n i) (1 - t)) =
        -(∑ i, u i * sawtoothY (n i) t) := by
    calc
      (∑ i, u i * sawtoothY (n i) (1 - t)) =
          ∑ i, -(u i * sawtoothY (n i) t) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hterm i
      _ = -(∑ i, u i * sawtoothY (n i) t) := by
        rw [Finset.sum_neg_distrib]

  change
    2 * (1 - t) - 1 -
        (∑ i, u i * sawtoothY (n i) (1 - t)) =
      -(2 * t - 1 - (∑ i, u i * sawtoothY (n i) t))
  rw [hsum]
  ring

open MeasureTheory Filter

theorem sawtooth_fract_ne_zero_ae
    {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ), ∀ i,
      Int.fract ((n i : ℝ) * t) ≠ 0 := by
  let E : Set ℝ := {t | ∃ i, Int.fract ((n i : ℝ) * t) = 0}

  have hsub :
      E ⊆ Set.range (fun p : ι × ℤ => (p.2 : ℝ) / (n p.1 : ℝ)) := by
    intro t ht
    change ∃ i, Int.fract ((n i : ℝ) * t) = 0 at ht
    rcases ht with ⟨i, hi⟩
    let z : ℤ := Int.floor ((n i : ℝ) * t)
    have hfract_def :
        Int.fract ((n i : ℝ) * t) =
          (n i : ℝ) * t - (Int.floor ((n i : ℝ) * t) : ℝ) := by
      rfl
    rw [hfract_def] at hi
    have hz : (z : ℝ) = (n i : ℝ) * t := by
      dsimp [z]
      linarith
    have hnR : (0 : ℝ) < (n i : ℝ) := by
      exact_mod_cast hn i
    have hnR0 : (n i : ℝ) ≠ 0 := ne_of_gt hnR
    have ht_eq : t = (z : ℝ) / (n i : ℝ) := by
      calc
        t = ((n i : ℝ) * t) / (n i : ℝ) := by
          field_simp [hnR0]
        _ = (z : ℝ) / (n i : ℝ) := by rw [← hz]
    refine ⟨(i, z), ?_⟩
    simpa using ht_eq.symm

  have hcnt : E.Countable :=
    (Set.countable_range
      (fun p : ι × ℤ => (p.2 : ℝ) / (n p.1 : ℝ))).mono hsub
  have hnull : volume E = 0 := hcnt.measure_zero volume

  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
  intro i hi
  exact ht ⟨i, hi⟩

theorem sawtooth_reflection_ae {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (u : ι → ℝ) (hn : ∀ i, 0 < n i) :
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ), sawtoothH n u (1 - t) = -sawtoothH n u t := by
  filter_upwards [sawtooth_fract_ne_zero_ae n hn] with t ht
  exact sawtooth_reflection n u t (fun i _ => ht i)

theorem sawtooth_taylor_path_bound
    {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (u : ι → ℝ) (t θ : ℝ)
    (hn : ∀ i, 0 < n i)
    (hu : ∀ i, 0 ≤ u i)
    (hS : (∑ i, (n i : ℝ) * u i) ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |2 * t - 1 - θ * (∑ i, u i * sawtoothY (n i) t)| ≤ 1 := by
  let U : ℝ := ∑ i, u i
  have hU : 0 ≤ U := by
    dsimp [U]
    apply Finset.sum_nonneg
    intro i hi
    exact hu i
  have hθcoef : 0 ≤ 1 - θ := by linarith
  have hA : |2 * t - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hB : |sawtoothH n u t| ≤ 1 - U := by
    simpa [U] using
      sawtooth_endpoint_bound n u t hn hu hS ht0 ht1
  have hId :
      2 * t - 1 - θ * (∑ i, u i * sawtoothY (n i) t) =
        θ * sawtoothH n u t + (1 - θ) * (2 * t - 1) := by
    unfold sawtoothH sawtoothY
    ring
  rw [hId]
  calc
    |θ * sawtoothH n u t + (1 - θ) * (2 * t - 1)| ≤
        |θ * sawtoothH n u t| + |(1 - θ) * (2 * t - 1)| :=
      abs_add_le _ _
    _ = θ * |sawtoothH n u t| + (1 - θ) * |2 * t - 1| := by
      simp [abs_mul, abs_of_nonneg hθ0, abs_of_nonneg hθcoef]
    _ ≤ θ * (1 - U) + (1 - θ) * 1 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hB hθ0)
        (mul_le_mul_of_nonneg_left hA hθcoef)
    _ ≤ 1 := by
      have hθU : 0 ≤ θ * U := mul_nonneg hθ0 hU
      nlinarith

end

end BernoulliSawtooth

#print axioms BernoulliSawtooth.sawtooth_endpoint_bound
#print axioms BernoulliSawtooth.sawtooth_reflection
#print axioms BernoulliSawtooth.sawtooth_reflection_ae
#print axioms BernoulliSawtooth.sawtooth_taylor_path_bound
