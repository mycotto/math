import Mathlib
import GoebelMidpointFejer
import GoebelMidpointResidualAntitone

/-!
# Strict last-iterate residual rate for Goebel midpoint iteration

Target toolchain: Lean 4.33.1.
Target Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474.

The two geometric inputs are imported, not reproved. The analytic proof
uses summability and the finite tail from floor(n/2) to n-1.
This is an integration draft; see the accompanying verification record.
-/

open Function Filter
open scoped Topology BigOperators

noncomputable section

namespace GoebelMidpointIteration

/-- A nonnegative real sequence with uniformly bounded partial sums is
summable. -/
private theorem summable_of_nonneg_bounded_partial_sums
    (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (C : ℝ)
    (hbound : ∀ n : ℕ, (Finset.range n).sum a ≤ C) : Summable a := by
  let P : ℕ → ℝ := fun n => (Finset.range n).sum a
  have hmono : Monotone P := by
    apply monotone_nat_of_le_succ
    intro n
    change (Finset.range n).sum a ≤ (Finset.range (n + 1)).sum a
    rw [Finset.sum_range_succ]
    linarith [ha0 n]
  have hbdd : BddAbove (Set.range P) := by
    refine ⟨C, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hbound n
  have hlim : Tendsto P atTop (𝓝 (⨆ i, P i)) :=
    tendsto_atTop_ciSup hmono hbdd
  exact ⟨_, (hasSum_iff_tendsto_nat_of_nonneg ha0 _).2 hlim⟩

/-- The standard strict rate for a nonnegative antitone summable sequence.
The finite tail has at least n/2 terms, each at least a n. -/
private theorem nat_mul_tendsto_zero_of_antitone_summable
    (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha : Antitone a)
    (hs : Summable a) :
    Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0) := by
  let P : ℕ → ℝ := fun n => (Finset.range n).sum a
  have hlim : Tendsto P atTop (𝓝 (∑' i, a i)) :=
    hs.hasSum.tendsto_sum_nat
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by linarith)
  refine ⟨2 * N, ?_⟩
  intro n hn
  let m : ℕ := n / 2
  let k : ℕ := n - m
  have hNm : N ≤ m := by
    dsimp [m]
    omega
  have hNn : N ≤ n := by omega
  have hmn : m ≤ n := by
    dsimp [m]
    omega
  have hmk : m + k = n := by
    dsimp [k]
    omega
  have hcountNat : n ≤ 2 * k := by
    dsimp [k, m]
    omega
  have hcount : (n : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast hcountNat
  have hblock : (k : ℝ) * a n ≤
      (Finset.range k).sum (fun i => a (m + i)) := by
    calc
      (k : ℝ) * a n = (Finset.range k).sum (fun _ => a n) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Finset.range k).sum (fun i => a (m + i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i < k := Finset.mem_range.mp hi
        exact ha (show m + i ≤ n by omega)
  have hsplit : P n = P m +
      (Finset.range k).sum (fun i => a (m + i)) := by
    simpa only [P, hmk] using (Finset.sum_range_add a m k)
  have hdn : |P n - (∑' i, a i)| < ε / 4 := by
    simpa only [Real.dist_eq] using hN n hNn
  have hdm : |P m - (∑' i, a i)| < ε / 4 := by
    simpa only [Real.dist_eq] using hN m hNm
  have htail : P n - P m < ε / 2 := by
    have hn' := (abs_lt.mp hdn).2
    have hm' := (abs_lt.mp hdm).1
    linarith
  have hrate : (n : ℝ) * a n ≤ 2 * (P n - P m) := by
    calc
      (n : ℝ) * a n ≤ (2 * (k : ℝ)) * a n :=
        mul_le_mul_of_nonneg_right hcount (ha0 n)
      _ = 2 * ((k : ℝ) * a n) := by ring
      _ ≤ 2 * (P n - P m) := by linarith [hblock, hsplit]
  change dist ((n : ℝ) * a n) 0 < ε
  have hn0 : 0 ≤ (n : ℝ) * a n :=
    mul_nonneg (Nat.cast_nonneg n) (ha0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn0]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The last-iterate squared residual of a nonexpansive map with a fixed
point is strictly little-o of 1/n. The initial point is arbitrary. -/
theorem midpoint_iteration_residual_sq_little_o
    (T : E → E) (hT : LipschitzWith 1 T)
    (x p : E) (hp : T p = p) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      dist (T ((midpointMap T)^[n] x)) ((midpointMap T)^[n] x) ^ 2)
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun i =>
    dist (T ((midpointMap T)^[i] x)) ((midpointMap T)^[i] x)
  let a : ℕ → ℝ := fun i => r i ^ 2
  change Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0)
  have hdist : ∀ u v : E, dist (T u) (T v) ≤ dist u v := by
    intro u v
    simpa using hT.dist_le_mul u v
  have hr0 (i : ℕ) : 0 ≤ r i := dist_nonneg
  have ha0 (i : ℕ) : 0 ≤ a i := by
    change 0 ≤ r i ^ 2
    exact sq_nonneg _
  -- First existing input: antitonicity of the unsquared residual.
  have hanti : Antitone r := by
    change Antitone (fun i : ℕ =>
      dist (T ((midpointMap T)^[i] x)) ((midpointMap T)^[i] x))
    apply midpoint_iteration_residual_antitone <;> assumption
  have ha : Antitone a := by
    intro i j hij
    change r j ^ 2 ≤ r i ^ 2
    have hij' : r j ≤ r i := hanti hij
    simpa only [pow_two] using
      (mul_le_mul hij' hij' (hr0 j) (hr0 i))
  -- Second existing input: the uniform Fejer bound (all finite ranges).
  have hsumSucc (n : ℕ) : (Finset.range (n + 1)).sum a ≤
      4 * dist x p ^ 2 := by
    change (Finset.range (n + 1)).sum (fun i =>
      dist (T ((midpointMap T)^[i] x)) ((midpointMap T)^[i] x) ^ 2)
      ≤ 4 * dist x p ^ 2
    apply midpoint_residual_sq_sum <;> assumption
  have hbound (n : ℕ) : (Finset.range n).sum a ≤ 4 * dist x p ^ 2 := by
    cases n with
    | zero =>
      simpa using (show 0 ≤ 4 * dist x p ^ 2 by positivity)
    | succ n => exact hsumSucc n
  have hs : Summable a :=
    summable_of_nonneg_bounded_partial_sums a ha0 _ hbound
  exact nat_mul_tendsto_zero_of_antitone_summable a ha0 ha hs

end GoebelMidpointIteration

-- These commands are to be executed by the pinned Lean environment.
#check GoebelMidpointIteration.midpoint_residual_sq_sum
#check GoebelMidpointIteration.midpoint_iteration_residual_antitone
#print axioms GoebelMidpointIteration.midpoint_residual_sq_sum
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_antitone
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_sq_little_o
