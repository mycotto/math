import DouaiSylvesterArithmetic
import DouaiSylvesterLowerEnvelope
import Mathlib

/-!
# The common real limit of the Sylvester model envelopes

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the two existing local modules first. The rational definitions
`prefixProduct`, `modelExcess`, and `modelLowerEnvelope` are unchanged.
The existing tail enclosure and strict decrease are reused directly.
This file concerns arithmetic only, not minimization over polytopes.

Validation: independently compiled with the pinned toolchain; audited below.
-/

open Filter
open scoped Topology

namespace DouaiSylvesterArithmetic

noncomputable section

/-- Linear growth already follows from the actual natural-number recursion. -/
theorem prefixProduct_ge_succ (m : ℕ) : m + 1 ≤ prefixProduct m := by
  induction m with
  | zero => simp [prefixProduct]
  | succ m ih =>
    change m + 1 + 1 ≤ prefixProduct m * (prefixProduct m + 1)
    rw [Nat.mul_add, Nat.mul_one]
    have hpos : 0 < prefixProduct m * prefixProduct m :=
      Nat.mul_pos (prefix_pos m) (prefix_pos m)
    omega

/-- Real-valued upper envelope, obtained by casting the existing rational A. -/
def modelExcessReal (m : ℕ) : ℝ := (modelExcess m : ℝ)

/-- Real-valued lower envelope, obtained by casting the existing rational L. -/
def modelLowerEnvelopeReal (m : ℕ) : ℝ := (modelLowerEnvelope m : ℝ)

/-- Explicit real width of the enclosure. -/
def modelEnvelopeWidthReal (m : ℕ) : ℝ :=
  1 / (6 * (prefixProduct m : ℝ)^2)

/-- Casting the actual rational lower-envelope definition preserves its width. -/
theorem modelLowerEnvelopeReal_eq (m : ℕ) :
    modelLowerEnvelopeReal m = modelExcessReal m - modelEnvelopeWidthReal m := by
  unfold modelLowerEnvelopeReal modelLowerEnvelope modelExcessReal modelEnvelopeWidthReal
  push_cast <;> rfl

/-- The previous rational tail enclosure, transported to the reals. -/
theorem modelEnvelopeReal_tail_bounds (m k : ℕ) (hmk : m ≤ k) :
    modelLowerEnvelopeReal m ≤ modelExcessReal k ∧
      modelExcessReal k ≤ modelExcessReal m := by
  obtain ⟨hl, hu⟩ := modelLowerEnvelope_tail_bounds m k hmk
  constructor
  · change (modelLowerEnvelope m : ℝ) ≤ (modelExcess k : ℝ)
    exact_mod_cast hl
  · change (modelExcess k : ℝ) ≤ (modelExcess m : ℝ)
    exact_mod_cast hu

/-- The actual widths tend to zero. No asymptotic premise on P is assumed.
The epsilon proof uses P_n ≥ n+1, hence 6 P_n² ≥ n. -/
theorem modelEnvelopeWidthReal_tendsto_zero :
    Tendsto modelEnvelopeWidthReal atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hp : 0 < (prefixProduct n : ℝ) := by
    exact_mod_cast prefix_pos n
  have hp1 : (1 : ℝ) ≤ (prefixProduct n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (prefix_pos n))
  have hnp : (n : ℝ) ≤ (prefixProduct n : ℝ) := by
    exact_mod_cast (Nat.le_succ n).trans (prefixProduct_ge_succ n)
  have hpsq : (prefixProduct n : ℝ) ≤ (prefixProduct n : ℝ)^2 := by
    simpa only [mul_one, pow_two] using
      mul_le_mul_of_nonneg_left hp1 hp.le
  have hden : 0 < 6 * (prefixProduct n : ℝ)^2 := by positivity
  have hdenle : (n : ℝ) ≤ 6 * (prefixProduct n : ℝ)^2 := by
    linarith only [hnp, hpsq, sq_nonneg (prefixProduct n : ℝ)]
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : 1 < (n : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le hNn)
  have hlt : modelEnvelopeWidthReal n < ε := by
    unfold modelEnvelopeWidthReal
    apply (div_lt_iff₀ hden).2
    calc
      1 < (n : ℝ) * ε := hmul
      _ ≤ (6 * (prefixProduct n : ℝ)^2) * ε :=
        mul_le_mul_of_nonneg_right hdenle hε.le
      _ = ε * (6 * (prefixProduct n : ℝ)^2) := mul_comm _ _
  have hw : 0 ≤ modelEnvelopeWidthReal n := by
    unfold modelEnvelopeWidthReal
    exact div_nonneg (by norm_num) hden.le
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hw] using hlt

/-- There is exactly one common real limit of A and L, and the actual error
of every upper-envelope term is nonnegative and at most its enclosure width.
The limit is constructed as the infimum of the real upper envelope. -/
theorem modelEnvelopeReal_existsUnique_limit :
    ∃! ξ : ℝ,
      Tendsto modelExcessReal atTop (𝓝 ξ) ∧
      Tendsto modelLowerEnvelopeReal atTop (𝓝 ξ) ∧
      ∀ m : ℕ, 0 ≤ modelExcessReal m - ξ ∧
        modelExcessReal m - ξ ≤ 1 / (6 * (prefixProduct m : ℝ)^2) := by
  let ξ : ℝ := ⨅ m : ℕ, modelExcessReal m
  have hanti : Antitone modelExcessReal := by
    apply antitone_nat_of_succ_le
    intro m
    change (modelExcess (m + 1) : ℝ) ≤ (modelExcess m : ℝ)
    exact_mod_cast (modelExcess_step_lt m).le
  have hbdd : BddBelow (Set.range modelExcessReal) := by
    refine ⟨modelLowerEnvelopeReal 0, ?_⟩
    rintro y ⟨k, rfl⟩
    exact (modelEnvelopeReal_tail_bounds 0 k (Nat.zero_le k)).1
  have hA : Tendsto modelExcessReal atTop (𝓝 ξ) := by
    exact tendsto_atTop_ciInf hanti hbdd
  have hL : Tendsto modelLowerEnvelopeReal atTop (𝓝 ξ) := by
    have hsub : Tendsto
        (fun m : ℕ => modelExcessReal m - modelEnvelopeWidthReal m)
        atTop (𝓝 (ξ - 0)) := hA.sub modelEnvelopeWidthReal_tendsto_zero
    have hfun : modelLowerEnvelopeReal =
        (fun m : ℕ => modelExcessReal m - modelEnvelopeWidthReal m) :=
      funext modelLowerEnvelopeReal_eq
    rw [hfun]
    simpa only [sub_zero] using hsub
  refine ⟨ξ, ⟨hA, hL, ?_⟩, ?_⟩
  · intro m
    have hl : modelLowerEnvelopeReal m ≤ ξ := by
      apply ge_of_tendsto hA
      filter_upwards [eventually_ge_atTop m] with k hk
      exact (modelEnvelopeReal_tail_bounds m k hk).1
    have hu : ξ ≤ modelExcessReal m := by
      apply le_of_tendsto hA
      filter_upwards [eventually_ge_atTop m] with k hk
      exact (modelEnvelopeReal_tail_bounds m k hk).2
    rw [modelLowerEnvelopeReal_eq m] at hl
    refine ⟨sub_nonneg.mpr hu, ?_⟩
    change modelExcessReal m - ξ ≤ modelEnvelopeWidthReal m
    linarith only [hl]
  · intro ζ hζ
    exact tendsto_nhds_unique hζ.1 hA

end
end DouaiSylvesterArithmetic

#print axioms DouaiSylvesterArithmetic.prefix_pos
#print axioms DouaiSylvesterArithmetic.modelExcess_step_lt
#print axioms DouaiSylvesterArithmetic.modelLowerEnvelope_tail_bounds
#print axioms DouaiSylvesterArithmetic.prefixProduct_ge_succ
#print axioms DouaiSylvesterArithmetic.modelLowerEnvelopeReal_eq
#print axioms DouaiSylvesterArithmetic.modelEnvelopeReal_tail_bounds
#print axioms DouaiSylvesterArithmetic.modelEnvelopeWidthReal_tendsto_zero
#print axioms DouaiSylvesterArithmetic.modelEnvelopeReal_existsUnique_limit
