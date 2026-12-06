import DouaiSylvesterEnvelopeLimit

/-!
# Doubly exponential enclosure and strict bounds for the Sylvester model

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build DouaiSylvesterArithmetic, DouaiSylvesterLowerEnvelope, and
DouaiSylvesterEnvelopeLimit before this module. Their original definitions,
recurrence, monotonicity and common-limit theorem are used unchanged.

Only model arithmetic is asserted, not any geometric minimization theorem.
Validation: independently compiled with the pinned Lean toolchain; audited below.
-/

open Filter
open scoped Topology

namespace DouaiSylvesterArithmetic

noncomputable section

/-- One actual Sylvester recursion step dominates squaring. -/
theorem prefixProduct_sq_le_succ (m : ℕ) :
    prefixProduct m ^ 2 ≤ prefixProduct (m + 1) := by
  calc
    prefixProduct m ^ 2 = prefixProduct m * prefixProduct m := pow_two _
    _ ≤ prefixProduct m * (prefixProduct m + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = prefixProduct (m + 1) := rfl

/-- Repeated squaring gives the exact integer lower estimate, also for
m = 0 and j = 0. The exponent is the natural number 2^j. -/
theorem prefixProduct_add_ge_pow (m j : ℕ) :
    prefixProduct m ^ (2 ^ j) ≤ prefixProduct (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      prefixProduct m ^ (2 ^ (j + 1)) = (prefixProduct m ^ (2 ^ j)) ^ 2 := by
        rw [pow_succ (2 : ℕ) j, pow_mul]
      _ ≤ prefixProduct (m + j) ^ 2 := Nat.pow_le_pow_left ih 2
      _ ≤ prefixProduct (m + (j + 1)) := by
        simpa only [Nat.add_succ] using prefixProduct_sq_le_succ (m + j)

/-- Transport an integer power lower bound into a real enclosure-width
upper bound. The base is positive, so inversion reverses the inequality. -/
private theorem envelopeRate_width_of_pow_le (n p e : ℕ)
    (hp : 0 < p) (h : p ^ e ≤ prefixProduct n) :
    modelEnvelopeWidthReal n ≤ 1 / (6 * (p : ℝ) ^ (e * 2)) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hc : (p : ℝ) ^ e ≤ (prefixProduct n : ℝ) := by exact_mod_cast h
  have hnonneg : 0 ≤ (p : ℝ) ^ e := by positivity
  have hP : 0 ≤ (prefixProduct n : ℝ) := by positivity
  have hs : ((p : ℝ) ^ e) ^ 2 ≤ (prefixProduct n : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hc hc hnonneg hP
  have hden : 6 * (p : ℝ) ^ (e * 2) ≤ 6 * (prefixProduct n : ℝ) ^ 2 := by
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hpos : 0 < 6 * (p : ℝ) ^ (e * 2) := by positivity
  unfold modelEnvelopeWidthReal
  exact one_div_le_one_div_of_le hpos hden

/-- At a fixed starting level m, the width at level m+j is bounded by
1/(6 P_m^(2^(j+1))). No asymptotic hypothesis on P is assumed. -/
theorem modelEnvelopeWidthReal_add_le (m j : ℕ) :
    modelEnvelopeWidthReal (m + j) ≤
      1 / (6 * (prefixProduct m : ℝ) ^ (2 ^ (j + 1))) := by
  have h := envelopeRate_width_of_pow_le (m + j) (prefixProduct m) (2 ^ j)
    (prefix_pos m) (prefixProduct_add_ge_pow m j)
  simpa only [pow_succ (2 : ℕ) j] using h

/-- For m ≥ 1 the starting base is at least 2, so the enclosure has a
uniform doubly exponential upper bound in the number of further steps. -/
theorem modelEnvelopeWidthReal_add_le_doubleExp (m j : ℕ) (hm : 1 ≤ m) :
    modelEnvelopeWidthReal (m + j) ≤ 1 / (6 * (2 : ℝ) ^ (2 ^ (j + 1))) := by
  have hbase : 2 ≤ prefixProduct m := by
    have h := prefixProduct_ge_succ m
    omega
  have hpow : (2 : ℕ) ^ (2 ^ j) ≤ prefixProduct (m + j) :=
    (Nat.pow_le_pow_left hbase (2 ^ j)).trans (prefixProduct_add_ge_pow m j)
  have h := envelopeRate_width_of_pow_le (m + j) 2 (2 ^ j) (by decide) hpow
  simpa only [Nat.cast_ofNat, pow_succ (2 : ℕ) j] using h

/-- Express the rate as the actual distance between the two existing real
endpoints, rather than just as the separately defined width. -/
theorem modelEnvelopeReal_gap_add_le_doubleExp (m j : ℕ) (hm : 1 ≤ m) :
    modelExcessReal (m + j) - modelLowerEnvelopeReal (m + j) ≤
      1 / (6 * (2 : ℝ) ^ (2 ^ (j + 1))) := by
  rw [modelLowerEnvelopeReal_eq]
  have h : modelExcessReal (m + j) -
      (modelExcessReal (m + j) - modelEnvelopeWidthReal (m + j)) =
        modelEnvelopeWidthReal (m + j) := by ring
  rw [h]
  exact modelEnvelopeWidthReal_add_le_doubleExp m j hm

/-- The common limit furnished by the preceding module is strictly inside
EVERY enclosure, including level zero. Apply the known weak error bound
at m+1, then use the two strict adjacent endpoint inequalities. No new
convergence proof or assumption of strictness at the limit is needed. -/
theorem modelEnvelopeReal_existsUnique_strict_limit :
    ∃! ξ : ℝ,
      Tendsto modelExcessReal atTop (𝓝 ξ) ∧
      Tendsto modelLowerEnvelopeReal atTop (𝓝 ξ) ∧
      ∀ m : ℕ, modelLowerEnvelopeReal m < ξ ∧ ξ < modelExcessReal m := by
  obtain ⟨ξ, hξ, _huniq⟩ := modelEnvelopeReal_existsUnique_limit
  refine ⟨ξ, ⟨hξ.1, hξ.2.1, ?_⟩, ?_⟩
  · intro m
    have hLstep : modelLowerEnvelopeReal m < modelLowerEnvelopeReal (m + 1) := by
      change (modelLowerEnvelope m : ℝ) < (modelLowerEnvelope (m + 1) : ℝ)
      exact_mod_cast (modelLowerEnvelope_strictMono (Nat.lt_succ_self m))
    have hAstep : modelExcessReal (m + 1) < modelExcessReal m := by
      change (modelExcess (m + 1) : ℝ) < (modelExcess m : ℝ)
      exact_mod_cast modelExcess_step_lt m
    have hnext := hξ.2.2 (m + 1)
    have hupper : ξ ≤ modelExcessReal (m + 1) := sub_nonneg.mp hnext.1
    have herr : modelExcessReal (m + 1) - ξ ≤ modelEnvelopeWidthReal (m + 1) :=
      hnext.2
    have hlower : modelLowerEnvelopeReal (m + 1) ≤ ξ := by
      rw [modelLowerEnvelopeReal_eq]
      linarith only [herr]
    exact ⟨hLstep.trans_le hlower, hupper.trans_lt hAstep⟩
  · intro ζ hζ
    exact tendsto_nhds_unique hζ.1 hξ.1

end
end DouaiSylvesterArithmetic

#print axioms DouaiSylvesterArithmetic.prefixProduct_sq_le_succ
#print axioms DouaiSylvesterArithmetic.prefixProduct_add_ge_pow
#print axioms DouaiSylvesterArithmetic.modelEnvelopeWidthReal_add_le
#print axioms DouaiSylvesterArithmetic.modelEnvelopeWidthReal_add_le_doubleExp
#print axioms DouaiSylvesterArithmetic.modelEnvelopeReal_gap_add_le_doubleExp
#print axioms DouaiSylvesterArithmetic.modelEnvelopeReal_existsUnique_limit
#print axioms DouaiSylvesterArithmetic.modelEnvelopeReal_existsUnique_strict_limit
