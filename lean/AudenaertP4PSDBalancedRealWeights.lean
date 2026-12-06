import AudenaertP4PSDQuarter

/-!
# Attainment of the Hermitian weighted constant in the balanced PSD region

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: mycotto/math, AudenaertP4PSDQuarter.lean (blob
998fe0fc892d0a6497c6a558d3076b077f356e0d) and
AudenaertP4GramExcessSharp.lean (blob
5dd2eab57d17e8db00cd420659df400b6db16c1d).

Only a,b > 0 and a/2 < b < 2*a are considered here. The existing
rank-one PSD family and the exact weighted square identity are reused.
No alternative weight region is treated.

The audit commands at the end report the kernel dependencies.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP4

noncomputable section

/-- The balanced-region square root is positive and cancels the real
coefficient of the remainder for the rank-one PSD family. -/
private theorem balanced_psd_parameter_cancel
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a / 2 < b) (hba : b < 2 * a) :
    let s := Real.sqrt ((2 * a - b) / (2 * b - a))
    0 < s ∧ (a - 2 * b) * s + (2 * a - b) * (1 / s) = 0 := by
  let s : ℝ := Real.sqrt ((2 * a - b) / (2 * b - a))
  change 0 < s ∧ (a - 2 * b) * s + (2 * a - b) * (1 / s) = 0
  have hnum : 0 < 2 * a - b := sub_pos.mpr hba
  have hden : 0 < 2 * b - a := by linarith only [hab]
  have hratio : 0 < (2 * a - b) / (2 * b - a) := div_pos hnum hden
  have hs : 0 < s := Real.sqrt_pos.2 hratio
  have hs2 : s ^ 2 = (2 * a - b) / (2 * b - a) :=
    Real.sq_sqrt hratio.le
  have hmul : (2 * b - a) * s ^ 2 = 2 * a - b := by
    rw [hs2, mul_comm (2 * b - a), div_mul_cancel₀ _ (ne_of_gt hden)]
  have hinv : (1 / s) * s = 1 := div_mul_cancel₀ _ (ne_of_gt hs)
  have hzero : ((a - 2 * b) * s + (2 * a - b) * (1 / s)) * s = 0 := by
    calc
      _ = -( (2 * b - a) * s ^ 2 ) + (2 * a - b) * ((1 / s) * s) := by ring
      _ = 0 := by rw [hmul, hinv]; ring
  exact ⟨hs, (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hs)⟩

/-- The explicit positive rank-one family attains the existing Hermitian
coefficient. Strict positivity of the original trace excess excludes the
trivial zero-excess equality case. The square remainder is zero as a matrix. -/
theorem gram_excess_psd_balanced_real_weight_witness
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a / 2 < b) (hba : b < 2 * a) :
    let s := Real.sqrt ((2 * a - b) / (2 * b - a))
    let A := gramExcessRealBlock s
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock (1 / s)
    0 < s ∧ (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
      0 < diagonalBlockGramExcess A B D ∧
      (a - 2 * b) • (A * B) + (2 * a - b) • (B * D) = 0 ∧
      frobeniusSq (a • (A * B) + b • (B * D)) =
        ((a ^ 2 - a * b + b ^ 2) / 3) * diagonalBlockGramExcess A B D := by
  let s : ℝ := Real.sqrt ((2 * a - b) / (2 * b - a))
  let A := gramExcessRealBlock s
  let B : Matrix (Fin 1) (Fin 1) ℂ := 1
  let D := gramExcessRealBlock (1 / s)
  change 0 < s ∧ (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
    0 < diagonalBlockGramExcess A B D ∧
    (a - 2 * b) • (A * B) + (2 * a - b) • (B * D) = 0 ∧
    frobeniusSq (a • (A * B) + b • (B * D)) =
      ((a ^ 2 - a * b + b ^ 2) / 3) * diagonalBlockGramExcess A B D
  have hp := balanced_psd_parameter_cancel a b ha hb hab hba
  change 0 < s ∧ (a - 2 * b) * s + (2 * a - b) * (1 / s) = 0 at hp
  obtain ⟨hs, hcancel⟩ := hp
  -- The genuine PSD matrix and its positive trace excess are already verified.
  have hv := gram_excess_quarter_family_values s hs
  dsimp only at hv
  have hPSD : (Matrix.fromBlocks A B Bᴴ D).PosSemidef := hv.1
  have hEpos : 0 < diagonalBlockGramExcess A B D := hv.2.2.2
  have hrem : (a - 2 * b) • (A * B) + (2 * a - b) • (B * D) = 0 := by
    change (a - 2 * b) • (A * (1 : Matrix (Fin 1) (Fin 1) ℂ)) +
      (2 * a - b) • ((1 : Matrix (Fin 1) (Fin 1) ℂ) * D) = 0
    rw [mul_one, one_mul]
    apply Matrix.ext
    intro i j
    change (a - 2 * b) • (s : ℂ) + (2 * a - b) • ((1 / s : ℝ) : ℂ) = 0
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero,
      Complex.real_smul] using congrArg (fun t : ℝ => (t : ℂ)) hcancel
  have hz : frobeniusSq (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    simp [frobeniusSq, Complex.normSq_apply]
  have hid := diagonal_block_gram_excess_linear_identity A B D hPSD.isHermitian a b
  rw [hrem, hz] at hid
  have heq : 3 * frobeniusSq (a • (A * B) + b • (B * D)) =
      (a ^ 2 - a * b + b ^ 2) * diagonalBlockGramExcess A B D := by
    linarith only [hid]
  refine ⟨hs, hPSD, hEpos, hrem, ?_⟩
  calc
    frobeniusSq (a • (A * B) + b • (B * D)) =
        (3 * frobeniusSq (a • (A * B) + b • (B * D))) / 3 := by ring
    _ = _ := by rw [heq]; ring

/-- Every strictly smaller real coefficient fails on the very same family.
The upper bound is the already established Hermitian square identity,
so the positive-excess equality witness proves its sharpness in the PSD class. -/
theorem gram_excess_psd_balanced_real_weight_optimal
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a / 2 < b) (hba : b < 2 * a)
    (hc : c < (a ^ 2 - a * b + b ^ 2) / 3) :
    ∃ s : ℝ, 0 < s ∧
      let A := gramExcessRealBlock s
      let B : Matrix (Fin 1) (Fin 1) ℂ := 1
      let D := gramExcessRealBlock (1 / s)
      (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
        0 < diagonalBlockGramExcess A B D ∧
        c * diagonalBlockGramExcess A B D <
          frobeniusSq (a • (A * B) + b • (B * D)) := by
  let s : ℝ := Real.sqrt ((2 * a - b) / (2 * b - a))
  have h := gram_excess_psd_balanced_real_weight_witness a b ha hb hab hba
  dsimp only at h
  obtain ⟨hs, hPSD, hEpos, _hrem, heq⟩ := h
  refine ⟨s, hs, hPSD, hEpos, ?_⟩
  rw [heq]
  exact mul_lt_mul_of_pos_right hc hEpos

end
end AudenaertP4

#print axioms AudenaertP4.gram_excess_quarter_family_values
#print axioms AudenaertP4.diagonal_block_gram_excess_linear_identity
#print axioms AudenaertP4.gram_excess_psd_balanced_real_weight_witness
#print axioms AudenaertP4.gram_excess_psd_balanced_real_weight_optimal
