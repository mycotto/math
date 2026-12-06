import AudenaertP4PSDWeightedEndpoint
import AudenaertP4PSDWeightedEndpointSharp
import AudenaertP4PSDBalancedRealWeights

/-!
# Audenaert p = 4: optimal PSD Gram-excess coefficient for real weights

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This is only the combination of the existing endpoint estimate, endpoint
sharpness and positive balanced-weight attainment. No branch is reproved.
The remaining Hermitian upper estimate is a direct application of the
existing completed-square identity. Both negative weights are handled by
simultaneously changing their signs, using the existing polarization.

Upstream: the public endpoint and balanced modules were inspected; the
endpoint sharpness interface was checked against the preceding local
source (its public path was not retrievable in this session).
Status: source-level candidate, not compiled here. Build the local imports
first. The kernel audit commands below have not been executed here.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP4

noncomputable section

/-- The optimal universal coefficient of the original trace excess in
PSD block matrices, including a=b=0 and the branch boundary. -/
def psdRealWeightOptimalConstant (a b : ℝ) : ℝ :=
  if 2 * a * b ≤ max (a ^ 2) (b ^ 2) then
    max (a ^ 2) (b ^ 2) / 4
  else
    (a ^ 2 - a * b + b ^ 2) / 3

/-- A simultaneous sign change preserves the weighted Frobenius square.
This is a scalar consequence of the imported real-weighted polarization. -/
private theorem optimal_weights_neg_both
    {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℂ) (a b : ℝ) :
    frobeniusSq ((-a) • X + (-b) • Y) = frobeniusSq (a • X + b • Y) := by
  rw [frobeniusSq_real_weighted_mixed_trace X Y (-a) (-b),
    frobeniusSq_real_weighted_mixed_trace X Y a b]
  ring

/-- In the strict non-endpoint branch, positive a forces the two weights
into exactly the hypotheses of the existing balanced attainment theorem. -/
private theorem optimal_weights_positive_balanced
    (a b : ℝ) (ha : 0 < a)
    (h : max (a ^ 2) (b ^ 2) < 2 * a * b) :
    0 < b ∧ a / 2 < b ∧ b < 2 * a := by
  have hleft : a ^ 2 < 2 * a * b := (le_max_left _ _).trans_lt h
  have hright : b ^ 2 < 2 * a * b := (le_max_right _ _).trans_lt h
  have hp : 0 < a * b := by nlinarith only [hleft, sq_nonneg a]
  have hb : 0 < b := by
    by_contra! hbad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le hbad)) hp
  refine ⟨hb, ?_, ?_⟩
  · by_contra! hbad
    have hz : 0 ≤ a * (a - 2 * b) :=
      mul_nonneg ha.le (by linarith only [hbad])
    nlinarith only [hz, hleft]
  · by_contra! hbad
    have hz : 0 ≤ b * (b - 2 * a) :=
      mul_nonneg hb.le (by linarith only [hbad])
    nlinarith only [hz, hright]

/-- The piecewise coefficient bounds every genuine PSD complex block
matrix, without any restriction on the two finite index types. -/
theorem mixed_frobeniusSq_le_psd_optimal_real_weight_gram_excess
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) (a b : ℝ) :
    frobeniusSq (a • (A * B) + b • (B * D)) ≤
      psdRealWeightOptimalConstant a b * diagonalBlockGramExcess A B D := by
  by_cases h : 2 * a * b ≤ max (a ^ 2) (b ^ 2)
  · simpa only [psdRealWeightOptimalConstant, if_pos h] using
      mixed_frobeniusSq_le_weighted_endpoint_gram_excess_of_psd A B D hH a b h
  · rw [psdRealWeightOptimalConstant, if_neg h]
    have hid := diagonal_block_gram_excess_linear_identity A B D hH.isHermitian a b
    have hn := frobeniusSq_nonneg
      ((a - 2 * b) • (A * B) + (2 * a - b) • (B * D))
    rw [← hid] at hn
    have hle := sub_nonneg.mp hn
    calc
      frobeniusSq (a • (A * B) + b • (B * D)) =
          (3 * frobeniusSq (a • (A * B) + b • (B * D))) / 3 := by ring
      _ ≤ ((a ^ 2 - a * b + b ^ 2) * diagonalBlockGramExcess A B D) / 3 :=
        div_le_div_of_nonneg_right hle (by norm_num)
      _ = _ := by ring

/-- Every strictly smaller coefficient fails on the existing rank-one PSD
family. In the balanced negative branch we use the positive-weight witness
for -a,-b and transport it using sign invariance. No limit or new family
is needed. The original trace excess is strictly positive in every case. -/
theorem gram_excess_psd_optimal_real_weights_sharp
    (a b c : ℝ) (hc : c < psdRealWeightOptimalConstant a b) :
    ∃ s : ℝ, 0 < s ∧
      let A := gramExcessRealBlock s
      let B : Matrix (Fin 1) (Fin 1) ℂ := 1
      let D := gramExcessRealBlock (1 / s)
      (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
        0 < diagonalBlockGramExcess A B D ∧
        c * diagonalBlockGramExcess A B D <
          frobeniusSq (a • (A * B) + b • (B * D)) := by
  by_cases h : 2 * a * b ≤ max (a ^ 2) (b ^ 2)
  · exact gram_excess_psd_weighted_endpoint_optimal a b c h
      (by simpa only [psdRealWeightOptimalConstant, if_pos h] using hc)
  · have hbal : max (a ^ 2) (b ^ 2) < 2 * a * b := lt_of_not_ge h
    have hc' : c < (a ^ 2 - a * b + b ^ 2) / 3 := by
      simpa only [psdRealWeightOptimalConstant, if_neg h] using hc
    by_cases ha : 0 < a
    · obtain ⟨hb, hab, hba⟩ := optimal_weights_positive_balanced a b ha hbal
      exact gram_excess_psd_balanced_real_weight_optimal a b c ha hb hab hba hc'
    · have ha0 : a ≤ 0 := le_of_not_gt ha
      have hleft : a ^ 2 < 2 * a * b := (le_max_left _ _).trans_lt hbal
      have hane : a ≠ 0 := by
        intro hz
        rw [hz] at hleft
        norm_num at hleft
      have han : 0 < -a := neg_pos.mpr (lt_of_le_of_ne ha0 hane)
      have ha2 : (-a) ^ 2 = a ^ 2 := by ring
      have hb2 : (-b) ^ 2 = b ^ 2 := by ring
      have hab2 : 2 * (-a) * (-b) = 2 * a * b := by ring
      have hflip : max ((-a) ^ 2) ((-b) ^ 2) < 2 * (-a) * (-b) := by
        rw [ha2, hb2, hab2]
        exact hbal
      obtain ⟨hbn, habn, hban⟩ :=
        optimal_weights_positive_balanced (-a) (-b) han hflip
      have hk : (((-a) ^ 2 - (-a) * (-b) + (-b) ^ 2) / 3) =
          (a ^ 2 - a * b + b ^ 2) / 3 := by ring
      have hcn : c < ((-a) ^ 2 - (-a) * (-b) + (-b) ^ 2) / 3 := by
        rw [hk]
        exact hc'
      obtain ⟨s, hs, hw⟩ := gram_excess_psd_balanced_real_weight_optimal
        (-a) (-b) c han hbn habn hban hcn
      dsimp only at hw
      obtain ⟨hPSD, hEpos, hbad⟩ := hw
      refine ⟨s, hs, hPSD, hEpos, ?_⟩
      simpa only [optimal_weights_neg_both] using hbad

end
end AudenaertP4

#print axioms AudenaertP4.mixed_frobeniusSq_le_weighted_endpoint_gram_excess_of_psd
#print axioms AudenaertP4.gram_excess_psd_weighted_endpoint_optimal
#print axioms AudenaertP4.gram_excess_psd_balanced_real_weight_optimal
#print axioms AudenaertP4.diagonal_block_gram_excess_linear_identity
#print axioms AudenaertP4.psdRealWeightOptimalConstant
#print axioms AudenaertP4.mixed_frobeniusSq_le_psd_optimal_real_weight_gram_excess
#print axioms AudenaertP4.gram_excess_psd_optimal_real_weights_sharp
