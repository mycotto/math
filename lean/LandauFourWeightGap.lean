import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Four-weight scalar identities in §2 of DOI 10.5281/zenodo.24837989. -/
namespace LandauFourWeightGap

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

noncomputable def fourWeightSum (b1 b2 b3 b4 : ℝ) : ℝ :=
  b1 + b2 + b3 + b4

noncomputable def fourPairProducts (b1 b2 b3 b4 : ℝ) : ℝ :=
  b1 * b2 + b1 * b3 + b1 * b4 +
    b2 * b3 + b2 * b4 + b3 * b4

noncomputable def fourPairDifferenceSquares (b1 b2 b3 b4 : ℝ) : ℝ :=
  (b1 - b2) ^ 2 + (b1 - b3) ^ 2 + (b1 - b4) ^ 2 +
    (b2 - b3) ^ 2 + (b2 - b4) ^ 2 + (b3 - b4) ^ 2

noncomputable def fourWeightF (b1 b2 b3 b4 R : ℝ) : ℝ :=
  3 * (fourWeightSum b1 b2 b3 b4 - R) / 2

noncomputable def threeMinimum (x y z : ℝ) : ℝ :=
  min x (min y z)

noncomputable def threeMedian (x y z : ℝ) : ℝ :=
  max (min x y) (min (max x y) z)

theorem four_weight_factorization
    (b1 b2 b3 b4 R : ℝ)
    (_hR : 0 ≤ R)
    (hR2 : R ^ 2 = fourPairDifferenceSquares b1 b2 b3 b4 / 3) :
    (fourWeightSum b1 b2 b3 b4 + R) * fourWeightF b1 b2 b3 b4 R =
      4 * fourPairProducts b1 b2 b3 b4 := by
  dsimp [fourWeightSum, fourPairDifferenceSquares, fourWeightF,
    fourPairProducts] at hR2 ⊢
  nlinarith [hR2]

theorem three_value_lower_spacing
    (f R : ℝ) (hR : 0 ≤ R) :
    (0 ≤ f →
      threeMedian 0 f (f + 3 * R) - threeMinimum 0 f (f + 3 * R) = f) ∧
    (f < 0 →
      threeMedian 0 f (f + 3 * R) - threeMinimum 0 f (f + 3 * R) =
        min (-f) (3 * R)) := by
  constructor
  · intro hf
    have hfz : f ≤ f + 3 * R := by nlinarith
    have hmin01 : min (0 : ℝ) f = 0 := min_eq_left hf
    have hmax01 : max (0 : ℝ) f = f := max_eq_right hf
    have hminFz : min f (f + 3 * R) = f := min_eq_left hfz
    simp [threeMinimum, threeMedian, hmin01, hmax01, hminFz]
  · intro hf
    have hf0 : f ≤ 0 := le_of_lt hf
    have hfz : f ≤ f + 3 * R := by nlinarith
    by_cases hz : f + 3 * R ≤ 0
    · have hmin01 : min (0 : ℝ) f = f := min_eq_right hf0
      have hmax01 : max (0 : ℝ) f = 0 := max_eq_left hf0
      have hminFz : min f (f + 3 * R) = f := min_eq_left hfz
      have hmin0z : min (0 : ℝ) (f + 3 * R) = f + 3 * R :=
        min_eq_right hz
      have hmaxFz : max f (f + 3 * R) = f + 3 * R :=
        max_eq_right hfz
      have hgap : min (-f) (3 * R) = 3 * R :=
        min_eq_right (by linarith)
      simp [threeMinimum, threeMedian, hmin01, hmax01, hminFz,
        hmin0z, hmaxFz, hgap]
    · have hz0 : 0 ≤ f + 3 * R := by linarith
      have hmin01 : min (0 : ℝ) f = f := min_eq_right hf0
      have hmax01 : max (0 : ℝ) f = 0 := max_eq_left hf0
      have hminFz : min f (f + 3 * R) = f := min_eq_left hfz
      have hmin0z : min (0 : ℝ) (f + 3 * R) = 0 :=
        min_eq_left hz0
      have hmaxF0 : max f 0 = 0 := max_eq_right hf0
      have hgap : min (-f) (3 * R) = -f :=
        min_eq_left (by linarith)
      simp [threeMinimum, threeMedian, hmin01, hmax01, hminFz,
        hmin0z, hmaxF0, hgap]

theorem four_weight_scalar_lemma
    (b1 b2 b3 b4 R : ℝ)
    (hR : 0 ≤ R)
    (hR2 : R ^ 2 = fourPairDifferenceSquares b1 b2 b3 b4 / 3) :
    (fourWeightSum b1 b2 b3 b4 + R) * fourWeightF b1 b2 b3 b4 R =
      4 * fourPairProducts b1 b2 b3 b4 ∧
    ((0 ≤ fourWeightF b1 b2 b3 b4 R →
        threeMedian 0 (fourWeightF b1 b2 b3 b4 R)
            (fourWeightF b1 b2 b3 b4 R + 3 * R) -
          threeMinimum 0 (fourWeightF b1 b2 b3 b4 R)
            (fourWeightF b1 b2 b3 b4 R + 3 * R) =
          fourWeightF b1 b2 b3 b4 R) ∧
      (fourWeightF b1 b2 b3 b4 R < 0 →
        threeMedian 0 (fourWeightF b1 b2 b3 b4 R)
            (fourWeightF b1 b2 b3 b4 R + 3 * R) -
          threeMinimum 0 (fourWeightF b1 b2 b3 b4 R)
            (fourWeightF b1 b2 b3 b4 R + 3 * R) =
          min (-fourWeightF b1 b2 b3 b4 R) (3 * R))) := by
  exact ⟨four_weight_factorization b1 b2 b3 b4 R hR hR2,
    three_value_lower_spacing (fourWeightF b1 b2 b3 b4 R) R hR⟩

#print axioms four_weight_scalar_lemma

theorem four_weight_rationalized
    (b1 b2 b3 b4 R : ℝ) (hR : 0 ≤ R)
    (hR2 : R ^ 2 = fourPairDifferenceSquares b1 b2 b3 b4 / 3)
    (hpos : 0 < fourWeightSum b1 b2 b3 b4 + R) :
    fourWeightF b1 b2 b3 b4 R =
      4 * fourPairProducts b1 b2 b3 b4 / (fourWeightSum b1 b2 b3 b4 + R) := by
  apply (eq_div_iff (ne_of_gt hpos)).2
  rw [mul_comm]
  exact four_weight_factorization b1 b2 b3 b4 R hR hR2

#print axioms four_weight_rationalized

end LandauFourWeightGap
