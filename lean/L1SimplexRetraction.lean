import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped ENNReal NNReal

noncomputable section

namespace L1Renorming

abbrev RealL1 := lp (fun _ : ℕ => ℝ) (1 : ℝ≥0∞)

private theorem l1_norm_eq_tsum_abs (x : RealL1) :
    ‖x‖ = ∑' n : ℕ, |x n| := by
  simpa using
    (lp.norm_rpow_eq_tsum (p := (1 : ℝ≥0∞))
      (by norm_num : 0 < (1 : ℝ≥0∞).toReal) x)

def absSeq (x : RealL1) : RealL1 :=
  ⟨fun n => |x n|, by
    apply memℓp_gen
    simpa using
      ((lp.memℓp x).summable
        (by norm_num : 0 < (1 : ℝ≥0∞).toReal))⟩

theorem absSeq_norm (x : RealL1) : ‖absSeq x‖ = ‖x‖ := by
  calc
    ‖absSeq x‖ = ∑' n : ℕ, |absSeq x n| := l1_norm_eq_tsum_abs _
    _ = ∑' n : ℕ, |x n| := by
      apply tsum_congr
      intro n
      simp [absSeq]
    _ = ‖x‖ := (l1_norm_eq_tsum_abs x).symm

theorem absSeq_dist_le (x y : RealL1) :
    ‖absSeq x - absSeq y‖ ≤ ‖x - y‖ := by
  apply lp.norm_mono (p := (1 : ℝ≥0∞)) (by norm_num)
  intro n
  change abs (abs (x n) - abs (y n)) ≤ abs (x n - y n)
  exact abs_abs_sub_abs_le_abs_sub (x n) (y n)

def e₀ : RealL1 := lp.single (1 : ℝ≥0∞) 0 (1 : ℝ)

@[simp]
theorem e₀_norm : ‖e₀‖ = 1 := by
  simp [e₀]

theorem e₀_nonneg (n : ℕ) : 0 ≤ e₀ n := by
  by_cases hn : n = 0
  · subst n
    simp [e₀]
  · simp [e₀, hn]

def Rscale (x : RealL1) : ℝ := (max (1 : ℝ) ‖x‖)⁻¹

def Rfill (x : RealL1) : ℝ := max (0 : ℝ) (1 - ‖x‖)

def R (x : RealL1) : RealL1 :=
  Rscale x • absSeq x + Rfill x • e₀

theorem R_apply (x : RealL1) (n : ℕ) :
    R x n = Rscale x * |x n| + Rfill x * e₀ n := by
  rfl

theorem R_nonneg (x : RealL1) (n : ℕ) : 0 ≤ R x n := by
  rw [R_apply]
  have hscale : 0 ≤ Rscale x := by
    dsimp [Rscale]
    apply inv_nonneg.mpr
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  exact add_nonneg
    (mul_nonneg hscale (abs_nonneg _))
    (mul_nonneg (le_max_left _ _) (e₀_nonneg n))

private theorem scalar_coeff_bound (q r : ℝ) :
    |(max (1 : ℝ) q)⁻¹ - (max (1 : ℝ) r)⁻¹| * r
      + |max (0 : ℝ) (1 - q) - max (0 : ℝ) (1 - r)|
      ≤ |q - r| := by
  by_cases hq : q ≤ 1
  · by_cases hr : r ≤ 1
    · rw [max_eq_left hq, max_eq_left hr,
        max_eq_right (sub_nonneg.mpr hq),
        max_eq_right (sub_nonneg.mpr hr)]
      have hdiff : (1 - q) - (1 - r) = -(q - r) := by ring
      simp only [inv_one, sub_self, abs_zero, zero_mul, zero_add, hdiff, abs_neg, le_refl]
    · have hr1 : 1 ≤ r := le_of_not_ge hr
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hqr : q ≤ r := le_trans hq hr1
      have hinv : r⁻¹ ≤ 1 := (inv_le_one₀ hrpos).2 hr1
      have hterm : |1 - r⁻¹| * r = r - 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hinv)]
        field_simp [ne_of_gt hrpos]
      rw [max_eq_left hq, max_eq_right hr1,
        max_eq_right (sub_nonneg.mpr hq),
        max_eq_left (sub_nonpos.mpr hr1)]
      simp only [inv_one, sub_zero]
      rw [hterm, abs_of_nonneg (sub_nonneg.mpr hq),
        abs_of_nonpos (sub_nonpos.mpr hqr)]
      linarith
  · have hq1 : 1 ≤ q := le_of_not_ge hq
    have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    by_cases hr : r ≤ 1
    · have hqr : r ≤ q := le_trans hr hq1
      have hinv : q⁻¹ ≤ 1 := (inv_le_one₀ hqpos).2 hq1
      have hfill : |0 - (1 - r)| = 1 - r := by
        rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hr)]
      have hterm : |q⁻¹ - 1| * r + |0 - (1 - r)| = 1 - r / q := by
        rw [abs_of_nonpos (sub_nonpos.mpr hinv), hfill]
        field_simp [ne_of_gt hqpos]; ring
      have hquot : 1 - r / q = (q - r) / q := by
        field_simp [ne_of_gt hqpos]
      have hdiv : (q - r) / q ≤ q - r := by
        rw [div_le_iff₀ hqpos]
        nlinarith [mul_nonneg (sub_nonneg.mpr hqr)
          (sub_nonneg.mpr hq1)]
      rw [max_eq_right hq1, max_eq_left hr,
        max_eq_left (sub_nonpos.mpr hq1),
        max_eq_right (sub_nonneg.mpr hr)]
      simp only [inv_one]
      rw [hterm, hquot]
      simpa only [abs_of_nonneg (sub_nonneg.mpr hqr)] using hdiv
    · have hr1 : 1 ≤ r := le_of_not_ge hr
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hdiff : q⁻¹ - r⁻¹ = (r - q) / (q * r) := by
        field_simp [ne_of_gt hqpos, ne_of_gt hrpos]
      have hratio : |q⁻¹ - r⁻¹| * r = |q - r| / q := by
        rw [hdiff, abs_div, abs_of_pos (mul_pos hqpos hrpos),
          abs_sub_comm]
        field_simp [ne_of_gt hqpos, ne_of_gt hrpos]
      have hdiv : |q - r| / q ≤ |q - r| := by
        rw [div_le_iff₀ hqpos]
        nlinarith [mul_nonneg (abs_nonneg (q - r))
          (sub_nonneg.mpr hq1)]
      rw [max_eq_right hq1, max_eq_right hr1,
        max_eq_left (sub_nonpos.mpr hq1),
        max_eq_left (sub_nonpos.mpr hr1)]
      simp only [sub_self, abs_zero, add_zero]
      rw [hratio]
      exact hdiv

def SimplexPoint (x : RealL1) : Prop :=
  (∀ n : ℕ, 0 ≤ x n) ∧ ‖x‖ = 1

theorem R_maps_into_simplex (x : RealL1) : SimplexPoint (R x) := by
  constructor
  · exact R_nonneg x
  · have hbase : HasSum (fun n : ℕ => |x n|) ‖x‖ := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using
        (lp.hasSum_norm (p := (1 : ℝ≥0∞))
          (by norm_num : 0 < (1 : ℝ≥0∞).toReal) x)
    have he₀ : HasSum (fun n : ℕ => e₀ n) (1 : ℝ) := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one, fun n => abs_of_nonneg (e₀_nonneg n), e₀_norm] using
        (lp.hasSum_norm (p := (1 : ℝ≥0∞))
          (by norm_num : 0 < (1 : ℝ≥0∞).toReal) e₀)
    have hR : HasSum (fun n : ℕ => R x n)
        (Rscale x * ‖x‖ + Rfill x) := by
      simpa [R_apply] using
        (hbase.mul_left (Rscale x)).add (he₀.mul_left (Rfill x))
    rw [l1_norm_eq_tsum_abs]
    calc
      ∑' n : ℕ, |R x n| = ∑' n : ℕ, R x n := by
        apply tsum_congr
        intro n
        exact abs_of_nonneg (R_nonneg x n)
      _ = Rscale x * ‖x‖ + Rfill x := hR.tsum_eq
      _ = 1 := by
        by_cases hq : ‖x‖ ≤ 1
        · rw [Rscale, Rfill, max_eq_left hq,
            max_eq_right (sub_nonneg.mpr hq)]
          simp only [inv_one]
          ring
        · have hq1 : 1 ≤ ‖x‖ := le_of_not_ge hq
          have hqpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hq1
          rw [Rscale, Rfill, max_eq_right hq1,
            max_eq_left (sub_nonpos.mpr hq1)]
          rw [inv_mul_cancel₀ (ne_of_gt hqpos), add_zero]

theorem R_fixes_simplex (x : RealL1) (hx : SimplexPoint x) : R x = x := by
  apply Subtype.ext
  funext n
  rw [R_apply]
  simp [Rscale, Rfill, hx.2, abs_of_nonneg (hx.1 n)]

theorem R_dist_le_two (x y : RealL1) :
    dist (R x) (R y) ≤ (2 : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  let q : ℝ := ‖x‖
  let r : ℝ := ‖y‖
  let a : ℝ := Rscale x
  let c : ℝ := Rscale y
  let b : ℝ := Rfill x
  let d : ℝ := Rfill y
  have ha0 : 0 ≤ a := by
    dsimp [a, Rscale]
    apply inv_nonneg.mpr
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  have ha1 : a ≤ 1 := by
    change (max (1 : ℝ) ‖x‖)⁻¹ ≤ 1
    have hden : 1 ≤ max (1 : ℝ) ‖x‖ := le_max_left _ _
    exact (inv_le_one₀ (lt_of_lt_of_le zero_lt_one hden)).2 hden
  have hcoef : |a - c| * r + |b - d| ≤ |q - r| := by
    simpa [a, b, c, d, q, r, Rscale, Rfill] using
      (scalar_coeff_bound ‖x‖ ‖y‖)
  have hqr : |q - r| ≤ ‖x - y‖ := by
    simpa [q, r] using abs_norm_sub_norm_le x y
  have hdecomp :
      R x - R y =
        a • (absSeq x - absSeq y) +
          (a - c) • absSeq y + (b - d) • e₀ := by
    simp only [R, Rscale, Rfill, a, b, c, d, smul_sub, sub_smul]
    abel
  have hbound :
      ‖R x - R y‖ ≤
        a * ‖absSeq x - absSeq y‖ +
          |a - c| * ‖absSeq y‖ + |b - d| * ‖e₀‖ := by
    rw [hdecomp]
    calc
      ‖a • (absSeq x - absSeq y) +
          (a - c) • absSeq y + (b - d) • e₀‖
          ≤ ‖a • (absSeq x - absSeq y) +
              (a - c) • absSeq y‖ + ‖(b - d) • e₀‖ :=
            norm_add_le _ _
      _ ≤ (‖a • (absSeq x - absSeq y)‖ +
              ‖(a - c) • absSeq y‖) + ‖(b - d) • e₀‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ = |a| * ‖absSeq x - absSeq y‖ +
            |a - c| * ‖absSeq y‖ + |b - d| * ‖e₀‖ := by
              simp [norm_smul, Real.norm_eq_abs]
      _ = a * ‖absSeq x - absSeq y‖ +
            |a - c| * ‖absSeq y‖ + |b - d| * ‖e₀‖ := by
              rw [abs_of_nonneg ha0]
  have hfirst : a * ‖absSeq x - absSeq y‖ ≤ ‖x - y‖ := by
    calc
      a * ‖absSeq x - absSeq y‖ ≤ 1 * ‖absSeq x - absSeq y‖ :=
        mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)
      _ = ‖absSeq x - absSeq y‖ := by simp
      _ ≤ ‖x - y‖ := absSeq_dist_le x y
  calc
    ‖R x - R y‖ ≤ a * ‖absSeq x - absSeq y‖ +
          |a - c| * ‖absSeq y‖ + |b - d| * ‖e₀‖ := hbound
    _ = a * ‖absSeq x - absSeq y‖ +
          (|a - c| * r + |b - d|) := by
            rw [absSeq_norm, e₀_norm]
            simp [r, add_assoc]
    _ ≤ ‖x - y‖ + |q - r| := by
          calc
            _ = a * ‖absSeq x - absSeq y‖ +
                (|a - c| * r + |b - d|) := by ring
            _ ≤ ‖x - y‖ + |q - r| := add_le_add hfirst hcoef
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add le_rfl hqr
    _ = (2 : ℝ) * ‖x - y‖ := by ring

theorem R_lipschitz : LipschitzWith (2 : ℝ≥0) R := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using R_dist_le_two x y

end L1Renorming

#print axioms L1Renorming.R_maps_into_simplex
#print axioms L1Renorming.R_fixes_simplex
#print axioms L1Renorming.R_lipschitz
