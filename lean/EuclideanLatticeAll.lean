import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Complete single-file Lean 4.33.1 formalization of Theorem 1
(`24774082-euclidean-integer-lattice.tex` from `https://github.com/mycotto/math`)

Merged in topological dependency order from the 18 modular files:
1. `EuclideanLattice/Defs.lean`
2. `EuclideanLattice/SharedRounding.lean`
3. `EuclideanLattice/SmoothingFunc.lean`
4. `EuclideanLattice/LocalEstimate.lean`
5. `EuclideanLattice/GaussianSmooth.lean`
6. `EuclideanLattice/GaussianND.lean`
7. `EuclideanLattice/GaussianDeriv.lean`
8. `EuclideanLattice/RandomRound.lean`
9. `EuclideanLattice/SparseContinuity.lean`
10. `EuclideanLattice/UpperBound.lean`
11. `EuclideanLattice/Gluing.lean`
12. `EuclideanLattice/DyadicGlue.lean`
13. `EuclideanLattice/LowerBoundAux.lean`
14. `EuclideanLattice/LowerBound.lean`
15. `EuclideanLattice/LowerBoundMain.lean`
16. `EuclideanLattice/Flux.lean`
17. `EuclideanLattice/LowerBoundFinal.lean`
18. `EuclideanLattice.lean`

Target environment: Lean `4.33.1`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
-/

noncomputable section

-- ============================================================================
-- Module 1/18: EuclideanLattice/Defs.lean
-- ============================================================================
section ModuleDefs

namespace EuclideanLattice

/-- `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The integer lattice `ℤ^n` embedded in `ℝ^n`. -/
def intLattice (n : ℕ) : Set (Eucl n) :=
  {x | ∀ i : Fin n, ∃ k : ℤ, x i = (k : ℝ)}

/-- A consecutive (order-convex) set of integers containing at least two distinct elements.
Intervals may be bounded or unbounded on either side. -/
def IsConsecIntInterval (I : Set ℤ) : Prop :=
  (∀ a b c : ℤ, a ∈ I → c ∈ I → a ≤ b → b ≤ c → b ∈ I) ∧
  (∃ a b : ℤ, a ∈ I ∧ b ∈ I ∧ a ≠ b)

/-- A product of `n` consecutive integer intervals, each containing at least two integers. -/
def IsLatticeBox {n : ℕ} (B : Set (Eucl n)) : Prop :=
  ∃ I : Fin n → Set ℤ,
    (∀ i, IsConsecIntInterval (I i)) ∧
    B = {x | ∀ i : Fin n, ∃ k ∈ I i, x i = (k : ℝ)}

/-- The finite integer grid `B_m = {0, ..., m}^n`. -/
def unitCubeBox (n m : ℕ) : Set (Eucl n) :=
  {x | ∀ i : Fin n, ∃ k : ℤ, 0 ≤ k ∧ k ≤ (m : ℤ) ∧ x i = (k : ℝ)}

/-- The vertices `{0, 1}^n` of a unit cube. -/
def unitCube (n : ℕ) : Set (Eucl n) :=
  {x | ∀ i : Fin n, x i = 0 ∨ x i = 1}

/-- The rescaled cube vertices `Q = {-1, 1}^n`. -/
def signCube (n : ℕ) : Set (Eucl n) :=
  {x | ∀ i : Fin n, x i = -1 ∨ x i = 1}

/-- `L ≥ 1` is a valid Lipschitz extension constant from `A ⊆ ℝ^n` to `ℝ^n`
for all Banach-space-valued maps (in universe `u`). -/
def IsExtConst.{u} {n : ℕ} (A : Set (Eucl n)) (L : ℝ) : Prop :=
  ∃ hL : 1 ≤ L,
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : Eucl n → Y),
    LipschitzOnWith 1 f A →
    ∃ F : Eucl n → Y, Set.EqOn F f A ∧ LipschitzWith ⟨L, by linarith⟩ F

/-- The Euclidean Lipschitz extension modulus `E_n(A) = e(ℝ^n, A)`. -/
def En.{u} (n : ℕ) (A : Set (Eucl n)) : ℝ :=
  sInf {L : ℝ | IsExtConst.{u} A L}

/-- `B_m = {0, ..., m}^n` is a lattice box for every `m ≥ 1`. -/
lemma unitCubeBox_isLatticeBox {n m : ℕ} (hm : 1 ≤ m) :
    IsLatticeBox (unitCubeBox n m) := by
  refine ⟨fun _ => {k : ℤ | 0 ≤ k ∧ k ≤ m}, ?_, ?_⟩
  · intro _
    refine ⟨?_, ?_⟩
    · intro a b c ha hc hab hbc
      exact ⟨le_trans ha.1 hab, le_trans hbc hc.2⟩
    · refine ⟨0, 1, ⟨le_refl 0, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  · ext x
    simp [unitCubeBox, and_assoc]

/-- Every lattice box is a subset of `ℤ^n`. -/
lemma isLatticeBox_subset_intLattice {n : ℕ} {B : Set (Eucl n)} (hB : IsLatticeBox B) :
    B ⊆ intLattice n := by
  rcases hB with ⟨I, _, rfl⟩
  intro x hx i
  rcases hx i with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- Every consecutive integer interval contains two consecutive integers `a` and `a + 1`. -/
lemma IsConsecIntInterval.exists_pair {I : Set ℤ} (hI : IsConsecIntInterval I) :
    ∃ a : ℤ, a ∈ I ∧ (a + 1) ∈ I := by
  rcases hI with ⟨hconv, a, b, ha, hb, hab⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, ha, hconv a (a + 1) b ha hb (by omega) (by omega)⟩
  · exact ⟨b, hb, hconv b (b + 1) a hb ha (by omega) (by omega)⟩

/-- A `1`-Lipschitz retraction from `B` to `A ⊆ B` preserves extension constants. -/
lemma isExtConst_of_subset_retract.{u} {n : ℕ} {A B : Set (Eucl n)} {L : ℝ}
    (hAB : A ⊆ B)
    (r : Eucl n → Eucl n)
    (hr_lip : LipschitzWith 1 r)
    (hr_maps : Set.MapsTo r B A)
    (hr_fix : Set.EqOn r id A)
    (hL : IsExtConst.{u} B L) :
    IsExtConst.{u} A L := by
  refine ⟨hL.1, fun Y _ _ _ f hf => ?_⟩
  have hcomp_lip : LipschitzOnWith 1 (f ∘ r) B := by
    have := hf.comp (hr_lip.lipschitzOnWith (s := B)) hr_maps
    simpa only [mul_one] using this
  rcases hL.2 Y (f ∘ r) hcomp_lip with ⟨F, hF_eq, hF_lip⟩
  refine ⟨F, ?_, hF_lip⟩
  intro x hx
  calc F x = f (r x) := hF_eq (hAB hx)
    _ = f x := by rw [hr_fix hx, id_eq]

/-- Helper: clamping a real number to `[a, b]` is `1`-Lipschitz. -/
def clampReal (a b x : ℝ) : ℝ := max a (min b x)

lemma abs_min_sub_min_le (b x y : ℝ) : |min b x - min b y| ≤ |x - y| := by
  rcases le_total b x with hx | hx <;> rcases le_total b y with hy | hy
  · simp [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [min_eq_right hx, min_eq_right hy]

lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [max_eq_left hx, max_eq_left hy]

lemma clampReal_lipschitz (a b : ℝ) :
    LipschitzWith 1 (clampReal a b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clampReal]
  exact le_trans (abs_max_sub_max_le a (min b x) (min b y)) (abs_min_sub_min_le b x y)

lemma clampReal_eq_self {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    clampReal a b x = x := by
  dsimp [clampReal]
  rw [min_eq_right hxb, max_eq_right hax]

/-- Coordinatewise `1`-Lipschitz map on `Eucl n` is `1`-Lipschitz in Euclidean norm. -/
lemma lipschitzWith_one_of_coord {n : ℕ} (r : Fin n → ℝ → ℝ)
    (hr : ∀ i, LipschitzWith 1 (r i)) :
    LipschitzWith 1 (fun x : Eucl n => WithLp.toLp 2 (fun i => r i (x i))) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have hi := (lipschitzWith_iff_dist_le_mul.mp (hr i)) (x i) (y i)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hi ⊢
  nlinarith [abs_nonneg (r i (x i) - r i (y i)), abs_nonneg (x i - y i)]

/-- Translation invariance of `IsExtConst`. -/
lemma isExtConst_translate.{u} {n : ℕ} (A : Set (Eucl n)) (a : Eucl n) (L : ℝ)
    (hL : IsExtConst.{u} ((· + a) '' A) L) :
    IsExtConst.{u} A L := by
  refine ⟨hL.1, fun Y _ _ _ f hf => ?_⟩
  have hf' : LipschitzOnWith 1 (fun x => f (x - a)) ((· + a) '' A) := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [add_sub_cancel_right, dist_add_right] using hf x hx y hy
  rcases hL.2 Y (fun x => f (x - a)) hf' with ⟨F, hF_eq, hF_lip⟩
  refine ⟨fun x => F (x + a), ?_, ?_⟩
  · intro x hx
    simpa only [add_sub_cancel_right] using hF_eq ⟨x, hx, rfl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hF_lip.dist_le_mul (x + a) (y + a)
    simpa only [dist_add_right] using h

/-- Scaling invariance of `IsExtConst` (for `c > 0`). -/
lemma isExtConst_smul.{u} {n : ℕ} (A : Set (Eucl n)) (c : ℝ) (hc : 0 < c) (L : ℝ)
    (hL : IsExtConst.{u} ((c • ·) '' A) L) :
    IsExtConst.{u} A L := by
  refine ⟨hL.1, fun Y _ _ _ f hf => ?_⟩
  have hf' : LipschitzOnWith 1 (fun x => c • f (c⁻¹ • x)) ((c • ·) '' A) := by
    rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h1 := hf x hx y hy
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, inv_smul_smul₀ hc.ne', ← smul_sub,
      norm_smul, Real.norm_of_nonneg hc.le] at h1 ⊢
    exact mul_le_mul_of_nonneg_left h1 hc.le
  rcases hL.2 Y (fun x => c • f (c⁻¹ • x)) hf' with ⟨F, hF_eq, hF_lip⟩
  refine ⟨fun x => c⁻¹ • F (c • x), ?_, ?_⟩
  · intro x hx
    have h := hF_eq ⟨x, hx, rfl⟩
    simp only [inv_smul_smul₀ hc.ne'] at h ⊢
    rw [h, inv_smul_smul₀ hc.ne']
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hF_lip.dist_le_mul (c • x) (c • y)
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      Real.norm_of_nonneg hc.le] at h ⊢
    calc c⁻¹ * ‖F (c • x) - F (c • y)‖
        ≤ c⁻¹ * (L * (c * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
      _ = L * ‖x - y‖ := by field_simp [hc.ne']

/-- Every extension constant for `ℤ^n` is also an extension constant for any lattice box `B`. -/
lemma isExtConst_box_of_intLattice.{u} {n : ℕ} {B : Set (Eucl n)} (hB : IsLatticeBox B) {L : ℝ}
    (hL : IsExtConst.{u} (intLattice n) L) :
    IsExtConst.{u} B L := by
  classical
  have hsub := isLatticeBox_subset_intLattice hB
  rcases hB with ⟨I, hI, rfl⟩
  have hreal_ret : ∀ i : Fin n, ∃ ρ : ℝ → ℝ,
      LipschitzWith 1 ρ ∧
      (∀ k : ℤ, ∃ m ∈ I i, ρ (k : ℝ) = (m : ℝ)) ∧
      (∀ k ∈ I i, ρ (k : ℝ) = (k : ℝ)) := by
    intro i
    rcases (hI i).2 with ⟨a₀, _, ha₀, _, _⟩
    by_cases hlow : ∃ lo ∈ I i, ∀ k ∈ I i, lo ≤ k
    · by_cases hhigh : ∃ hi ∈ I i, ∀ k ∈ I i, k ≤ hi
      · rcases hlow with ⟨lo, hloI, hlo_le⟩
        rcases hhigh with ⟨hi, hhiI, hhi_le⟩
        have hlohi : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (hlo_le hi hhiI)
        refine ⟨clampReal lo hi, clampReal_lipschitz lo hi, ?_, ?_⟩
        · intro k
          by_cases hk1 : k ≤ lo
          · refine ⟨lo, hloI, ?_⟩
            dsimp [clampReal]
            rw [min_eq_right (by exact_mod_cast le_trans hk1 (hlo_le hi hhiI)),
                max_eq_left (by exact_mod_cast hk1)]
          · by_cases hk2 : hi ≤ k
            · refine ⟨hi, hhiI, ?_⟩
              dsimp [clampReal]
              rw [min_eq_left (by exact_mod_cast hk2), max_eq_right hlohi]
            · push Not at hk1 hk2
              refine ⟨k, (hI i).1 lo k hi hloI hhiI (le_of_lt hk1) (le_of_lt hk2), ?_⟩
              exact clampReal_eq_self (by exact_mod_cast hk1.le) (by exact_mod_cast hk2.le)
        · intro k hk
          exact clampReal_eq_self (by exact_mod_cast hlo_le k hk) (by exact_mod_cast hhi_le k hk)
      · rcases hlow with ⟨lo, hloI, hlo_le⟩
        refine ⟨fun x => max (lo : ℝ) x, ?_, ?_, ?_⟩
        · rw [lipschitzWith_iff_dist_le_mul]
          intro x y
          simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_max_sub_max_le (lo : ℝ) x y
        · intro k
          by_cases hk : k ≤ lo
          · exact ⟨lo, hloI, max_eq_left (by exact_mod_cast hk)⟩
          · push Not at hk
            have hc : ∃ c ∈ I i, k ≤ c := by
              by_contra hnot
              push Not at hnot
              have hS : (Finset.Icc lo k |>.filter (· ∈ I i)).Nonempty :=
                ⟨lo, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, le_of_lt hk⟩, hloI⟩⟩
              let m := (Finset.Icc lo k |>.filter (· ∈ I i)).max' hS
              have hmS := Finset.max'_mem _ hS
              exact hhigh ⟨m, (Finset.mem_filter.mp hmS).2, fun b hb =>
                Finset.le_max' _ b
                  (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo_le b hb, (hnot b hb).le⟩, hb⟩)⟩
            rcases hc with ⟨c, hcI, hkc⟩
            exact ⟨k, (hI i).1 lo k c hloI hcI hk.le hkc,
              max_eq_right (by exact_mod_cast hk.le)⟩
        · intro k hk
          exact max_eq_right (by exact_mod_cast hlo_le k hk)
    · by_cases hhigh : ∃ hi ∈ I i, ∀ k ∈ I i, k ≤ hi
      · rcases hhigh with ⟨hi, hhiI, hhi_le⟩
        refine ⟨fun x => min (hi : ℝ) x, ?_, ?_, ?_⟩
        · rw [lipschitzWith_iff_dist_le_mul]
          intro x y
          simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_min_sub_min_le (hi : ℝ) x y
        · intro k
          by_cases hk : hi ≤ k
          · exact ⟨hi, hhiI, min_eq_left (by exact_mod_cast hk)⟩
          · push Not at hk
            have ha : ∃ a ∈ I i, a ≤ k := by
              by_contra hnot
              push Not at hnot
              have hS : (Finset.Icc k hi |>.filter (· ∈ I i)).Nonempty :=
                ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.le, le_refl _⟩, hhiI⟩⟩
              let m := (Finset.Icc k hi |>.filter (· ∈ I i)).min' hS
              have hmS := Finset.min'_mem _ hS
              exact hlow ⟨m, (Finset.mem_filter.mp hmS).2, fun b hb =>
                Finset.min'_le _ b
                  (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hnot b hb).le, hhi_le b hb⟩, hb⟩)⟩
            rcases ha with ⟨a, haI, hak⟩
            exact ⟨k, (hI i).1 a k hi haI hhiI hak hk.le,
              min_eq_right (by exact_mod_cast hk.le)⟩
        · intro k hk
          exact min_eq_right (by exact_mod_cast hhi_le k hk)
      · refine ⟨id, LipschitzWith.id, ?_, fun _ _ => rfl⟩
        intro k
        have ha : ∃ a ∈ I i, a ≤ k := by
          by_contra hnot
          push Not at hnot
          have hS : (Finset.Icc k a₀ |>.filter (· ∈ I i)).Nonempty :=
            ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hnot a₀ ha₀).le, le_refl _⟩, ha₀⟩⟩
          let m := (Finset.Icc k a₀ |>.filter (· ∈ I i)).min' hS
          have hmS := Finset.min'_mem _ hS
          exact hlow ⟨m, (Finset.mem_filter.mp hmS).2, fun b hb => by
            by_cases hle : a₀ ≤ b
            · exact le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).2 hle
            · push Not at hle
              exact Finset.min'_le _ b
                (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hnot b hb).le, hle.le⟩, hb⟩)⟩
        have hc : ∃ c ∈ I i, k ≤ c := by
          by_contra hnot
          push Not at hnot
          have hS : (Finset.Icc a₀ k |>.filter (· ∈ I i)).Nonempty :=
            ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, (hnot a₀ ha₀).le⟩, ha₀⟩⟩
          let m := (Finset.Icc a₀ k |>.filter (· ∈ I i)).max' hS
          have hmS := Finset.max'_mem _ hS
          exact hhigh ⟨m, (Finset.mem_filter.mp hmS).2, fun b hb => by
            by_cases hle : b ≤ a₀
            · exact le_trans hle (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
            · push Not at hle
              exact Finset.le_max' _ b
                (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle.le, (hnot b hb).le⟩, hb⟩)⟩
        rcases ha with ⟨a, haI, hak⟩
        rcases hc with ⟨c, hcI, hkc⟩
        exact ⟨k, (hI i).1 a k c haI hcI hak hkc, rfl⟩
  choose ρ hρ_lip hρ_maps hρ_fix using hreal_ret
  let r : Eucl n → Eucl n := fun x => WithLp.toLp 2 (fun i => ρ i (x i))
  exact isExtConst_of_subset_retract hsub r (lipschitzWith_one_of_coord ρ hρ_lip)
    (fun x hx i => by
      rcases hx i with ⟨k, hk⟩
      rcases hρ_maps i k with ⟨m, hmI, hkm⟩
      refine ⟨m, hmI, ?_⟩
      simpa [r, hk] using hkm)
    (fun x hx => by
      ext i
      rcases hx i with ⟨k, hkI, hxk⟩
      simpa [r, hxk] using hρ_fix i k hkI)
    hL

/-- Every extension constant for a lattice box `B` is also an extension constant for `unitCube n`. -/
lemma isExtConst_unitCube_of_box.{u} {n : ℕ} {B : Set (Eucl n)} (hB : IsLatticeBox B) {L : ℝ}
    (hL : IsExtConst.{u} B L) :
    IsExtConst.{u} (unitCube n) L := by
  rcases hB with ⟨I, hI, rfl⟩
  have hpair : ∀ i : Fin n, ∃ a : ℤ, a ∈ I i ∧ (a + 1) ∈ I i :=
    fun i => (hI i).exists_pair
  choose a ha0 ha1 using hpair
  let av : Eucl n := WithLp.toLp 2 (fun i => (a i : ℝ))
  let cell : Set (Eucl n) := {x | ∀ i : Fin n, x i = (a i : ℝ) ∨ x i = ((a i + 1 : ℤ) : ℝ)}
  have hcell_sub : cell ⊆ {x | ∀ i : Fin n, ∃ k ∈ I i, x i = (k : ℝ)} := by
    intro x hx i
    rcases hx i with h0 | h1
    · exact ⟨a i, ha0 i, h0⟩
    · exact ⟨a i + 1, ha1 i, h1⟩
  have hcell_ext : IsExtConst.{u} cell L := by
    let r : Eucl n → Eucl n :=
      fun x => WithLp.toLp 2 (fun i => clampReal (a i : ℝ) ((a i : ℝ) + 1) (x i))
    exact isExtConst_of_subset_retract hcell_sub r
      (lipschitzWith_one_of_coord _ (fun i => clampReal_lipschitz _ _))
      (fun x hx i => by
        rcases hx i with ⟨k, _, hxk⟩
        simp only [r, hxk]
        by_cases h1 : k ≤ a i
        · left
          dsimp [clampReal]
          rw [min_eq_right (by exact_mod_cast (show k ≤ a i + 1 by omega)),
              max_eq_left (by exact_mod_cast h1)]
        · right
          have h2 : a i + 1 ≤ k := by omega
          dsimp [clampReal]
          rw [min_eq_left (by exact_mod_cast h2), max_eq_right (by linarith)]
          push_cast; ring)
      (fun x hx => by
        ext i
        rcases hx i with h0 | h1
        · simpa [r, h0] using clampReal_eq_self (le_refl (a i : ℝ)) (by linarith)
        · have h1' : x i = (a i : ℝ) + 1 := by simpa using h1
          simpa [r, h1'] using
            clampReal_eq_self (by linarith : (a i : ℝ) ≤ (a i : ℝ) + 1) (le_refl _))
      hL
  apply isExtConst_translate (unitCube n) av L
  have heq : ((· + av) '' unitCube n) = cell := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      rcases hx i with h0 | h1
      · left; simp [av, h0]
      · right; simp [av, h1]; ring
    · intro hy
      refine ⟨y - av, ?_, sub_add_cancel y av⟩
      intro i
      rcases hy i with h0 | h1
      · left; simp [av, h0]
      · right; simp [av, h1]
  rw [heq]
  exact hcell_ext

/-- Every extension constant for `unitCube n` is an extension constant for `signCube n`. -/
lemma isExtConst_signCube_of_unitCube.{u} {n : ℕ} {L : ℝ}
    (hL : IsExtConst.{u} (unitCube n) L) :
    IsExtConst.{u} (signCube n) L := by
  let ones : Eucl n := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let half : ℝ := 1 / 2
  apply isExtConst_translate (signCube n) ones L
  apply isExtConst_smul ((· + ones) '' signCube n) half (by norm_num [half]) L
  have heq : ((half • ·) '' ((· + ones) '' signCube n)) = unitCube n := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
      rcases hx i with hm | hp
      · left; simp [half, ones, hm]
      · right; simp [half, ones, hp]; norm_num
    · intro hy
      refine ⟨(2 : ℝ) • y, ⟨(2 : ℝ) • y - ones, ?_, sub_add_cancel _ _⟩, ?_⟩
      · intro i
        rcases hy i with h0 | h1
        · left; simp [ones, h0]
        · right; simp [ones, h1]; norm_num
      · ext i; simp [half]
  rw [heq]
  exact hL

/-- Monotonicity of `En` across any lattice box `B` and `intLattice n`. -/
theorem En_box_le_intLattice.{u} {n : ℕ} {B : Set (Eucl n)} (hB : IsLatticeBox B)
    (hne : {L : ℝ | IsExtConst.{u} (intLattice n) L}.Nonempty) :
    En.{u} n B ≤ En.{u} n (intLattice n) := by
  apply csInf_le_csInf
  · exact ⟨1, fun L hL => hL.1⟩
  · exact hne
  · intro L hL
    exact isExtConst_box_of_intLattice hB hL

/-- Monotonicity of `En` across `signCube n` and any lattice box `B`. -/
theorem En_signCube_le_box.{u} {n : ℕ} {B : Set (Eucl n)} (hB : IsLatticeBox B)
    (hne : {L : ℝ | IsExtConst.{u} B L}.Nonempty) :
    En.{u} n (signCube n) ≤ En.{u} n B := by
  apply csInf_le_csInf
  · exact ⟨1, fun L hL => hL.1⟩
  · exact hne
  · intro L hL
    exact isExtConst_signCube_of_unitCube (isExtConst_unitCube_of_box hB hL)

end EuclideanLattice

end ModuleDefs

-- ============================================================================
-- Module 2/18: EuclideanLattice/SharedRounding.lean
-- ============================================================================
section ModuleSharedRounding

open MeasureTheory Set
open scoped Interval

namespace EuclideanLattice.SharedRounding

private def F (d t : ℝ) : ℝ :=
  ((Int.floor (d + t) : ℝ) - (Int.floor t : ℝ)) ^ 2

private theorem F_periodic (d : ℝ) : Function.Periodic (F d) 1 := by
  intro t
  unfold F
  rw [show d + (t + 1) = (d + t) + 1 by ring]
  simp only [Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

private theorem F_moment (d : ℝ) :
    (∫ t in (0 : ℝ)..1, F d t) =
      d ^ 2 + Int.fract d * (1 - Int.fract d) := by
  let n : ℤ := Int.floor d
  let r : ℝ := Int.fract d
  let c : ℝ := 1 - r
  have hr0 : 0 ≤ r := Int.fract_nonneg d
  have hr1 : r < 1 := Int.fract_lt_one d
  have hd : d = (n : ℝ) + r := by
    change d = (Int.floor d : ℝ) + (d - (Int.floor d : ℝ))
    ring
  have hc : c = 1 - r := rfl
  have h0c : (0 : ℝ) ≤ c := by linarith [hc, hr1]
  have hc1 : c ≤ 1 := by linarith [hc, hr0]
  have hlo : Set.EqOn (F d) (fun _ : ℝ => (n : ℝ) ^ 2) (Set.Ioo 0 c) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htc : t < c := ht.2
    have ht1 : t < 1 := lt_of_lt_of_le htc hc1
    have hft : Int.floor t = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨ht0.le, ht1⟩
    have hfd : Int.floor (d + t) = n := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith [hd, hc, hr0, ht0, htc]
    simp only [F, hft, hfd, Int.cast_zero, sub_zero]
  have hhi : Set.EqOn (F d) (fun _ : ℝ => ((n : ℝ) + 1) ^ 2) (Set.Ioo c 1) := by
    intro t ht
    have hct : c < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht0 : 0 < t := lt_of_le_of_lt h0c hct
    have hft : Int.floor t = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨ht0.le, ht1⟩
    have hfd : Int.floor (d + t) = n + 1 := by
      apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith [hd, hc, hct, ht1, hr1]
    simp only [F, hft, hfd, Int.cast_zero, Int.cast_add, Int.cast_one, sub_zero]
  have hIlo : IntervalIntegrable (F d) volume 0 c := by
    apply (intervalIntegrable_const (μ := volume) (a := (0 : ℝ))
      (b := c) (c := (n : ℝ) ^ 2)).congr_uIoo
    rw [Set.uIoo_of_le h0c]
    exact hlo.symm
  have hIhi : IntervalIntegrable (F d) volume c 1 := by
    apply (intervalIntegrable_const (μ := volume) (a := c)
      (b := (1 : ℝ)) (c := ((n : ℝ) + 1) ^ 2)).congr_uIoo
    rw [Set.uIoo_of_le hc1]
    exact hhi.symm
  calc
    (∫ t in (0 : ℝ)..1, F d t) =
        (∫ t in (0 : ℝ)..c, F d t) + (∫ t in c..1, F d t) :=
      (intervalIntegral.integral_add_adjacent_intervals hIlo hIhi).symm
    _ = (∫ _t in (0 : ℝ)..c, (n : ℝ) ^ 2) +
        (∫ _t in c..1, ((n : ℝ) + 1) ^ 2) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le h0c hlo,
        intervalIntegral.integral_congr_Ioo_of_le hc1 hhi]
    _ = c * (n : ℝ) ^ 2 + (1 - c) * ((n : ℝ) + 1) ^ 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ = ((n : ℝ) + r) ^ 2 + r * (1 - r) := by
      rw [hc]; ring
    _ = d ^ 2 + Int.fract d * (1 - Int.fract d) := by
      rw [← hd]

private theorem ordered_moment (z w : ℝ) (h : w ≤ z) :
    (∫ u in (0 : ℝ)..1,
      ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
      (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
  let d : ℝ := z - w
  calc
    (∫ u in (0 : ℝ)..1,
        ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
        (∫ u in (0 : ℝ)..1, F d (u + w)) := by
      apply intervalIntegral.integral_congr
      intro u _hu
      unfold F
      simp only []
      rw [show d + (u + w) = z + u by dsimp [d]; ring, add_comm u w]
    _ = (∫ t in w..w + 1, F d t) := by
      simpa only [zero_add, add_comm (1 : ℝ) w] using
        (intervalIntegral.integral_comp_add_right (a := (0 : ℝ))
          (b := (1 : ℝ)) (F d) w)
    _ = (∫ t in (0 : ℝ)..1, F d t) := by
      simpa only [zero_add] using (F_periodic d).intervalIntegral_add_eq w 0
    _ = d ^ 2 + Int.fract d * (1 - Int.fract d) := F_moment d
    _ = (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
      simp only [d, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Second moment for shared uniform rounding, with no restriction on either input. -/
theorem shared_rounding_second_moment (z w : ℝ) :
    (∫ u in (0 : ℝ)..1,
      ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
      (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
  by_cases h : w ≤ z
  · exact ordered_moment z w h
  · have hz : z ≤ w := le_of_lt (lt_of_not_ge h)
    calc
      (∫ u in (0 : ℝ)..1,
          ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
          (∫ u in (0 : ℝ)..1,
            ((Int.floor (w + u) : ℝ) - (Int.floor (z + u) : ℝ)) ^ 2) := by
        apply intervalIntegral.integral_congr
        intro u _hu; ring
      _ = (w - z) ^ 2 + Int.fract |w - z| * (1 - Int.fract |w - z|) :=
        ordered_moment w z hz
      _ = (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
        rw [abs_sub_comm w z]; ring

/-- Elementary inequality `fract r * (1 - fract r) ≤ r` for `r ≥ 0`. -/
lemma fract_mul_one_sub_le (r : ℝ) (hr : 0 ≤ r) :
    Int.fract r * (1 - Int.fract r) ≤ r := by
  have hf0 : 0 ≤ Int.fract r := Int.fract_nonneg r
  have hfl : Int.fract r ≤ r := by
    rw [Int.fract]
    have h0 : (0 : ℝ) ≤ (Int.floor r : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hr
    linarith
  nlinarith

/-- One-dimensional bound `E[(⌊z+U⌋ - ⌊w+U⌋)^2] ≤ (z - w)^2 + |z - w|`. -/
theorem shared_rounding_second_moment_le (z w : ℝ) :
    (∫ u in (0 : ℝ)..1,
      ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) ≤
      (z - w) ^ 2 + |z - w| := by
  rw [shared_rounding_second_moment]
  linarith [fract_mul_one_sub_le |z - w| (abs_nonneg _)]

end EuclideanLattice.SharedRounding

end ModuleSharedRounding

-- ============================================================================
-- Module 3/18: EuclideanLattice/SmoothingFunc.lean
-- ============================================================================
section ModuleSmoothingFunc

namespace EuclideanLattice

/-- The 1D transition profile `p(u)` on `ℝ`:
`0` for `u ≤ 1/4`, `sin²(π(u - 1/4))` for `1/4 ≤ u ≤ 3/4`, `1` for `u ≥ 3/4`. -/
def smoothP (u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then 0
  else if u ≤ 3 / 4 then Real.sin (Real.pi * (u - 1 / 4)) ^ 2
  else 1

/-- Explicit derivative of `smoothP`. -/
def smoothPDeriv (u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then 0
  else if u ≤ 3 / 4 then
    2 * Real.pi * Real.sin (Real.pi * (u - 1 / 4)) * Real.cos (Real.pi * (u - 1 / 4))
  else 0

lemma smoothP_nonneg (u : ℝ) : 0 ≤ smoothP u := by
  unfold smoothP
  split_ifs
  · exact le_refl 0
  · exact sq_nonneg _
  · exact zero_le_one

lemma smoothP_le_one (u : ℝ) : smoothP u ≤ 1 := by
  unfold smoothP
  split_ifs
  · exact zero_le_one
  · exact Real.sin_sq_le_one _
  · exact le_refl 1

lemma smoothP_zero : smoothP 0 = 0 := by
  unfold smoothP; norm_num

lemma smoothP_one : smoothP 1 = 1 := by
  unfold smoothP; norm_num

lemma smoothP_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 4) : smoothP u = 0 := by
  unfold smoothP; exact if_pos hu

lemma smoothP_eq_one_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : smoothP u = 1 := by
  unfold smoothP
  split_ifs with h1 h2
  · linarith
  · have : u = 3 / 4 := le_antisymm h2 hu
    subst this
    have : Real.pi * ((3 : ℝ) / 4 - 1 / 4) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]; norm_num
  · rfl

lemma smoothPDeriv_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 4) : smoothPDeriv u = 0 := by
  unfold smoothPDeriv; exact if_pos hu

lemma smoothPDeriv_eq_zero_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : smoothPDeriv u = 0 := by
  unfold smoothPDeriv
  split_ifs with h1 h2
  · linarith
  · have : u = 3 / 4 := le_antisymm h2 hu
    subst this
    have : Real.pi * ((3 : ℝ) / 4 - 1 / 4) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]; ring
  · rfl

/-- Exact identity `p'(u) = 2π √(p(u)(1 - p(u)))` for all `u : ℝ`. -/
theorem smoothPDeriv_eq_sqrt (u : ℝ) :
    smoothPDeriv u = 2 * Real.pi * Real.sqrt (smoothP u * (1 - smoothP u)) := by
  unfold smoothPDeriv smoothP
  split_ifs with h1 h2
  · simp
  · have hθ0 : 0 ≤ Real.pi * (u - 1 / 4) :=
      mul_nonneg Real.pi_pos.le (by linarith)
    have hθ1 : Real.pi * (u - 1 / 4) ≤ Real.pi / 2 := by
      have := Real.pi_pos
      nlinarith
    have hsin : 0 ≤ Real.sin (Real.pi * (u - 1 / 4)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have hcos : 0 ≤ Real.cos (Real.pi * (u - 1 / 4)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
    have htrig : 1 - Real.sin (Real.pi * (u - 1 / 4)) ^ 2 =
        Real.cos (Real.pi * (u - 1 / 4)) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * (u - 1 / 4))
      linarith
    rw [htrig, ← mul_pow, Real.sqrt_sq (mul_nonneg hsin hcos)]
    ring
  · simp

lemma smoothPDeriv_nonneg (u : ℝ) : 0 ≤ smoothPDeriv u := by
  rw [smoothPDeriv_eq_sqrt]
  exact mul_nonneg (by linarith [Real.pi_pos]) (Real.sqrt_nonneg _)

/-- Sharp bound `p'(u) ≤ π` for all `u : ℝ`. -/
theorem smoothPDeriv_le_pi (u : ℝ) : smoothPDeriv u ≤ Real.pi := by
  rw [smoothPDeriv_eq_sqrt]
  have hp0 : 0 ≤ smoothP u := smoothP_nonneg u
  have hp1 : smoothP u ≤ 1 := smoothP_le_one u
  have hprod : smoothP u * (1 - smoothP u) ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (smoothP u - 1 / 2)]
  have hsqrt : Real.sqrt (smoothP u * (1 - smoothP u)) ≤ 1 / 2 := by
    calc Real.sqrt (smoothP u * (1 - smoothP u))
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  nlinarith [Real.pi_pos]

/-- `smoothP` has derivative `smoothPDeriv u` at every point `u : ℝ`. -/
theorem smoothP_hasDerivAt (u : ℝ) : HasDerivAt smoothP (smoothPDeriv u) u := by
  have hmid : ∀ x : ℝ, HasDerivAt (fun t => Real.sin (Real.pi * (t - 1 / 4)) ^ 2)
      (2 * Real.pi * Real.sin (Real.pi * (x - 1 / 4)) * Real.cos (Real.pi * (x - 1 / 4))) x := by
    intro x
    have hlin : HasDerivAt (fun t => Real.pi * (t - 1 / 4)) Real.pi x := by
      simpa using ((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).const_mul Real.pi
    have hsin : HasDerivAt (fun t => Real.sin (Real.pi * (t - 1 / 4)))
        (Real.cos (Real.pi * (x - 1 / 4)) * Real.pi) x := hlin.sin
    have hsq : HasDerivAt (fun t => Real.sin (Real.pi * (t - 1 / 4)) * Real.sin (Real.pi * (t - 1 / 4)))
        ((Real.cos (Real.pi * (x - 1 / 4)) * Real.pi) * Real.sin (Real.pi * (x - 1 / 4)) +
         Real.sin (Real.pi * (x - 1 / 4)) * (Real.cos (Real.pi * (x - 1 / 4)) * Real.pi)) x := hsin.mul hsin
    simpa only [sq] using (hsq.congr_deriv (by ring))
  by_cases h1 : u < 1 / 4
  · rw [smoothPDeriv_eq_zero_of_le h1.le]
    have hev : smoothP =ᶠ[nhds u] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h1] with x hx
      exact smoothP_eq_zero_of_le hx.le
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : u = 1 / 4
    · subst h2
      rw [smoothPDeriv_eq_zero_of_le (le_refl _)]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      -- From the left it's 0; from the right it agrees with sin²(π t).
      have hleft : HasDerivWithinAt smoothP 0 (Set.Iic (1 / 4 : ℝ)) (1 / 4) := by
        refine (hasDerivWithinAt_const (1 / 4 : ℝ) (Set.Iic (1 / 4 : ℝ)) (0 : ℝ)).congr ?_ ?_
        · intro x hx; exact smoothP_eq_zero_of_le hx
        · exact smoothP_eq_zero_of_le (le_refl _)
      have hright : HasDerivWithinAt smoothP 0 (Set.Ici (1 / 4 : ℝ)) (1 / 4) := by
        have hmid_val : 2 * Real.pi * Real.sin (Real.pi * ((1 : ℝ) / 4 - 1 / 4)) *
            Real.cos (Real.pi * ((1 : ℝ) / 4 - 1 / 4)) = 0 := by simp
        have h1' : HasDerivWithinAt (fun t => Real.sin (Real.pi * (t - 1 / 4)) ^ 2) 0
            (Set.Ici (1 / 4 : ℝ)) (1 / 4) := by
          rw [← hmid_val]; exact (hmid (1 / 4)).hasDerivWithinAt
        refine h1'.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) / 4 < 3 / 4)),
            self_mem_nhdsWithin] with x hxlt hxge
          unfold smoothP
          split_ifs with ha hb
          · have : x = 1 / 4 := le_antisymm ha hxge
            subst this; simp
          · rfl
          · exact absurd (Set.mem_Iio.mp hxlt) (not_lt.mpr (le_of_not_ge hb))
        · simp [smoothP]
      have := hleft.union hright
      rw [Set.Iic_union_Ici] at this
      exact (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivWithinAt_univ.mp this))
    · have h1gt : 1 / 4 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : u < 3 / 4
      · have heq_d : smoothPDeriv u =
            2 * Real.pi * Real.sin (Real.pi * (u - 1 / 4)) * Real.cos (Real.pi * (u - 1 / 4)) := by
          unfold smoothPDeriv
          rw [if_neg (not_le.mpr h1gt), if_pos h3.le]
        rw [heq_d]
        have hev : smoothP =ᶠ[nhds u] fun t => Real.sin (Real.pi * (t - 1 / 4)) ^ 2 := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨h1gt, h3⟩] with x hx
          unfold smoothP
          rw [if_neg (not_le.mpr hx.1), if_pos hx.2.le]
        exact (hmid u).congr_of_eventuallyEq hev
      · by_cases h4 : u = 3 / 4
        · subst h4
          rw [smoothPDeriv_eq_zero_of_ge (le_refl _)]
          have hleft : HasDerivWithinAt smoothP 0 (Set.Iic (3 / 4 : ℝ)) (3 / 4) := by
            have hmid_val : 2 * Real.pi * Real.sin (Real.pi * ((3 : ℝ) / 4 - 1 / 4)) *
                Real.cos (Real.pi * ((3 : ℝ) / 4 - 1 / 4)) = 0 := by
              have : Real.pi * ((3 : ℝ) / 4 - 1 / 4) = Real.pi / 2 := by ring
              rw [this, Real.cos_pi_div_two]; ring
            have h1' : HasDerivWithinAt (fun t => Real.sin (Real.pi * (t - 1 / 4)) ^ 2) 0
                (Set.Iic (3 / 4 : ℝ)) (3 / 4) := by
              rw [← hmid_val]; exact (hmid (3 / 4)).hasDerivWithinAt
            refine h1'.congr_of_eventuallyEq ?_ ?_
            · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) / 4 < 3 / 4)),
                self_mem_nhdsWithin] with x hxgt hxle
              unfold smoothP
              rw [if_neg (not_le.mpr (Set.mem_Ioi.mp hxgt)), if_pos (Set.mem_Iic.mp hxle)]
            · rw [smoothP_eq_one_of_ge (le_refl _)]
              have : Real.pi * ((3 : ℝ) / 4 - 1 / 4) = Real.pi / 2 := by ring
              rw [this, Real.sin_pi_div_two]; norm_num
          have hright : HasDerivWithinAt smoothP 0 (Set.Ici (3 / 4 : ℝ)) (3 / 4) := by
            refine (hasDerivWithinAt_const (3 / 4 : ℝ) (Set.Ici (3 / 4 : ℝ)) (1 : ℝ)).congr ?_ ?_
            · intro x hx; exact smoothP_eq_one_of_ge hx
            · exact smoothP_eq_one_of_ge (le_refl _)
          have := hleft.union hright
          rw [Set.Iic_union_Ici] at this
          exact hasDerivWithinAt_univ.mp this
        · have h3gt : 3 / 4 < u := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          rw [smoothPDeriv_eq_zero_of_ge h3gt.le]
          have hev : smoothP =ᶠ[nhds u] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds h3gt] with x hx
            exact smoothP_eq_one_of_ge hx.le
          exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

lemma smoothP_continuous : Continuous smoothP :=
  continuous_iff_continuousAt.mpr fun u => (smoothP_hasDerivAt u).continuousAt

/-- The 1D transition map `η(x) = ⌊x⌋ + p(x - ⌊x⌋)`. -/
def eta (x : ℝ) : ℝ :=
  (Int.floor x : ℝ) + smoothP (Int.fract x)

/-- Explicit derivative of `η`. -/
def etaDeriv (x : ℝ) : ℝ :=
  smoothPDeriv (Int.fract x)

lemma eta_int (k : ℤ) : eta (k : ℝ) = (k : ℝ) := by
  simp [eta, smoothP_zero]

lemma eta_add_int (x : ℝ) (k : ℤ) : eta (x + k) = eta x + k := by
  simp only [eta, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

lemma etaDeriv_nonneg (x : ℝ) : 0 ≤ etaDeriv x :=
  smoothPDeriv_nonneg _

lemma etaDeriv_le_pi (x : ℝ) : etaDeriv x ≤ Real.pi :=
  smoothPDeriv_le_pi _

lemma etaDeriv_eq_sqrt (x : ℝ) :
    etaDeriv x = 2 * Real.pi * Real.sqrt (smoothP (Int.fract x) * (1 - smoothP (Int.fract x))) :=
  smoothPDeriv_eq_sqrt _

/-- `η` has derivative `etaDeriv x` at every point `x : ℝ` (including integers!). -/
theorem eta_hasDerivAt (x : ℝ) : HasDerivAt eta (etaDeriv x) x := by
  let k : ℤ := Int.floor x
  have hfract0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfract1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases h0 : Int.fract x = 0
  · -- x is an integer k; η is locally constant equal to k on (k - 1/4, k + 1/4)!
    have hx : x = (k : ℝ) := by
      have : Int.fract x = x - (k : ℝ) := rfl
      linarith
    rw [hx]
    have hd0 : etaDeriv (k : ℝ) = 0 := by
      simp [etaDeriv, smoothPDeriv_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [hd0]
    have hev : eta =ᶠ[nhds (k : ℝ)] fun _ => (k : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        ⟨(by linarith : (k : ℝ) - 1 / 4 < (k : ℝ)), (by linarith : (k : ℝ) < (k : ℝ) + 1 / 4)⟩]
        with y hy
      by_cases hyk : (k : ℝ) ≤ y
      · have hfl : Int.floor y = k :=
          Int.floor_eq_iff.mpr ⟨hyk, by linarith [hy.2]⟩
        have hfr : Int.fract y ≤ 1 / 4 := by
          change y - (Int.floor y : ℝ) ≤ 1 / 4
          rw [hfl]; linarith [hy.2]
        simp [eta, hfl, smoothP_eq_zero_of_le hfr]
      · push Not at hyk
        have hfl : Int.floor y = k - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩
        have hfr : 3 / 4 ≤ Int.fract y := by
          change 3 / 4 ≤ y - (Int.floor y : ℝ)
          rw [hfl]; push_cast; linarith [hy.1]
        simp [eta, hfl, smoothP_eq_one_of_ge hfr]
    exact (hasDerivAt_const (k : ℝ) (k : ℝ)).congr_of_eventuallyEq hev
  · -- x ∈ (k, k + 1); locally η(y) = k + smoothP(y - k).
    have hgt : (k : ℝ) < x := by
      have : 0 < Int.fract x := lt_of_le_of_ne hfract0 (Ne.symm h0)
      change 0 < x - (k : ℝ) at this
      linarith
    have hlt : x < (k : ℝ) + 1 := by
      change x - (k : ℝ) < 1 at hfract1
      linarith
    have hev : eta =ᶠ[nhds x] fun y => (k : ℝ) + smoothP (y - (k : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩] with y hy
      have hfl : Int.floor y = k := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
      simp [eta, hfl, Int.fract]
    have hder : HasDerivAt (fun y => (k : ℝ) + smoothP (y - (k : ℝ)))
        (smoothPDeriv (x - (k : ℝ))) x := by
      have h1 := ((smoothP_hasDerivAt (x - (k : ℝ))).comp x
        ((hasDerivAt_id x).sub_const (k : ℝ))).const_add (k : ℝ)
      simpa using h1
    exact (hder.congr_of_eventuallyEq hev)

lemma eta_continuous : Continuous eta :=
  continuous_iff_continuousAt.mpr fun x => (eta_hasDerivAt x).continuousAt

/-- `η` is `π`-Lipschitz on `ℝ`. -/
lemma eta_lipschitz (x y : ℝ) : |eta x - eta y| ≤ Real.pi * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := eta) (f' := etaDeriv) (s := Set.univ) (C := Real.pi)
    (fun z _ => (eta_hasDerivAt z).hasDerivWithinAt)
    (fun z _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (etaDeriv_nonneg z)]
      exact etaDeriv_le_pi z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- If a coordinate is active (`0 < p(fract x) < 1`), then it lies at distance `≥ 1/4` from `ℤ`. -/
lemma active_coord_dist_ge {x : ℝ}
    (h0 : 0 < smoothP (Int.fract x)) (h1 : smoothP (Int.fract x) < 1) (k : ℤ) :
    (1 / 4 : ℝ) ≤ |x - (k : ℝ)| := by
  have hfr0 : 1 / 4 < Int.fract x := by
    by_contra h
    push Not at h
    linarith [smoothP_eq_zero_of_le h]
  have hfr1 : Int.fract x < 3 / 4 := by
    by_contra h
    push Not at h
    linarith [smoothP_eq_one_of_ge h]
  have hx_eq : x = (Int.floor x : ℝ) + Int.fract x := by
    change x = (Int.floor x : ℝ) + (x - (Int.floor x : ℝ)); ring
  by_cases hle : k ≤ Int.floor x
  · have hcast : (k : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hge : Int.floor x + 1 ≤ k := by omega
    have hcast : (Int.floor x : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
    rw [abs_of_nonpos (by linarith)]
    linarith

lemma active_coord_sq_dist_ge {x : ℝ}
    (h0 : 0 < smoothP (Int.fract x)) (h1 : smoothP (Int.fract x) < 1) (k : ℤ) :
    (1 / 16 : ℝ) ≤ (x - (k : ℝ)) ^ 2 := by
  have h := active_coord_dist_ge h0 h1 k
  nlinarith [sq_abs (x - (k : ℝ))]

lemma smoothPDeriv_eq_zero_of_inactive {u : ℝ}
    (h : smoothP u = 0 ∨ smoothP u = 1) : smoothPDeriv u = 0 := by
  rw [smoothPDeriv_eq_sqrt]
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

end EuclideanLattice

end ModuleSmoothingFunc

/-! ============================================================================
    Module 4/18: EuclideanLattice/LocalEstimate.lean
    ============================================================================ -/
section ModuleLocalEstimate

open scoped BigOperators

namespace EuclideanLattice.LocalEstimate

/-- Product Bernoulli weight on `Fin n → Bool` with parameters `p : Fin n → ℝ`. -/
def bernWeight {n : ℕ} (p : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if b i then p i else 1 - p i

/-- Expectation under the product Bernoulli measure. -/
def bernExpect {n : ℕ} (p : Fin n → ℝ) (h : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, bernWeight p b * h b

/-- Variance under the product Bernoulli measure. -/
def bernVar {n : ℕ} (p : Fin n → ℝ) (h : (Fin n → Bool) → ℝ) : ℝ :=
  bernExpect p (fun b => (h b - bernExpect p h) ^ 2)

lemma bernWeight_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (b : Fin n → Bool) :
    0 ≤ bernWeight p b := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact hp0 i
  · linarith [hp1 i]

lemma bernExpect_const {n : ℕ} (p : Fin n → ℝ) (c : ℝ) :
    bernExpect p (fun _ => c) = c * ∑ b : Fin n → Bool, bernWeight p b := by
  unfold bernExpect
  rw [Finset.mul_sum]
  congr 1; ext b; ring

lemma bernWeight_sum_eq_one {n : ℕ} (p : Fin n → ℝ) :
    ∑ b : Fin n → Bool, bernWeight p b = 1 := by
  induction n with
  | zero =>
    simp [bernWeight]
  | succ n ih =>
    let p' : Fin n → ℝ := fun i => p i.succ
    have hsplit : ∑ b : Fin (n + 1) → Bool, bernWeight p b =
        ∑ b₀ : Bool, ∑ b' : Fin n → Bool, bernWeight p (Fin.cons b₀ b') := by
      let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun x => Fin.cons x.1 x.2
          invFun := fun b => (b 0, fun i => b i.succ)
          left_inv := fun ⟨b₀, b'⟩ => by simp
          right_inv := fun b => by
            ext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp [e]
    rw [hsplit]
    have hcons : ∀ (b₀ : Bool) (b' : Fin n → Bool),
        bernWeight p (Fin.cons b₀ b') =
          (if b₀ then p 0 else 1 - p 0) * bernWeight p' b' := by
      intro b₀ b'
      unfold bernWeight
      rw [Fin.prod_univ_succ]
      simp [p']
    simp_rw [hcons, ← Finset.mul_sum, ih p', mul_one, Fintype.sum_bool]
    simp

lemma bernExpect_const_eq {n : ℕ} (p : Fin n → ℝ) (c : ℝ) :
    bernExpect p (fun _ => c) = c := by
  rw [bernExpect_const, bernWeight_sum_eq_one, mul_one]

lemma bernExpect_add {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    bernExpect p (fun b => f b + g b) = bernExpect p f + bernExpect p g := by
  unfold bernExpect
  rw [← Finset.sum_add_distrib]
  congr 1; ext b; ring

lemma bernExpect_sub {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    bernExpect p (fun b => f b - g b) = bernExpect p f - bernExpect p g := by
  unfold bernExpect
  rw [← Finset.sum_sub_distrib]
  congr 1; ext b; ring

lemma bernExpect_smul {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    bernExpect p (fun b => c * f b) = c * bernExpect p f := by
  unfold bernExpect
  rw [Finset.mul_sum]
  congr 1; ext b; ring

lemma bernExpect_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ b, 0 ≤ f b) :
    0 ≤ bernExpect p f := by
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg (bernWeight_nonneg hp0 hp1 b) (hf b)

lemma bernExpect_mono {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {f g : (Fin n → Bool) → ℝ} (hfg : ∀ b, f b ≤ g b) :
    bernExpect p f ≤ bernExpect p g := by
  apply Finset.sum_le_sum
  intro b _
  exact mul_le_mul_of_nonneg_left (hfg b) (bernWeight_nonneg hp0 hp1 b)

lemma bernVar_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (h : (Fin n → Bool) → ℝ) :
    0 ≤ bernVar p h :=
  bernExpect_nonneg hp0 hp1 fun _ => sq_nonneg _

lemma bernVar_le_expect_sq_sub {n : ℕ} (p : Fin n → ℝ) (h : (Fin n → Bool) → ℝ) (c : ℝ) :
    bernVar p h ≤ bernExpect p (fun b => (h b - c) ^ 2) := by
  let μ := bernExpect p h
  have hexp : bernExpect p (fun b => (h b - c) ^ 2) =
      bernExpect p (fun b => (h b - μ) ^ 2) + (μ - c) ^ 2 := by
    calc bernExpect p (fun b => (h b - c) ^ 2)
        = bernExpect p (fun b => ((h b - μ) ^ 2 + 2 * (μ - c) * (h b - μ)) + (μ - c) ^ 2) := by
          congr 1; ext b; ring
      _ = bernExpect p (fun b => (h b - μ) ^ 2) +
            2 * (μ - c) * bernExpect p (fun b => h b - μ) + (μ - c) ^ 2 := by
          rw [bernExpect_add, bernExpect_add, bernExpect_smul, bernExpect_const_eq]
      _ = bernExpect p (fun b => (h b - μ) ^ 2) + (μ - c) ^ 2 := by
          rw [bernExpect_sub, bernExpect_const_eq]
          simp [μ]
  change bernExpect p (fun b => (h b - μ) ^ 2) ≤ _
  linarith [sq_nonneg (μ - c)]

/-- Splitting expectation along the first coordinate `0 : Fin (n + 1)`. -/
lemma bernExpect_succ {n : ℕ} (p : Fin (n + 1) → ℝ) (h : (Fin (n + 1) → Bool) → ℝ) :
    bernExpect p h =
      p 0 * bernExpect (fun i => p i.succ) (fun b' => h (Fin.cons true b')) +
      (1 - p 0) * bernExpect (fun i => p i.succ) (fun b' => h (Fin.cons false b')) := by
  unfold bernExpect
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun x => Fin.cons x.1 x.2
      invFun := fun b => (b 0, fun i => b i.succ)
      left_inv := fun ⟨b₀, b'⟩ => by simp
      right_inv := fun b => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcons : ∀ (b₀ : Bool) (b' : Fin n → Bool),
      bernWeight p (Fin.cons b₀ b') =
        (if b₀ then p 0 else 1 - p 0) * bernWeight (fun i => p i.succ) b' := by
    intro b₀ b'
    unfold bernWeight
    rw [Fin.prod_univ_succ]
    simp
  simp only [e, Equiv.coe_fn_mk, hcons, ↓reduceIte, Bool.false_eq_true,
    mul_assoc, ← Finset.mul_sum]

/-- Variance bound by induction (bounded-differences inequality on a Bernoulli cube):
if flipping any single bit changes `h` by at most `1`, then `Var(h) ≤ n / 4`. -/
theorem bernVar_le_div_four {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (h : (Fin n → Bool) → ℝ)
    (hlip : ∀ (b : Fin n → Bool) (i : Fin n),
      |h (Function.update b i true) - h (Function.update b i false)| ≤ 1) :
    bernVar p h ≤ (n : ℝ) / 4 := by
  induction n with
  | zero =>
    have hconst : ∀ b : Fin 0 → Bool, h b = h (fun i => Fin.elim0 i) := fun b => by
      congr 1; ext i; exact Fin.elim0 i
    have hμ : bernExpect p h = h (fun i => Fin.elim0 i) := by
      calc bernExpect p h = bernExpect p (fun _ => h (fun i => Fin.elim0 i)) := by
            congr 1; ext b; rw [hconst b]
        _ = h (fun i => Fin.elim0 i) := bernExpect_const_eq p _
    unfold bernVar
    simp only [hμ, hconst, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      bernExpect_const_eq, Nat.cast_zero, zero_div, le_refl]
  | succ n ih =>
    let p' : Fin n → ℝ := fun i => p i.succ
    let h₁ : (Fin n → Bool) → ℝ := fun b' => h (Fin.cons true b')
    let h₀ : (Fin n → Bool) → ℝ := fun b' => h (Fin.cons false b')
    have hp0' : ∀ i, 0 ≤ p' i := fun i => hp0 i.succ
    have hp1' : ∀ i, p' i ≤ 1 := fun i => hp1 i.succ
    have hlip1 : ∀ b' i, |h₁ (Function.update b' i true) - h₁ (Function.update b' i false)| ≤ 1 := by
      intro b' i
      have := hlip (Fin.cons true b') i.succ
      simpa only [h₁, Fin.cons_update] using this
    have hlip0 : ∀ b' i, |h₀ (Function.update b' i true) - h₀ (Function.update b' i false)| ≤ 1 := by
      intro b' i
      have := hlip (Fin.cons false b') i.succ
      simpa only [h₀, Fin.cons_update] using this
    have hv1 : bernVar p' h₁ ≤ (n : ℝ) / 4 := ih hp0' hp1' h₁ hlip1
    have hv0 : bernVar p' h₀ ≤ (n : ℝ) / 4 := ih hp0' hp1' h₀ hlip0
    let μ₁ := bernExpect p' h₁
    let μ₀ := bernExpect p' h₀
    have hμ : bernExpect p h = p 0 * μ₁ + (1 - p 0) * μ₀ := bernExpect_succ p h
    have hdiff_pt : ∀ b', |h₁ b' - h₀ b'| ≤ 1 := by
      intro b'
      have := hlip (Fin.cons true b') 0
      simpa only [h₁, h₀, Fin.update_cons_zero] using this
    have hdiff_μ : |μ₁ - μ₀| ≤ 1 := by
      have : μ₁ - μ₀ = bernExpect p' (fun b' => h₁ b' - h₀ b') := (bernExpect_sub p' h₁ h₀).symm
      rw [this, abs_le]
      constructor
      · calc (-1 : ℝ) = bernExpect p' (fun _ => -1) := (bernExpect_const_eq p' _).symm
          _ ≤ bernExpect p' (fun b' => h₁ b' - h₀ b') :=
              bernExpect_mono hp0' hp1' fun b' => (abs_le.mp (hdiff_pt b')).1
      · calc bernExpect p' (fun b' => h₁ b' - h₀ b')
            ≤ bernExpect p' (fun _ => 1) :=
              bernExpect_mono hp0' hp1' fun b' => (abs_le.mp (hdiff_pt b')).2
          _ = 1 := bernExpect_const_eq p' _
    have hvar_split : bernVar p h =
        p 0 * bernVar p' h₁ + (1 - p 0) * bernVar p' h₀ +
        p 0 * (1 - p 0) * (μ₁ - μ₀) ^ 2 := by
      unfold bernVar
      rw [bernExpect_succ p (fun b => (h b - bernExpect p h) ^ 2)]
      have h1_id : bernExpect p' (fun b' => (h₁ b' - (p 0 * μ₁ + (1 - p 0) * μ₀)) ^ 2) =
          bernExpect p' (fun b' => (h₁ b' - μ₁) ^ 2) + ((1 - p 0) * (μ₁ - μ₀)) ^ 2 := by
        calc bernExpect p' (fun b' => (h₁ b' - (p 0 * μ₁ + (1 - p 0) * μ₀)) ^ 2)
            = bernExpect p' (fun b' => ((h₁ b' - μ₁) ^ 2 +
                2 * ((1 - p 0) * (μ₁ - μ₀)) * (h₁ b' - μ₁)) +
                ((1 - p 0) * (μ₁ - μ₀)) ^ 2) := by
              congr 1; ext b'; ring
          _ = bernExpect p' (fun b' => (h₁ b' - μ₁) ^ 2) +
                2 * ((1 - p 0) * (μ₁ - μ₀)) * bernExpect p' (fun b' => h₁ b' - μ₁) +
                ((1 - p 0) * (μ₁ - μ₀)) ^ 2 := by
              rw [bernExpect_add, bernExpect_add, bernExpect_smul, bernExpect_const_eq]
          _ = bernExpect p' (fun b' => (h₁ b' - μ₁) ^ 2) + ((1 - p 0) * (μ₁ - μ₀)) ^ 2 := by
              rw [bernExpect_sub, bernExpect_const_eq]; simp [μ₁]
      have h0_id : bernExpect p' (fun b' => (h₀ b' - (p 0 * μ₁ + (1 - p 0) * μ₀)) ^ 2) =
          bernExpect p' (fun b' => (h₀ b' - μ₀) ^ 2) + (p 0 * (μ₁ - μ₀)) ^ 2 := by
        calc bernExpect p' (fun b' => (h₀ b' - (p 0 * μ₁ + (1 - p 0) * μ₀)) ^ 2)
            = bernExpect p' (fun b' => ((h₀ b' - μ₀) ^ 2 -
                2 * (p 0 * (μ₁ - μ₀)) * (h₀ b' - μ₀)) +
                (p 0 * (μ₁ - μ₀)) ^ 2) := by
              congr 1; ext b'; ring
          _ = bernExpect p' (fun b' => (h₀ b' - μ₀) ^ 2) -
                2 * (p 0 * (μ₁ - μ₀)) * bernExpect p' (fun b' => h₀ b' - μ₀) +
                (p 0 * (μ₁ - μ₀)) ^ 2 := by
              rw [bernExpect_add, bernExpect_sub, bernExpect_smul, bernExpect_const_eq]
          _ = bernExpect p' (fun b' => (h₀ b' - μ₀) ^ 2) + (p 0 * (μ₁ - μ₀)) ^ 2 := by
              rw [bernExpect_sub, bernExpect_const_eq]; simp [μ₀]
      rw [hμ]
      change p 0 * bernExpect p' (fun b' => (h₁ b' - (p 0 * μ₁ + (1 - p 0) * μ₀)) ^ 2) +
          (1 - p 0) * bernExpect p' (fun b' => (h₀ b' - (p 0 * μ₁ + (1 - p 0) * μ₀)) ^ 2) = _
      rw [h1_id, h0_id]
      ring
    rw [hvar_split]
    have hp00 := hp0 0
    have hp10 := hp1 0
    have hprod : p 0 * (1 - p 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (p 0 - 1 / 2)]
    have hsq : (μ₁ - μ₀) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hdiff_μ]
    have hterm : p 0 * (1 - p 0) * (μ₁ - μ₀) ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonneg hp00 (sub_nonneg.mpr hp10), sq_nonneg (μ₁ - μ₀)]
    push_cast
    nlinarith

/-- Hamming distance on `Fin n → Bool`. -/
def hammingDist {n : ℕ} (b c : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => b i ≠ c i).card

lemma hammingDist_update_le_one {n : ℕ} (b c : Fin n → Bool) (i : Fin n) :
    hammingDist (Function.update b i true) c ≤ hammingDist (Function.update b i false) c + 1 := by
  unfold hammingDist
  have hsub : (Finset.univ.filter fun j => Function.update b i true j ≠ c j) ⊆
      insert i (Finset.univ.filter fun j => Function.update b i false j ≠ c j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · exact Finset.mem_insert.mpr (Or.inl hji)
    · apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hji] using hj
  calc (Finset.univ.filter fun j => Function.update b i true j ≠ c j).card
      ≤ (insert i (Finset.univ.filter fun j => Function.update b i false j ≠ c j)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun j => Function.update b i false j ≠ c j).card + 1 :=
        Finset.card_insert_le _ _

/-- Hamming distance from `b` to a nonempty finite subset `S ⊆ {0, 1}^n`. -/
def distToSet {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (b : Fin n → Bool) : ℝ :=
  ((S.image (hammingDist b)).min' (hS.image _))

lemma distToSet_nonneg {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (b : Fin n → Bool) :
    0 ≤ distToSet S hS b := by
  unfold distToSet
  exact Nat.cast_nonneg _

lemma distToSet_eq_zero_of_mem {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty)
    {b : Fin n → Bool} (hb : b ∈ S) : distToSet S hS b = 0 := by
  unfold distToSet
  have h0 : 0 ∈ S.image (hammingDist b) := by
    refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
    simp [hammingDist]
  have hle : (S.image (hammingDist b)).min' (hS.image _) ≤ 0 := Finset.min'_le _ 0 h0
  exact_mod_cast Nat.le_zero.mp hle

lemma distToSet_exists_attainer {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (b : Fin n → Bool) : ∃ c ∈ S, (hammingDist b c : ℝ) = distToSet S hS b := by
  unfold distToSet
  have hm := Finset.min'_mem (S.image (hammingDist b)) (hS.image _)
  rcases Finset.mem_image.mp hm with ⟨c, hc, hdist⟩
  exact ⟨c, hc, by exact_mod_cast hdist⟩

lemma distToSet_diff_le_one {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (b : Fin n → Bool) (i : Fin n) :
    |distToSet S hS (Function.update b i true) -
     distToSet S hS (Function.update b i false)| ≤ 1 := by
  have h1 : distToSet S hS (Function.update b i true) ≤
      distToSet S hS (Function.update b i false) + 1 := by
    rcases distToSet_exists_attainer S hS (Function.update b i false) with ⟨c, hc, hdist⟩
    rw [← hdist]
    have hmem : hammingDist (Function.update b i true) c ∈
        S.image (hammingDist (Function.update b i true)) := Finset.mem_image.mpr ⟨c, hc, rfl⟩
    have hle : distToSet S hS (Function.update b i true) ≤
        (hammingDist (Function.update b i true) c : ℝ) := by
      unfold distToSet
      exact_mod_cast Finset.min'_le _ _ hmem
    have hhd : (hammingDist (Function.update b i true) c : ℝ) ≤
        (hammingDist (Function.update b i false) c : ℝ) + 1 := by
      exact_mod_cast hammingDist_update_le_one b c i
    linarith
  have h2 : distToSet S hS (Function.update b i false) ≤
      distToSet S hS (Function.update b i true) + 1 := by
    rcases distToSet_exists_attainer S hS (Function.update b i true) with ⟨c, hc, hdist⟩
    rw [← hdist]
    have hmem : hammingDist (Function.update b i false) c ∈
        S.image (hammingDist (Function.update b i false)) := Finset.mem_image.mpr ⟨c, hc, rfl⟩
    have hle : distToSet S hS (Function.update b i false) ≤
        (hammingDist (Function.update b i false) c : ℝ) := by
      unfold distToSet
      exact_mod_cast Finset.min'_le _ _ hmem
    have hhd : (hammingDist (Function.update b i false) c : ℝ) ≤
        (hammingDist (Function.update b i true) c : ℝ) + 1 := by
      unfold hammingDist
      have hsub : (Finset.univ.filter fun j => Function.update b i false j ≠ c j) ⊆
          insert i (Finset.univ.filter fun j => Function.update b i true j ≠ c j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases hji : j = i
        · exact Finset.mem_insert.mpr (Or.inl hji)
        · apply Finset.mem_insert_of_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [hji] using hj
      have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      exact_mod_cast hcard
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Existence of a median under a finite product Bernoulli measure. -/
lemma exists_median {n : ℕ} {p : Fin n → ℝ}
    (_hp0 : ∀ i, 0 ≤ p i) (_hp1 : ∀ i, p i ≤ 1)
    (g : (Fin n → Bool) → ℝ) :
    ∃ g₀ : ℝ,
      bernExpect p (fun b => if g₀ ≤ g b then 1 else 0) ≥ 1 / 2 ∧
      bernExpect p (fun b => if g b ≤ g₀ then 1 else 0) ≥ 1 / 2 := by
  let vals : Finset ℝ := Finset.univ.image g
  have hvals_ne : vals.Nonempty := (Finset.univ_nonempty : (Finset.univ : Finset (Fin n → Bool)).Nonempty).image g
  let good : Finset ℝ := vals.filter fun t => bernExpect p (fun b => if g b ≤ t then 1 else 0) ≥ 1 / 2
  have hgood_ne : good.Nonempty := by
    let M := vals.max' hvals_ne
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have h1 : (fun b => if g b ≤ M then (1 : ℝ) else 0) = fun _ => 1 := by
      ext b
      have : g b ≤ M := Finset.le_max' vals (g b) (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
      simp [this]
    rw [h1, bernExpect_const_eq]; norm_num
  let g₀ := good.min' hgood_ne
  have hg₀_good := Finset.min'_mem good hgood_ne
  have hg₀_le : bernExpect p (fun b => if g b ≤ g₀ then 1 else 0) ≥ 1 / 2 :=
    (Finset.mem_filter.mp hg₀_good).2
  have hg₀_ge : bernExpect p (fun b => if g₀ ≤ g b then 1 else 0) ≥ 1 / 2 := by
    by_cases hlt_exists : ∃ b, g b < g₀
    · let below := vals.filter (· < g₀)
      have hbelow_ne : below.Nonempty := by
        rcases hlt_exists with ⟨b, hb⟩
        exact ⟨g b, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, hb⟩⟩
      let m := below.max' hbelow_ne
      have hm_mem := Finset.max'_mem below hbelow_ne
      have hm_lt : m < g₀ := (Finset.mem_filter.mp hm_mem).2
      have hm_not_good : m ∉ good := by
        intro hmg
        exact not_lt.mpr (Finset.min'_le good m hmg) hm_lt
      have hm_prob_lt : bernExpect p (fun b => if g b ≤ m then 1 else 0) < 1 / 2 := by
        by_contra hge
        push Not at hge
        exact hm_not_good (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm_mem).1, hge⟩)
      have hcomp : ∀ b, (if g₀ ≤ g b then (1 : ℝ) else 0) = 1 - (if g b ≤ m then 1 else 0) := by
        intro b
        by_cases hgb : g b < g₀
        · have hbm : g b ≤ m := Finset.le_max' below (g b)
            (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, hgb⟩)
          simp [not_le.mpr hgb, hbm]
        · push Not at hgb
          have : ¬ (g b ≤ m) := not_le.mpr (lt_of_lt_of_le hm_lt hgb)
          simp [hgb, this]
      have heq : bernExpect p (fun b => if g₀ ≤ g b then 1 else 0) =
          1 - bernExpect p (fun b => if g b ≤ m then 1 else 0) := by
        simp_rw [hcomp]; rw [bernExpect_sub, bernExpect_const_eq]
      linarith
    · push Not at hlt_exists
      have h1 : (fun b => if g₀ ≤ g b then (1 : ℝ) else 0) = fun _ => 1 := by
        ext b; simp [hlt_exists b]
      rw [h1, bernExpect_const_eq]; norm_num
  exact ⟨g₀, hg₀_ge, hg₀_le⟩

/-- If `D ≥ 0` and `Pr(D > 0) ≤ 1/2`, then `(E D)^2 ≤ Var(D)`. -/
lemma sq_bernExpect_le_bernVar_of_prob_pos_le_half {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (D : (Fin n → Bool) → ℝ)
    (hD0 : ∀ b, 0 ≤ D b)
    (hprob : bernExpect p (fun b => if 0 < D b then 1 else 0) ≤ 1 / 2) :
    (bernExpect p D) ^ 2 ≤ bernVar p D := by
  let μ := bernExpect p D
  have hcs : μ ^ 2 ≤ bernExpect p (fun b => D b ^ 2) *
      bernExpect p (fun b => if 0 < D b then 1 else 0) := by
    have hsplit : μ = ∑ b : Fin n → Bool,
        (Real.sqrt (bernWeight p b) * D b) *
        (Real.sqrt (bernWeight p b) * (if 0 < D b then 1 else 0)) := by
      unfold μ bernExpect
      congr 1; ext b
      by_cases hpos : 0 < D b
      · simp only [hpos, ↓reduceIte, mul_one]
        have hw := bernWeight_nonneg hp0 hp1 b
        calc bernWeight p b * D b
            = Real.sqrt (bernWeight p b) ^ 2 * D b := by rw [Real.sq_sqrt hw]
          _ = Real.sqrt (bernWeight p b) * D b * Real.sqrt (bernWeight p b) := by ring
      · have h0 : D b = 0 := le_antisymm (not_lt.mp hpos) (hD0 b)
        simp [h0]
    rw [hsplit]
    calc (∑ b : Fin n → Bool, (Real.sqrt (bernWeight p b) * D b) *
            (Real.sqrt (bernWeight p b) * (if 0 < D b then 1 else 0))) ^ 2
        ≤ (∑ b : Fin n → Bool, (Real.sqrt (bernWeight p b) * D b) ^ 2) *
          (∑ b : Fin n → Bool, (Real.sqrt (bernWeight p b) * (if 0 < D b then 1 else 0)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = bernExpect p (fun b => D b ^ 2) *
          bernExpect p (fun b => if 0 < D b then 1 else 0) := by
          unfold bernExpect
          congr 1 <;> apply Finset.sum_congr rfl <;> intro b _
          · rw [mul_pow, Real.sq_sqrt (bernWeight_nonneg hp0 hp1 b)]
          · rw [mul_pow, Real.sq_sqrt (bernWeight_nonneg hp0 hp1 b)]
            by_cases hpos : 0 < D b <;> simp [hpos]
  have hsq_nonneg : 0 ≤ bernExpect p (fun b => D b ^ 2) :=
    bernExpect_nonneg hp0 hp1 fun b => sq_nonneg _
  have h2mu : 2 * μ ^ 2 ≤ bernExpect p (fun b => D b ^ 2) := by
    have := mul_le_mul_of_nonneg_left hprob hsq_nonneg
    linarith
  have hvar_eq : bernVar p D = bernExpect p (fun b => D b ^ 2) - μ ^ 2 := by
    unfold bernVar
    calc bernExpect p (fun b => (D b - μ) ^ 2)
        = bernExpect p (fun b => (D b ^ 2 - 2 * μ * D b) + μ ^ 2) := by
          congr 1; ext b; ring
      _ = bernExpect p (fun b => D b ^ 2) - 2 * μ * μ + μ ^ 2 := by
          rw [bernExpect_add, bernExpect_sub, bernExpect_smul, bernExpect_const_eq]
      _ = bernExpect p (fun b => D b ^ 2) - μ ^ 2 := by ring
  linarith

/-- Key variance bound from Section 1:
if `g : {0, 1}^n → ℝ` is `1`-Lipschitz w.r.t. Euclidean distance `√(Hamming distance)`,
then `Var(g) ≤ √n`. -/
theorem bernVar_le_sqrt_of_hamming_lip {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (g : (Fin n → Bool) → ℝ)
    (hg_lip : ∀ b c : Fin n → Bool, (g b - g c) ^ 2 ≤ (hammingDist b c : ℝ)) :
    bernVar p g ≤ Real.sqrt (n : ℝ) := by
  rcases exists_median hp0 hp1 g with ⟨g₀, hge, hle⟩
  let Splus : Finset (Fin n → Bool) := Finset.univ.filter fun b => g₀ ≤ g b
  let Sminus : Finset (Fin n → Bool) := Finset.univ.filter fun b => g b ≤ g₀
  have hSplus_ne : Splus.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : bernExpect p (fun b => if g₀ ≤ g b then 1 else 0) = 0 := by
      have hz : (fun b => if g₀ ≤ g b then (1 : ℝ) else 0) = fun _ => 0 := by
        ext b
        have hb : b ∉ Splus := by simp [hemp]
        have hnot : ¬ (g₀ ≤ g b) := by simpa [Splus] using hb
        simp [hnot]
      rw [hz, bernExpect_const_eq]
    linarith
  have hSminus_ne : Sminus.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : bernExpect p (fun b => if g b ≤ g₀ then 1 else 0) = 0 := by
      have hz : (fun b => if g b ≤ g₀ then (1 : ℝ) else 0) = fun _ => 0 := by
        ext b
        have hb : b ∉ Sminus := by simp [hemp]
        have hnot : ¬ (g b ≤ g₀) := by simpa [Sminus] using hb
        simp [hnot]
      rw [hz, bernExpect_const_eq]
    linarith
  let Dp := distToSet Splus hSplus_ne
  let Dm := distToSet Sminus hSminus_ne
  have hVp : bernVar p Dp ≤ (n : ℝ) / 4 :=
    bernVar_le_div_four hp0 hp1 Dp (distToSet_diff_le_one Splus hSplus_ne)
  have hVm : bernVar p Dm ≤ (n : ℝ) / 4 :=
    bernVar_le_div_four hp0 hp1 Dm (distToSet_diff_le_one Sminus hSminus_ne)
  have hprob_p : bernExpect p (fun b => if 0 < Dp b then 1 else 0) ≤ 1 / 2 := by
    have hpt : ∀ b, (if 0 < Dp b then (1 : ℝ) else 0) ≤ 1 - (if g₀ ≤ g b then 1 else 0) := by
      intro b
      by_cases hgb : g₀ ≤ g b
      · have h0 : Dp b = 0 := distToSet_eq_zero_of_mem hSplus_ne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩)
        simp [h0, hgb]
      · simp only [hgb, ↓reduceIte, sub_zero]
        split_ifs <;> norm_num
    have := bernExpect_mono hp0 hp1 hpt
    rw [bernExpect_sub, bernExpect_const_eq] at this
    linarith
  have hprob_m : bernExpect p (fun b => if 0 < Dm b then 1 else 0) ≤ 1 / 2 := by
    have hpt : ∀ b, (if 0 < Dm b then (1 : ℝ) else 0) ≤ 1 - (if g b ≤ g₀ then 1 else 0) := by
      intro b
      by_cases hgb : g b ≤ g₀
      · have h0 : Dm b = 0 := distToSet_eq_zero_of_mem hSminus_ne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩)
        simp [h0, hgb]
      · simp only [hgb, ↓reduceIte, sub_zero]
        split_ifs <;> norm_num
    have := bernExpect_mono hp0 hp1 hpt
    rw [bernExpect_sub, bernExpect_const_eq] at this
    linarith
  have hEp_sq : (bernExpect p Dp) ^ 2 ≤ (n : ℝ) / 4 :=
    le_trans (sq_bernExpect_le_bernVar_of_prob_pos_le_half hp0 hp1 Dp
      (distToSet_nonneg Splus hSplus_ne) hprob_p) hVp
  have hEm_sq : (bernExpect p Dm) ^ 2 ≤ (n : ℝ) / 4 :=
    le_trans (sq_bernExpect_le_bernVar_of_prob_pos_le_half hp0 hp1 Dm
      (distToSet_nonneg Sminus hSminus_ne) hprob_m) hVm
  have hEp : bernExpect p Dp ≤ Real.sqrt (n : ℝ) / 2 := by
    have : Real.sqrt ((n : ℝ) / 4) = Real.sqrt (n : ℝ) / 2 := by
      rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.le_sqrt_of_sq_le hEp_sq
  have hEm : bernExpect p Dm ≤ Real.sqrt (n : ℝ) / 2 := by
    have : Real.sqrt ((n : ℝ) / 4) = Real.sqrt (n : ℝ) / 2 := by
      rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.le_sqrt_of_sq_le hEm_sq
  have hpw : ∀ b, (g b - g₀) ^ 2 ≤ Dp b + Dm b := by
    intro b
    by_cases hgb : g₀ ≤ g b
    · rcases distToSet_exists_attainer Sminus hSminus_ne b with ⟨c, hc, hdist⟩
      have hgc : g c ≤ g₀ := (Finset.mem_filter.mp hc).2
      have h1 : (g b - g₀) ^ 2 ≤ (g b - g c) ^ 2 := by nlinarith
      have h2 : (g b - g c) ^ 2 ≤ Dm b := by dsimp only [Dm]; rw [← hdist]; exact hg_lip b c
      linarith [distToSet_nonneg Splus hSplus_ne b]
    · push Not at hgb
      rcases distToSet_exists_attainer Splus hSplus_ne b with ⟨c, hc, hdist⟩
      have hgc : g₀ ≤ g c := (Finset.mem_filter.mp hc).2
      have h1 : (g b - g₀) ^ 2 ≤ (g b - g c) ^ 2 := by nlinarith
      have h2 : (g b - g c) ^ 2 ≤ Dp b := by dsimp only [Dp]; rw [← hdist]; exact hg_lip b c
      linarith [distToSet_nonneg Sminus hSminus_ne b]
  calc bernVar p g
      ≤ bernExpect p (fun b => (g b - g₀) ^ 2) := bernVar_le_expect_sq_sub p g g₀
    _ ≤ bernExpect p (fun b => Dp b + Dm b) := bernExpect_mono hp0 hp1 hpw
    _ = bernExpect p Dp + bernExpect p Dm := bernExpect_add p Dp Dm
    _ ≤ Real.sqrt (n : ℝ) := by linarith

/-- Normalized coordinate indicator `ζ_i(b) = (1_{b_i=true} - p_i) / √(p_i(1-p_i))`. -/
def zeta {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (b : Fin n → Bool) : ℝ :=
  ((if b i then (1 : ℝ) else 0) - p i) / Real.sqrt (p i * (1 - p i))

/-- Marginal expectation of `1_{b_i = true}` is `p_i`. -/
lemma bernExpect_coord_ind {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    bernExpect p (fun b => if b i then (1 : ℝ) else 0) = p i := by
  unfold bernExpect
  have hswap : ∀ b : Fin n → Bool,
      bernWeight p b = (if b i then p i else 1 - p i) *
        ∏ j ∈ Finset.univ.erase i, (if b j then p j else 1 - p j) := by
    intro b
    unfold bernWeight
    exact (Finset.mul_prod_erase Finset.univ (fun j => if b j then p j else 1 - p j) (Finset.mem_univ i)).symm
  -- Split sum by b i = true vs false
  let e : (Bool × ({j : Fin n // j ≠ i} → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun ⟨b₀, f⟩ j => if h : j = i then b₀ else f ⟨j, h⟩
      invFun := fun b => (b i, fun ⟨j, _⟩ => b j)
      left_inv := fun ⟨b₀, f⟩ => by
        ext
        · simp
        · rename_i j; simp [j.2]
      right_inv := fun b => by
        ext j; by_cases h : j = i <;> simp [h] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  have hfalse : ∑ f : {j : Fin n // j ≠ i} → Bool,
      bernWeight p (e (false, f)) * (if e (false, f) i then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro f _; simp [e]
  have htrue : ∀ f : {j : Fin n // j ≠ i} → Bool,
      bernWeight p (e (true, f)) * (if e (true, f) i then (1 : ℝ) else 0) =
      p i * ∏ j ∈ Finset.univ.erase i, (if e (true, f) j then p j else 1 - p j) := by
    intro f
    rw [hswap]
    simp [e]
  simp only at hfalse htrue ⊢
  rw [hfalse, add_zero]
  simp_rw [htrue, ← Finset.mul_sum]
  -- The remaining product sum equals 1 by matching with bernWeight_sum_eq_one on Fin n
  have hrest : ∑ f : {j : Fin n // j ≠ i} → Bool,
      ∏ j ∈ Finset.univ.erase i, (if e (true, f) j then p j else 1 - p j) = 1 := by
    have hsum1 := bernWeight_sum_eq_one (Function.update p i 1)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool] at hsum1
    have hf0 : ∑ f : {j : Fin n // j ≠ i} → Bool, bernWeight (Function.update p i 1) (e (false, f)) = 0 := by
      apply Finset.sum_eq_zero; intro f _
      unfold bernWeight
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [e]
    rw [hf0, add_zero] at hsum1
    convert hsum1 using 1
    apply Finset.sum_congr rfl; intro f _
    unfold bernWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [e, Equiv.coe_fn_mk, ↓reduceDIte, ↓reduceIte, Function.update_self, one_mul]
    apply Finset.prod_congr rfl; intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji]
  rw [hrest, mul_one]

/-- Expectation of `ζ_i` is `0`. -/
lemma bernExpect_zeta {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    bernExpect p (zeta p i) = 0 := by
  unfold zeta
  simp_rw [div_eq_mul_inv, mul_comm _ ((Real.sqrt _)⁻¹)]
  rw [bernExpect_smul, bernExpect_sub, bernExpect_coord_ind, bernExpect_const_eq, sub_self, mul_zero]

/-- Expectation of `ζ_i * ζ_j` is `δ_{ij}` for active coordinates `0 < p i < 1`. -/
lemma bernExpect_zeta_mul {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (i j : Fin n) :
    bernExpect p (fun b => zeta p i b * zeta p j b) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hpos : 0 < p i * (1 - p i) := mul_pos (hp0 i) (sub_pos.mpr (hp1 i))
    have hpt : ∀ b, zeta p i b * zeta p i b =
        ((1 - 2 * p i) * (if b i then (1 : ℝ) else 0) + p i ^ 2) / (p i * (1 - p i)) := by
      intro b
      unfold zeta
      rw [← mul_div_mul_comm, Real.mul_self_sqrt hpos.le]
      by_cases hb : b i <;> simp [hb] <;> ring
    simp_rw [hpt, div_eq_mul_inv, mul_comm _ ((p i * (1 - p i))⁻¹)]
    rw [bernExpect_smul, bernExpect_add, bernExpect_smul, bernExpect_coord_ind, bernExpect_const_eq]
    have hne : p i * (1 - p i) ≠ 0 := hpos.ne'
    rw [show (p i * (1 - p i))⁻¹ * ((1 - 2 * p i) * p i + p i ^ 2) = (p i * (1 - p i))⁻¹ * (p i * (1 - p i)) by ring, inv_mul_cancel₀ hne]
  · simp only [hij, ↓reduceIte]
    -- Factor out coordinate i and j using independence
    let e : (Bool × ({k : Fin n // k ≠ i} → Bool)) ≃ (Fin n → Bool) :=
      { toFun := fun ⟨b₀, f⟩ k => if h : k = i then b₀ else f ⟨k, h⟩
        invFun := fun b => (b i, fun ⟨k, _⟩ => b k)
        left_inv := fun ⟨b₀, f⟩ => by
          ext
          · simp
          · rename_i k; simp [k.2]
        right_inv := fun b => by
          ext k; by_cases h : k = i <;> simp [h] }
    unfold bernExpect
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfac : ∀ (b₀ : Bool) (f : {k : Fin n // k ≠ i} → Bool),
        bernWeight p (e (b₀, f)) * (zeta p i (e (b₀, f)) * zeta p j (e (b₀, f))) =
        ((if b₀ then p i else 1 - p i) * (((if b₀ then (1 : ℝ) else 0) - p i) / Real.sqrt (p i * (1 - p i)))) *
        ((∏ k ∈ Finset.univ.erase i, if e (b₀, f) k then p k else 1 - p k) * zeta p j (e (b₀, f))) := by
      intro b₀ f
      unfold bernWeight zeta
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
      ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hsame : ∀ f : {k : Fin n // k ≠ i} → Bool,
        (∏ k ∈ Finset.univ.erase i, if e (true, f) k then p k else 1 - p k) * zeta p j (e (true, f)) =
        (∏ k ∈ Finset.univ.erase i, if e (false, f) k then p k else 1 - p k) * zeta p j (e (false, f)) := by
      intro f
      congr 1
      · apply Finset.prod_congr rfl; intro k hk
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        simp [e, hki]
      · unfold zeta; simp [e, Ne.symm hij]
    simp_rw [hsame, ← add_mul]
    have hcoeff : p i * ((1 - p i) / Real.sqrt (p i * (1 - p i))) +
        (1 - p i) * ((0 - p i) / Real.sqrt (p i * (1 - p i))) = 0 := by ring
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hcoeff, zero_mul]

/-- Bessel's inequality for the orthonormal system `ζ_i`:
`∑_i (E[(g - E g) ζ_i])^2 ≤ Var(g)`. -/
theorem bessel_bernoulli_cube {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (g : (Fin n → Bool) → ℝ) :
    ∑ i : Fin n, (bernExpect p (fun b => g b * zeta p i b)) ^ 2 ≤ bernVar p g := by
  let c : Fin n → ℝ := fun i => bernExpect p (fun b => g b * zeta p i b)
  let μ := bernExpect p g
  have hnonneg : 0 ≤ bernExpect p (fun b => ((g b - μ) - ∑ i : Fin n, c i * zeta p i b) ^ 2) :=
    bernExpect_nonneg (fun i => (hp0 i).le) (fun i => (hp1 i).le) fun _ => sq_nonneg _
  have hcov : ∀ i, bernExpect p (fun b => (g b - μ) * zeta p i b) = c i := by
    intro i
    have : (fun b => (g b - μ) * zeta p i b) = fun b => g b * zeta p i b - μ * zeta p i b := by
      ext b; ring
    rw [this, bernExpect_sub, bernExpect_smul, bernExpect_zeta, mul_zero, sub_zero]
  have hsum_sq : bernExpect p (fun b => (∑ i : Fin n, c i * zeta p i b) ^ 2) = ∑ i : Fin n, c i ^ 2 := by
    have hexp : ∀ b, (∑ i : Fin n, c i * zeta p i b) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * (zeta p i b * zeta p j b) := by
      intro b; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hexp]
    have hswap : ∀ (α : Fin n → (Fin n → Bool) → ℝ),
        bernExpect p (fun b => ∑ i : Fin n, α i b) = ∑ i : Fin n, bernExpect p (α i) := by
      intro α; unfold bernExpect
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl; intro i _
    rw [hswap]
    simp_rw [bernExpect_smul, bernExpect_zeta_mul hp0 hp1 i, mul_ite, mul_one, mul_zero]
    simp [sq]
  have hcross : bernExpect p (fun b => (g b - μ) * ∑ i : Fin n, c i * zeta p i b) =
      ∑ i : Fin n, c i ^ 2 := by
    have hexp : ∀ b, (g b - μ) * ∑ i : Fin n, c i * zeta p i b =
        ∑ i : Fin n, c i * ((g b - μ) * zeta p i b) := by
      intro b; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    simp_rw [hexp]
    have hswap : ∀ (α : Fin n → (Fin n → Bool) → ℝ),
        bernExpect p (fun b => ∑ i : Fin n, α i b) = ∑ i : Fin n, bernExpect p (α i) := by
      intro α; unfold bernExpect
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl; intro i _
    rw [bernExpect_smul, hcov i, sq]
  have hexpand : bernExpect p (fun b => ((g b - μ) - ∑ i : Fin n, c i * zeta p i b) ^ 2) =
      bernVar p g - ∑ i : Fin n, c i ^ 2 := by
    calc bernExpect p (fun b => ((g b - μ) - ∑ i : Fin n, c i * zeta p i b) ^ 2)
        = bernExpect p (fun b => ((g b - μ) ^ 2 -
            2 * ((g b - μ) * ∑ i : Fin n, c i * zeta p i b)) +
            (∑ i : Fin n, c i * zeta p i b) ^ 2) := by
          congr 1; ext b; ring
      _ = bernVar p g - 2 * bernExpect p (fun b => (g b - μ) * ∑ i : Fin n, c i * zeta p i b) +
            bernExpect p (fun b => (∑ i : Fin n, c i * zeta p i b) ^ 2) := by
          rw [bernExpect_add, bernExpect_sub, bernExpect_smul]; rfl
      _ = bernVar p g - ∑ i : Fin n, c i ^ 2 := by
          rw [hcross, hsum_sq]; ring
  linarith

/-- Exact identity relating `E[g ζ_i]` to the finite-difference derivative of `E[g]`:
`√(p_i(1-p_i)) * (E[g | b_i = true] - E[g | b_i = false]) = E[g ζ_i]`. -/
lemma bernExpect_mul_zeta_eq_diff {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (g : (Fin n → Bool) → ℝ) (i : Fin n) :
    Real.sqrt (p i * (1 - p i)) *
      (bernExpect p (fun b => g (Function.update b i true)) -
       bernExpect p (fun b => g (Function.update b i false))) =
    bernExpect p (fun b => g b * zeta p i b) := by
  have hpos : 0 < p i * (1 - p i) := mul_pos (hp0 i) (sub_pos.mpr (hp1 i))
  let e : (Bool × ({k : Fin n // k ≠ i} → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun ⟨b₀, f⟩ k => if h : k = i then b₀ else f ⟨k, h⟩
      invFun := fun b => (b i, fun ⟨k, _⟩ => b k)
      left_inv := fun ⟨b₀, f⟩ => by
        ext
        · simp
        · rename_i k; simp [k.2]
      right_inv := fun b => by
        ext k; by_cases h : k = i <;> simp [h] }
  have hsplit : ∀ (h : (Fin n → Bool) → ℝ),
      bernExpect p h =
      p i * (∑ f : {k : Fin n // k ≠ i} → Bool,
        (∏ k ∈ Finset.univ.erase i, if e (true, f) k then p k else 1 - p k) * h (e (true, f))) +
      (1 - p i) * (∑ f : {k : Fin n // k ≠ i} → Bool,
        (∏ k ∈ Finset.univ.erase i, if e (false, f) k then p k else 1 - p k) * h (e (false, f))) := by
    intro h
    unfold bernExpect
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfac : ∀ (b₀ : Bool) (f : {k : Fin n // k ≠ i} → Bool),
        bernWeight p (e (b₀, f)) * h (e (b₀, f)) =
        (if b₀ then p i else 1 - p i) *
        ((∏ k ∈ Finset.univ.erase i, if e (b₀, f) k then p k else 1 - p k) * h (e (b₀, f))) := by
      intro b₀ f
      unfold bernWeight
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
      ring
    simp_rw [hfac, ← Finset.mul_sum]
    simp
  have htrue_indep : ∀ (b₀ : Bool) (f : {k : Fin n // k ≠ i} → Bool),
      Function.update (e (b₀, f)) i true = e (true, f) := by
    intro b₀ f; ext k; by_cases h : k = i <;> simp [e, h]
  have hfalse_indep : ∀ (b₀ : Bool) (f : {k : Fin n // k ≠ i} → Bool),
      Function.update (e (b₀, f)) i false = e (false, f) := by
    intro b₀ f; ext k; by_cases h : k = i <;> simp [e, h]
  have hprod_eq : ∀ f : {k : Fin n // k ≠ i} → Bool,
      (∏ k ∈ Finset.univ.erase i, if e (false, f) k then p k else 1 - p k) =
      (∏ k ∈ Finset.univ.erase i, if e (true, f) k then p k else 1 - p k) := by
    intro f; apply Finset.prod_congr rfl; intro k hk
    simp [e, Finset.ne_of_mem_erase hk]
  set S₁ := ∑ f : {k : Fin n // k ≠ i} → Bool,
    (∏ k ∈ Finset.univ.erase i, if e (true, f) k then p k else 1 - p k) * g (e (true, f))
  set S₀ := ∑ f : {k : Fin n // k ≠ i} → Bool,
    (∏ k ∈ Finset.univ.erase i, if e (true, f) k then p k else 1 - p k) * g (e (false, f))
  have hE1 : bernExpect p (fun b => g (Function.update b i true)) = S₁ := by
    rw [hsplit]
    simp_rw [htrue_indep, hprod_eq]
    ring
  have hE0 : bernExpect p (fun b => g (Function.update b i false)) = S₀ := by
    rw [hsplit]
    simp_rw [hfalse_indep, hprod_eq]
    ring
  have hEz : bernExpect p (fun b => g b * zeta p i b) =
      p i * ((1 - p i) / Real.sqrt (p i * (1 - p i))) * S₁ +
      (1 - p i) * ((0 - p i) / Real.sqrt (p i * (1 - p i))) * S₀ := by
    rw [hsplit]
    have h1 : ∀ f : {k : Fin n // k ≠ i} → Bool,
        g (e (true, f)) * zeta p i (e (true, f)) =
        ((1 - p i) / Real.sqrt (p i * (1 - p i))) * g (e (true, f)) := by
      intro f; unfold zeta; simp [e]; ring
    have h0 : ∀ f : {k : Fin n // k ≠ i} → Bool,
        g (e (false, f)) * zeta p i (e (false, f)) =
        ((0 - p i) / Real.sqrt (p i * (1 - p i))) * g (e (false, f)) := by
      intro f; unfold zeta; simp [e]; ring
    simp_rw [h1, h0, hprod_eq, mul_left_comm _ ((1 - p i) / _), mul_left_comm _ ((0 - p i) / _),
      ← Finset.mul_sum]
    ring
  rw [hE1, hE0, hEz]
  have hsne : Real.sqrt (p i * (1 - p i)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsne]
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Combined local derivative norm bound on a Bernoulli cube:
if `g : {0, 1}^a → ℝ` is `1`-Lipschitz w.r.t. `√(Hamming distance)` and `0 < p_i < 1`, then
`∑_i (2π √(p_i(1-p_i)) (μ₁(i) - μ₀(i)))^2 ≤ 4π^2 √a`. -/
theorem bernoulli_cube_grad_sq_le {a : ℕ} {p : Fin a → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (g : (Fin a → Bool) → ℝ)
    (hg_lip : ∀ b c : Fin a → Bool, (g b - g c) ^ 2 ≤ (hammingDist b c : ℝ)) :
    ∑ i : Fin a, (2 * Real.pi * Real.sqrt (p i * (1 - p i)) *
      (bernExpect p (fun b => g (Function.update b i true)) -
       bernExpect p (fun b => g (Function.update b i false)))) ^ 2 ≤
      4 * Real.pi ^ 2 * Real.sqrt (a : ℝ) := by
  have hrew : ∀ i : Fin a,
      (2 * Real.pi * Real.sqrt (p i * (1 - p i)) *
        (bernExpect p (fun b => g (Function.update b i true)) -
         bernExpect p (fun b => g (Function.update b i false)))) ^ 2 =
      4 * Real.pi ^ 2 * (bernExpect p (fun b => g b * zeta p i b)) ^ 2 := by
    intro i
    rw [mul_assoc (2 * Real.pi), bernExpect_mul_zeta_eq_diff hp0 hp1 g i]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  have hb := bessel_bernoulli_cube hp0 hp1 g
  have hv := bernVar_le_sqrt_of_hamming_lip (fun i => (hp0 i).le) (fun i => (hp1 i).le) g hg_lip
  nlinarith [sq_nonneg Real.pi]

end EuclideanLattice.LocalEstimate

end ModuleLocalEstimate

/-! ============================================================================
    Module 5/18: EuclideanLattice/GaussianSmooth.lean
    ============================================================================ -/
section ModuleGaussianSmooth

namespace EuclideanLattice

open MeasureTheory Real

/-- Standard 1D Gaussian probability density function. -/
def gaussPDF1 (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)

lemma gaussPDF1_pos (t : ℝ) : 0 < gaussPDF1 t := by
  unfold gaussPDF1
  positivity

lemma gaussPDF1_nonneg (t : ℝ) : 0 ≤ gaussPDF1 t :=
  (gaussPDF1_pos t).le

lemma gaussPDF1_continuous : Continuous gaussPDF1 := by
  unfold gaussPDF1
  fun_prop

lemma gaussPDF1_even (t : ℝ) : gaussPDF1 (-t) = gaussPDF1 t := by
  simp [gaussPDF1]

lemma gaussPDF1_hasDerivAt (t : ℝ) : HasDerivAt gaussPDF1 (-t * gaussPDF1 t) t := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t :=
    (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by norm_num; ring)
  exact (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by unfold gaussPDF1; ring)

lemma integrable_gaussPDF1 : Integrable gaussPDF1 := by
  have h : gaussPDF1 = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; unfold gaussPDF1; congr 2; ring
  rw [h]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

lemma integral_gaussPDF1 : ∫ t : ℝ, gaussPDF1 t = 1 := by
  have h : gaussPDF1 = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; unfold gaussPDF1; congr 2; ring
  rw [h, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

lemma integrable_abs_mul_gaussPDF1 : Integrable (fun t : ℝ => |t| * gaussPDF1 t) := by
  have hcont : Continuous (fun t : ℝ => |t| * gaussPDF1 t) :=
    continuous_abs.mul gaussPDF1_continuous
  have hdom : Integrable (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|t| * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) := by
    have h1 : Integrable (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    exact (h1.abs.congr (Filter.Eventually.of_forall fun t => by
      simp [abs_mul, abs_of_pos (Real.exp_pos _)])).const_mul _
  refine hdom.congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [gaussPDF1]
  have : -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 := by ring
  rw [this]; ring

lemma integral_mul_gaussPDF1 : ∫ t : ℝ, t * gaussPDF1 t = 0 := by
  have hodd : ∀ t : ℝ, (-t) * gaussPDF1 (-t) = -(t * gaussPDF1 t) := by
    intro t; rw [gaussPDF1_even]; ring
  have h1 : ∫ t : ℝ, (-t) * gaussPDF1 (-t) = ∫ t : ℝ, t * gaussPDF1 t :=
    integral_neg_eq_self (fun t => t * gaussPDF1 t) volume
  simp_rw [hodd] at h1
  rw [integral_neg] at h1
  linarith

lemma integrable_mul_gaussPDF1 : Integrable (fun t : ℝ => t * gaussPDF1 t) := by
  refine integrable_abs_mul_gaussPDF1.mono (continuous_id.mul gaussPDF1_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, abs_of_pos (gaussPDF1_pos t)]

lemma integrable_sq_mul_gaussPDF1 : Integrable (fun t : ℝ => t ^ 2 * gaussPDF1 t) := by
  have h : (fun t : ℝ => t ^ 2 * gaussPDF1 t) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    ext t; unfold gaussPDF1; rw [show -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]; ring
  rw [h]
  exact ((integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)).congr (Filter.Eventually.of_forall fun t => by
      simp)).const_mul _

lemma tendsto_mul_gaussPDF1_atTop :
    Filter.Tendsto (fun x : ℝ => x * gaussPDF1 x) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (2 / x))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop Filter.tendsto_id).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx (gaussPDF1_nonneg x)
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    unfold gaussPDF1
    have hexp : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
    have hinv : Real.exp (-x ^ 2 / 2) ≤ 2 / x ^ 2 := by
      have hneg : -x ^ 2 / 2 = -(x ^ 2 / 2) := by ring
      rw [hneg, Real.exp_neg]
      have hpos : 0 < x ^ 2 / 2 := by positivity
      calc (Real.exp (x ^ 2 / 2))⁻¹ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ hpos hexp
        _ = 2 / x ^ 2 := by ring
    have hmul : x * Real.exp (-x ^ 2 / 2) ≤ 2 / x := by
      have := mul_le_mul_of_nonneg_left hinv hx.le
      calc x * Real.exp (-x ^ 2 / 2) ≤ x * (2 / x ^ 2) := this
        _ = 2 / x := by field_simp [hx.ne']
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
    linarith

lemma integral_sq_mul_gaussPDF1 : ∫ t : ℝ, t ^ 2 * gaussPDF1 t = 1 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -x * gaussPDF1 x)
      (t ^ 2 * gaussPDF1 t - gaussPDF1 t) t := fun t =>
    ((hasDerivAt_id t).neg.mul (gaussPDF1_hasDerivAt t)).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have hint : Integrable (fun t : ℝ => t ^ 2 * gaussPDF1 t - gaussPDF1 t) :=
    integrable_sq_mul_gaussPDF1.sub integrable_gaussPDF1
  have htop : Filter.Tendsto (fun x : ℝ => -x * gaussPDF1 x) Filter.atTop (nhds 0) := by
    simpa [neg_mul] using tendsto_mul_gaussPDF1_atTop.neg
  have hbot : Filter.Tendsto (fun x : ℝ => -x * gaussPDF1 x) Filter.atBot (nhds 0) := by
    have hcomp := tendsto_mul_gaussPDF1_atTop.comp Filter.tendsto_neg_atBot_atTop
    exact hcomp.congr fun x => by simp [Function.comp, gaussPDF1_even]
  have h0 : ∫ t : ℝ, (t ^ 2 * gaussPDF1 t - gaussPDF1 t) = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hd hint hbot htop, sub_self]
  rw [integral_sub integrable_sq_mul_gaussPDF1 integrable_gaussPDF1, integral_gaussPDF1] at h0
  linarith

lemma integral_abs_mul_gaussPDF1 : ∫ t : ℝ, |t| * gaussPDF1 t = Real.sqrt (2 / Real.pi) := by
  have heven : ∀ t : ℝ, |(-t)| * gaussPDF1 (-t) = |t| * gaussPDF1 t := by
    intro t; simp [gaussPDF1_even]
  have hpos : ∫ t in Set.Ioi (0 : ℝ), t * gaussPDF1 t = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -gaussPDF1 x) (t * gaussPDF1 t) t := by
      intro t _
      exact (gaussPDF1_hasDerivAt t).neg.congr_deriv (by ring)
    have hint : IntegrableOn (fun t : ℝ => t * gaussPDF1 t) (Set.Ioi 0) :=
      integrable_mul_gaussPDF1.integrableOn
    have hlim : Filter.Tendsto (fun x : ℝ => -gaussPDF1 x) Filter.atTop (nhds 0) := by
      unfold gaussPDF1
      have h0 : Filter.Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun x : ℝ => -x ^ 2 / 2) Filter.atTop Filter.atBot := by
          have : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
            Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          exact (Filter.tendsto_neg_atTop_atBot.comp this).atBot_div_const (by norm_num : (0 : ℝ) < 2)
        exact Real.tendsto_exp_atBot.comp hsq
      simpa using (h0.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
    rw [hres, zero_sub, neg_neg]
    simp [gaussPDF1]
  have hneg : ∫ t in Set.Iic (0 : ℝ), (-t) * gaussPDF1 t = (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => t * gaussPDF1 t)
    simp only [neg_zero] at h1
    rw [show ∫ x in Set.Ioi (0 : ℝ), (-x) * gaussPDF1 (-x) = -(∫ x in Set.Ioi (0 : ℝ), x * gaussPDF1 x) by
      simp_rw [gaussPDF1_even, neg_mul]; exact integral_neg _] at h1
    rw [show ∫ t in Set.Iic (0 : ℝ), (-t) * gaussPDF1 t = -(∫ t in Set.Iic (0 : ℝ), t * gaussPDF1 t) by
      simp_rw [neg_mul]; exact integral_neg _]
    linarith [h1, hpos]
  have hsplit : ∫ t : ℝ, |t| * gaussPDF1 t =
      (∫ t in Set.Iic (0 : ℝ), |t| * gaussPDF1 t) +
      (∫ t in Set.Ioi (0 : ℝ), |t| * gaussPDF1 t) := by
    have h := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) integrable_abs_mul_gaussPDF1
    simpa [Set.compl_Iic] using h.symm
  rw [hsplit]
  have hiic : ∫ t in Set.Iic (0 : ℝ), |t| * gaussPDF1 t =
      ∫ t in Set.Iic (0 : ℝ), (-t) * gaussPDF1 t := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
  have hioi : ∫ t in Set.Ioi (0 : ℝ), |t| * gaussPDF1 t =
      ∫ t in Set.Ioi (0 : ℝ), t * gaussPDF1 t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  rw [hiic, hioi, hneg, hpos]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h1 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 / Real.pi) = 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 2 * Real.pi * (2 / Real.pi) = 2 ^ 2 := by field_simp
      rw [this, Real.sqrt_sq (by norm_num)]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]; linarith
  linarith

/-- Elementary Young's inequality bound: `|t|^(3/2) ≤ 1/4 + 3/4 * t^2`. -/
lemma abs_rpow_three_halves_le (t : ℝ) :
    |t| ^ (3 / 2 : ℝ) ≤ 1 / 4 + (3 / 4 : ℝ) * t ^ 2 := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg t) (by norm_num)
  have hlhs : (1 : ℝ) ^ (1 / 4 : ℝ) * (t ^ 2) ^ (3 / 4 : ℝ) = |t| ^ (3 / 2 : ℝ) := by
    rw [Real.one_rpow, one_mul, ← sq_abs t, ← Real.rpow_natCast |t| 2,
      ← Real.rpow_mul (abs_nonneg t)]
    norm_num
  linarith

lemma integrable_rpow_three_halves_mul_gaussPDF1 :
    Integrable (fun t : ℝ => |t| ^ (3 / 2 : ℝ) * gaussPDF1 t) := by
  have hdom : Integrable (fun t : ℝ => (1 / 4 + (3 / 4 : ℝ) * t ^ 2) * gaussPDF1 t) :=
    ((integrable_gaussPDF1.const_mul (1 / 4)).add
      (integrable_sq_mul_gaussPDF1.const_mul (3 / 4))).congr
      (Filter.Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; ring)
  have hcont : Continuous (fun t : ℝ => |t| ^ (3 / 2 : ℝ) * gaussPDF1 t) :=
    (continuous_abs.rpow_const fun _ => Or.inr (by norm_num)).mul gaussPDF1_continuous
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hnn : 0 ≤ |t| ^ (3 / 2 : ℝ) * gaussPDF1 t :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _) (gaussPDF1_nonneg t)
  have hnn2 : 0 ≤ (1 / 4 + (3 / 4 : ℝ) * t ^ 2) * gaussPDF1 t :=
    mul_nonneg (by positivity) (gaussPDF1_nonneg t)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hnn2]
  exact mul_le_mul_of_nonneg_right (abs_rpow_three_halves_le t) (gaussPDF1_nonneg t)

lemma integral_rpow_three_halves_mul_gaussPDF1_le_one :
    ∫ t : ℝ, |t| ^ (3 / 2 : ℝ) * gaussPDF1 t ≤ 1 := by
  have hdom : Integrable (fun t : ℝ => (1 / 4 + (3 / 4 : ℝ) * t ^ 2) * gaussPDF1 t) :=
    ((integrable_gaussPDF1.const_mul (1 / 4)).add
      (integrable_sq_mul_gaussPDF1.const_mul (3 / 4))).congr
      (Filter.Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; ring)
  calc ∫ t : ℝ, |t| ^ (3 / 2 : ℝ) * gaussPDF1 t
      ≤ ∫ t : ℝ, (1 / 4 + (3 / 4 : ℝ) * t ^ 2) * gaussPDF1 t :=
        integral_mono integrable_rpow_three_halves_mul_gaussPDF1 hdom fun t =>
          mul_le_mul_of_nonneg_right (abs_rpow_three_halves_le t) (gaussPDF1_nonneg t)
    _ = (1 / 4 : ℝ) * (∫ t : ℝ, gaussPDF1 t) +
        (3 / 4 : ℝ) * (∫ t : ℝ, t ^ 2 * gaussPDF1 t) := by
        have : (fun t : ℝ => (1 / 4 + (3 / 4 : ℝ) * t ^ 2) * gaussPDF1 t) =
            fun t => (1 / 4 : ℝ) * gaussPDF1 t + (3 / 4 : ℝ) * (t ^ 2 * gaussPDF1 t) := by
          ext t; ring
        rw [this, integral_add (integrable_gaussPDF1.const_mul _) (integrable_sq_mul_gaussPDF1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = 1 := by rw [integral_gaussPDF1, integral_sq_mul_gaussPDF1]; norm_num

end EuclideanLattice

end ModuleGaussianSmooth

/-! ============================================================================
    Module 6/18: EuclideanLattice/GaussianND.lean
    ============================================================================ -/
section ModuleGaussianND

namespace EuclideanLattice

open MeasureTheory Real

/-- Standard `n`-dimensional Gaussian probability density on `Eucl n`. -/
def gaussPDF (n : ℕ) (z : Eucl n) : ℝ :=
  ∏ i : Fin n, gaussPDF1 (z i)

lemma gaussPDF_pos (n : ℕ) (z : Eucl n) : 0 < gaussPDF n z :=
  Finset.prod_pos fun i _ => gaussPDF1_pos (z i)

lemma gaussPDF_nonneg (n : ℕ) (z : Eucl n) : 0 ≤ gaussPDF n z :=
  (gaussPDF_pos n z).le

lemma gaussPDF_continuous (n : ℕ) : Continuous (gaussPDF n) := by
  unfold gaussPDF
  apply continuous_finsetProd
  intro i _
  exact gaussPDF1_continuous.comp (EuclideanSpace.proj i).continuous

/-- Exponential form of `gaussPDF n`. -/
lemma gaussPDF_eq_exp (n : ℕ) (z : Eucl n) :
    gaussPDF n z = (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖z‖ ^ 2 / 2) := by
  unfold gaussPDF gaussPDF1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_div]

/-- `gaussPDF n` is invariant under every linear isometry of `Eucl n`. -/
lemma gaussPDF_comp_isometry {n : ℕ} (R : Eucl n ≃ₗᵢ[ℝ] Eucl n) (z : Eucl n) :
    gaussPDF n (R z) = gaussPDF n z := by
  rw [gaussPDF_eq_exp, gaussPDF_eq_exp, R.norm_map]

/-- Helper: change of integral between `Eucl n` and `Fin n → ℝ`. -/
lemma integral_eucl_eq_integral_pi {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Eucl n → E) :
    ∫ z : Eucl n, g z = ∫ x : Fin n → ℝ, g ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [← hmp.integral_comp']
  simp

lemma integrable_eucl_iff_pi {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Eucl n → E) :
    Integrable g ↔ Integrable (fun x : Fin n → ℝ => g ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x)) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).symm

lemma integrable_gaussPDF_pi (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, gaussPDF1 (x i)) := by
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun _ => integrable_gaussPDF1

lemma integrable_gaussPDF (n : ℕ) : Integrable (gaussPDF n) := by
  rw [integrable_eucl_iff_pi]
  exact (integrable_gaussPDF_pi n).congr (Filter.Eventually.of_forall fun x => by
    simp [gaussPDF])

lemma integral_gaussPDF (n : ℕ) : ∫ z : Eucl n, gaussPDF n z = 1 := by
  rw [integral_eucl_eq_integral_pi]
  simp_rw [gaussPDF]
  change ∫ x : Fin n → ℝ, ∏ i : Fin n, gaussPDF1 (x i) = 1
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (t : ℝ) => gaussPDF1 t)]
  simp [integral_gaussPDF1]

/-- Rotation invariance of integration against `gaussPDF n`. -/
lemma integral_gaussPDF_comp_isometry {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : Eucl n ≃ₗᵢ[ℝ] Eucl n) (g : Eucl n → Y) :
    ∫ z : Eucl n, gaussPDF n z • g (R z) = ∫ z : Eucl n, gaussPDF n z • g z := by
  have hmp := R.measurePreserving
  have heq : (fun z : Eucl n => gaussPDF n z • g (R z)) =
      fun z => gaussPDF n (R z) • g (R z) := by
    ext z; rw [gaussPDF_comp_isometry]
  rw [heq]
  exact hmp.integral_comp R.toHomeomorph.measurableEmbedding (fun z => gaussPDF n z • g z)

/-- Integrability of any product `f_i (x i) * ∏_{j ≠ i} gaussPDF1 (x j)` on `Fin n → ℝ`. -/
lemma integrable_single_mul_gaussPDF_pi {n : ℕ} (i : Fin n)
    {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x : Fin n → ℝ => f (x i) * ∏ j ∈ Finset.univ.erase i, gaussPDF1 (x j)) := by
  have h : (fun x : Fin n → ℝ => f (x i) * ∏ j ∈ Finset.univ.erase i, gaussPDF1 (x j)) =
      fun x => ∏ j : Fin n, (if j = i then f (x j) else gaussPDF1 (x j)) := by
    ext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl; intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [h, MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod (f := fun j t => if j = i then f t else gaussPDF1 t) fun j => by
    by_cases hji : j = i <;> simp [hji, hf, integrable_gaussPDF1]

lemma integrable_coord_mul_gaussPDF_pi {n : ℕ} (i : Fin n)
    {f : ℝ → ℝ} (hf : Integrable (fun t => f t * gaussPDF1 t)) :
    Integrable (fun x : Fin n → ℝ => f (x i) * ∏ j : Fin n, gaussPDF1 (x j)) := by
  refine (integrable_single_mul_gaussPDF_pi i hf).congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ (fun j => gaussPDF1 (x j)) (Finset.mem_univ i)]
  ring

lemma integral_coord_mul_gaussPDF {n : ℕ} (i : Fin n)
    {f : ℝ → ℝ} :
    ∫ z : Eucl n, f (z i) * gaussPDF n z = ∫ t : ℝ, f t * gaussPDF1 t := by
  rw [integral_eucl_eq_integral_pi]
  have hrew : (fun x : Fin n → ℝ => f ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x i) *
      gaussPDF n ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x)) =
      fun x => ∏ j : Fin n, (if j = i then f (x j) * gaussPDF1 (x j) else gaussPDF1 (x j)) := by
    ext x
    simp only [gaussPDF]
    change f (x i) * ∏ j : Fin n, gaussPDF1 (x j) = _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => gaussPDF1 (x j)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then f (x j) * gaussPDF1 (x j) else gaussPDF1 (x j)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hprod : ∏ j ∈ Finset.univ.erase i,
        (if j = i then f (x j) * gaussPDF1 (x j) else gaussPDF1 (x j)) =
        ∏ j ∈ Finset.univ.erase i, gaussPDF1 (x j) := by
      apply Finset.prod_congr rfl; intro j hj
      simp [Finset.ne_of_mem_erase hj]
    rw [hprod]; ring
  rw [hrew, MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j t => if j = i then f t * gaussPDF1 t else gaussPDF1 t)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : ∏ j ∈ Finset.univ.erase i,
      ∫ t : ℝ, (if j = i then f t * gaussPDF1 t else gaussPDF1 t) = 1 := by
    apply Finset.prod_eq_one; intro j hj
    simp [Finset.ne_of_mem_erase hj, integral_gaussPDF1]
  rw [hrest, mul_one]

lemma integrable_coord_sq_mul_gaussPDF {n : ℕ} (i : Fin n) :
    Integrable (fun z : Eucl n => (z i) ^ 2 * gaussPDF n z) := by
  rw [integrable_eucl_iff_pi]
  exact (integrable_coord_mul_gaussPDF_pi i integrable_sq_mul_gaussPDF1).congr
    (Filter.Eventually.of_forall fun x => by simp [gaussPDF])

lemma integrable_coord_abs_mul_gaussPDF {n : ℕ} (i : Fin n) :
    Integrable (fun z : Eucl n => |z i| * gaussPDF n z) := by
  rw [integrable_eucl_iff_pi]
  exact (integrable_coord_mul_gaussPDF_pi i integrable_abs_mul_gaussPDF1).congr
    (Filter.Eventually.of_forall fun x => by simp [gaussPDF])

lemma integrable_norm_sq_mul_gaussPDF (n : ℕ) :
    Integrable (fun z : Eucl n => ‖z‖ ^ 2 * gaussPDF n z) := by
  have h : (fun z : Eucl n => ‖z‖ ^ 2 * gaussPDF n z) =
      fun z => ∑ i : Fin n, (z i) ^ 2 * gaussPDF n z := by
    ext z
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    congr 1; ext i; simp [Real.norm_eq_abs]
  rw [h]
  exact integrable_finsetSum _ fun i _ => integrable_coord_sq_mul_gaussPDF i

lemma integral_norm_sq_mul_gaussPDF (n : ℕ) :
    ∫ z : Eucl n, ‖z‖ ^ 2 * gaussPDF n z = (n : ℝ) := by
  have h : (fun z : Eucl n => ‖z‖ ^ 2 * gaussPDF n z) =
      fun z => ∑ i : Fin n, (z i) ^ 2 * gaussPDF n z := by
    ext z
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    congr 1; ext i; simp [Real.norm_eq_abs]
  rw [h, integral_finsetSum _ fun i _ => integrable_coord_sq_mul_gaussPDF i]
  simp_rw [integral_coord_mul_gaussPDF (f := fun t => t ^ 2), integral_sq_mul_gaussPDF1]
  simp

lemma integrable_norm_mul_gaussPDF (n : ℕ) :
    Integrable (fun z : Eucl n => ‖z‖ * gaussPDF n z) := by
  have hdom : Integrable (fun z : Eucl n => (1 + ‖z‖ ^ 2) * gaussPDF n z) :=
    ((integrable_gaussPDF n).add (integrable_norm_sq_mul_gaussPDF n)).congr
      (Filter.Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
  have hcont : Continuous (fun z : Eucl n => ‖z‖ * gaussPDF n z) :=
    continuous_norm.mul (gaussPDF_continuous n)
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hnn1 : 0 ≤ ‖z‖ * gaussPDF n z := mul_nonneg (norm_nonneg z) (gaussPDF_nonneg n z)
  have hnn2 : 0 ≤ (1 + ‖z‖ ^ 2) * gaussPDF n z := mul_nonneg (by positivity) (gaussPDF_nonneg n z)
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖ - 1)]) (gaussPDF_nonneg n z)

lemma integral_norm_mul_gaussPDF_le_sqrt (n : ℕ) :
    ∫ z : Eucl n, ‖z‖ * gaussPDF n z ≤ Real.sqrt (n : ℝ) := by
  have hle : ∀ z : Eucl n, ‖z‖ ≤ (1 + ‖z‖ ^ 2 / (Real.sqrt (n : ℝ)) ^ 2) * Real.sqrt (n : ℝ) / 2 := by
    intro z
    by_cases hn : n = 0
    · subst hn; simp [Subsingleton.elim z 0]
    · have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp [hpos.ne']
      nlinarith [sq_nonneg (‖z‖ - Real.sqrt (n : ℝ))]
  by_cases hn : n = 0
  · subst hn
    have : (fun z : Eucl 0 => ‖z‖ * gaussPDF 0 z) = fun _ => 0 := by
      ext z; simp [Subsingleton.elim z 0]
    simp [this]
  · have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hdom_eq : (fun z : Eucl n => (1 + ‖z‖ ^ 2 / (Real.sqrt (n : ℝ)) ^ 2) * Real.sqrt (n : ℝ) / 2 * gaussPDF n z) =
        fun z => (Real.sqrt (n : ℝ) / 2) * gaussPDF n z + (1 / (2 * Real.sqrt (n : ℝ))) * (‖z‖ ^ 2 * gaussPDF n z) := by
      ext z; field_simp [hpos.ne']
    have hdom : Integrable (fun z : Eucl n => (1 + ‖z‖ ^ 2 / (Real.sqrt (n : ℝ)) ^ 2) * Real.sqrt (n : ℝ) / 2 * gaussPDF n z) := by
      rw [hdom_eq]
      exact ((integrable_gaussPDF n).const_mul _).add ((integrable_norm_sq_mul_gaussPDF n).const_mul _)
    calc ∫ z : Eucl n, ‖z‖ * gaussPDF n z
        ≤ ∫ z : Eucl n, (1 + ‖z‖ ^ 2 / (Real.sqrt (n : ℝ)) ^ 2) * Real.sqrt (n : ℝ) / 2 * gaussPDF n z :=
          integral_mono (integrable_norm_mul_gaussPDF n) hdom fun z =>
            mul_le_mul_of_nonneg_right (hle z) (gaussPDF_nonneg n z)
      _ = (Real.sqrt (n : ℝ) / 2) * (∫ z, gaussPDF n z) +
          (1 / (2 * Real.sqrt (n : ℝ))) * (∫ z, ‖z‖ ^ 2 * gaussPDF n z) := by
          rw [hdom_eq, integral_add ((integrable_gaussPDF n).const_mul _)
            ((integrable_norm_sq_mul_gaussPDF n).const_mul _),
            integral_const_mul, integral_const_mul]
      _ = Real.sqrt (n : ℝ) := by
          rw [integral_gaussPDF, integral_norm_sq_mul_gaussPDF]
          rw [← hsq, Real.sqrt_sq hpos.le]; field_simp [hpos.ne']; ring

lemma integral_l1_mul_gaussPDF (n : ℕ) :
    ∫ z : Eucl n, (∑ i : Fin n, |z i|) * gaussPDF n z = (n : ℝ) * Real.sqrt (2 / Real.pi) := by
  have h : (fun z : Eucl n => (∑ i : Fin n, |z i|) * gaussPDF n z) =
      fun z => ∑ i : Fin n, |z i| * gaussPDF n z := by
    ext z; rw [Finset.sum_mul]
  rw [h, integral_finsetSum _ fun i _ => integrable_coord_abs_mul_gaussPDF i]
  simp_rw [integral_coord_mul_gaussPDF (f := fun t => |t|), integral_abs_mul_gaussPDF1]
  simp

/-- For any unit vector `v : Eucl n` (with `n ≥ 1`), there is a linear isometry `R`
mapping the first standard basis vector `e₀` to `v`. -/
lemma exists_isometry_mapping_e0 {n : ℕ} (hn : 0 < n) {v : Eucl n} (hv : ‖v‖ = 1) :
    ∃ R : Eucl n ≃ₗᵢ[ℝ] Eucl n, R (EuclideanSpace.single ⟨0, hn⟩ 1) = v := by
  set e0 : Eucl n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases heq : e0 = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (Eucl n), heq⟩
  · let w : Eucl n := e0 - v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heq
    let K : Submodule ℝ (Eucl n) := (Submodule.span ℝ {w})ᗮ
    refine ⟨K.reflection, ?_⟩
    -- Reflection across (span {e0 - v})ᗮ sends e0 to v because ‖e0‖ = ‖v‖ = 1
    have hsum_mem : e0 + v ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm v e0, he0, hv]
      ring
    have hdiff_mem : e0 - v ∈ Kᗮ := by
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.subset_span rfl
    have hfix : K.reflection (e0 + v) = e0 + v :=
      Submodule.reflection_mem_subspace_eq_self hsum_mem
    have hneg : K.reflection (e0 - v) = -(e0 - v) :=
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hdiff_mem
    have h2 : (2 : ℝ) • K.reflection e0 = (2 : ℝ) • v := by
      have hsplit : e0 + v + (e0 - v) = (2 : ℝ) • e0 := by
        ext i; simp; ring
      calc (2 : ℝ) • K.reflection e0
          = K.reflection ((2 : ℝ) • e0) := (map_smul _ _ _).symm
        _ = K.reflection (e0 + v + (e0 - v)) := by rw [hsplit]
        _ = K.reflection (e0 + v) + K.reflection (e0 - v) := map_add _ _ _
        _ = (e0 + v) + -(e0 - v) := by rw [hfix, hneg]
        _ = (2 : ℝ) • v := by ext i; simp; ring
    exact smul_right_injective (Eucl n) (by norm_num : (2 : ℝ) ≠ 0) h2

/-- `n`-dimensional Gaussian smoothing: `G_σ(z) = E[h(z + σ Z)]` for `Z ~ N(0, I_n)`. -/
def gaussSmooth {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (σ : ℝ) (h : Eucl n → Y) (z : Eucl n) : Y :=
  ∫ w : Eucl n, gaussPDF n w • h (z + σ • w)

lemma integrable_gaussPDF_smul_of_lip {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : NNReal} {h : Eucl n → Y} (hh : LipschitzWith K h) (σ : ℝ) (z : Eucl n) :
    Integrable (fun w : Eucl n => gaussPDF n w • h (z + σ • w)) := by
  have hcont : Continuous (fun w : Eucl n => gaussPDF n w • h (z + σ • w)) :=
    (gaussPDF_continuous n).smul (hh.continuous.comp (continuous_const.add (continuous_id.const_smul σ)))
  have hdom : Integrable (fun w : Eucl n => (‖h z‖ + (K : ℝ) * |σ| * ‖w‖) * gaussPDF n w) :=
    (((integrable_gaussPDF n).const_mul ‖h z‖).add
      ((integrable_norm_mul_gaussPDF n).const_mul ((K : ℝ) * |σ|))).congr
      (Filter.Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; ring)
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_of_nonneg (gaussPDF_nonneg n w)]
  have hbound : ‖h (z + σ • w)‖ ≤ ‖h z‖ + (K : ℝ) * |σ| * ‖w‖ := by
    have h1 : ‖h (z + σ • w) - h z‖ ≤ (K : ℝ) * ‖(z + σ • w) - z‖ := by
      simpa only [dist_eq_norm] using hh.dist_le_mul (z + σ • w) z
    have h2 : ‖(z + σ • w) - z‖ = |σ| * ‖w‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    rw [h2] at h1
    have h3 : ‖h (z + σ • w)‖ ≤ ‖h z‖ + ‖h (z + σ • w) - h z‖ := by
      simpa [add_comm] using norm_add_le (h (z + σ • w) - h z) (h z)
    linarith
  have hnn : 0 ≤ (‖h z‖ + (K : ℝ) * |σ| * ‖w‖) * gaussPDF n w :=
    mul_nonneg (by positivity) (gaussPDF_nonneg n w)
  rw [Real.norm_of_nonneg hnn]
  calc gaussPDF n w * ‖h (z + σ • w)‖
      ≤ gaussPDF n w * (‖h z‖ + (K : ℝ) * |σ| * ‖w‖) :=
        mul_le_mul_of_nonneg_left hbound (gaussPDF_nonneg n w)
    _ = (‖h z‖ + (K : ℝ) * |σ| * ‖w‖) * gaussPDF n w := by ring

lemma gaussSmooth_zero {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (h : Eucl n → Y) (z : Eucl n) :
    gaussSmooth 0 h z = h z := by
  unfold gaussSmooth
  simp only [zero_smul, add_zero]
  rw [integral_smul_const, integral_gaussPDF, one_smul]

lemma gaussSmooth_lipschitz {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : NNReal} {h : Eucl n → Y} (hh : LipschitzWith K h) (σ : ℝ) :
    LipschitzWith K (gaussSmooth σ h) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro z w
  unfold gaussSmooth
  rw [← integral_sub (integrable_gaussPDF_smul_of_lip hh σ z)
    (integrable_gaussPDF_smul_of_lip hh σ w)]
  have hdom : Integrable (fun u : Eucl n => ((K : ℝ) * ‖z - w‖) * gaussPDF n u) :=
    (integrable_gaussPDF n).const_mul _
  calc ‖∫ u : Eucl n, (gaussPDF n u • h (z + σ • u) - gaussPDF n u • h (w + σ • u))‖
      ≤ ∫ u : Eucl n, ‖gaussPDF n u • h (z + σ • u) - gaussPDF n u • h (w + σ • u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : Eucl n, ((K : ℝ) * ‖z - w‖) * gaussPDF n u := by
        apply integral_mono ((integrable_gaussPDF_smul_of_lip hh σ z).sub
          (integrable_gaussPDF_smul_of_lip hh σ w)).norm hdom
        intro u
        dsimp only [Pi.sub_apply]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gaussPDF_nonneg n u)]
        have hlip : ‖h (z + σ • u) - h (w + σ • u)‖ ≤ (K : ℝ) * ‖z - w‖ := by
          have := hh.dist_le_mul (z + σ • u) (w + σ • u)
          simpa [dist_eq_norm] using this
        calc gaussPDF n u * ‖h (z + σ • u) - h (w + σ • u)‖
            ≤ gaussPDF n u * ((K : ℝ) * ‖z - w‖) :=
              mul_le_mul_of_nonneg_left hlip (gaussPDF_nonneg n u)
          _ = ((K : ℝ) * ‖z - w‖) * gaussPDF n u := by ring
    _ = (K : ℝ) * ‖z - w‖ := by rw [integral_const_mul, integral_gaussPDF, mul_one]

/-- Uniform convergence bound: `‖gaussSmooth σ h z - h z‖ ≤ K * |σ| * √n`. -/
lemma gaussSmooth_sub_self_le {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {K : NNReal} {h : Eucl n → Y} (hh : LipschitzWith K h) (σ : ℝ) (z : Eucl n) :
    ‖gaussSmooth σ h z - h z‖ ≤ (K : ℝ) * |σ| * Real.sqrt (n : ℝ) := by
  have h0 : h z = gaussSmooth 0 h z := (gaussSmooth_zero h z).symm
  rw [h0]
  unfold gaussSmooth
  rw [← integral_sub (integrable_gaussPDF_smul_of_lip hh σ z)
    (integrable_gaussPDF_smul_of_lip hh 0 z)]
  have hdom : Integrable (fun u : Eucl n => ((K : ℝ) * |σ|) * (‖u‖ * gaussPDF n u)) :=
    (integrable_norm_mul_gaussPDF n).const_mul _
  calc ‖∫ u : Eucl n, (gaussPDF n u • h (z + σ • u) - gaussPDF n u • h (z + (0 : ℝ) • u))‖
      ≤ ∫ u : Eucl n, ‖gaussPDF n u • h (z + σ • u) - gaussPDF n u • h (z + (0 : ℝ) • u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : Eucl n, ((K : ℝ) * |σ|) * (‖u‖ * gaussPDF n u) := by
        apply integral_mono ((integrable_gaussPDF_smul_of_lip hh σ z).sub
          (integrable_gaussPDF_smul_of_lip hh 0 z)).norm hdom
        intro u
        dsimp only [Pi.sub_apply]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gaussPDF_nonneg n u)]
        have hlip : ‖h (z + σ • u) - h z‖ ≤ (K : ℝ) * |σ| * ‖u‖ := by
          have := hh.dist_le_mul (z + σ • u) z
          simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, mul_assoc] using this
        simp only [zero_smul, add_zero]
        calc gaussPDF n u * ‖h (z + σ • u) - h z‖
            ≤ gaussPDF n u * ((K : ℝ) * |σ| * ‖u‖) :=
              mul_le_mul_of_nonneg_left hlip (gaussPDF_nonneg n u)
          _ = ((K : ℝ) * |σ|) * (‖u‖ * gaussPDF n u) := by ring
    _ = ((K : ℝ) * |σ|) * ∫ u : Eucl n, ‖u‖ * gaussPDF n u := integral_const_mul _ _
    _ ≤ ((K : ℝ) * |σ|) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_gaussPDF_le_sqrt n) (by positivity)

end EuclideanLattice

end ModuleGaussianND

/-! ============================================================================
    Module 7/18: EuclideanLattice/GaussianDeriv.lean
    ============================================================================ -/
section ModuleGaussianDeriv

namespace EuclideanLattice

open MeasureTheory Real

/-- Reflection across `vᗮ`: sends `u ↦ u - 2 ⟪u, v⟫ v`. -/
def householderReflect {n : ℕ} {v : Eucl n} (_hv : ‖v‖ = 1) : Eucl n ≃ₗᵢ[ℝ] Eucl n :=
  ((Submodule.span ℝ {v})ᗮ).reflection

lemma householderReflect_apply {n : ℕ} {v : Eucl n} (hv : ‖v‖ = 1) (u : Eucl n) :
    householderReflect hv u = u - (2 * inner ℝ u v) • v := by
  let K : Submodule ℝ (Eucl n) := (Submodule.span ℝ {v})ᗮ
  have hu_orth : u - inner ℝ u v • v ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hv]
    simp
  have hv_mem : inner ℝ u v • v ∈ Kᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h1 : K.reflection (u - inner ℝ u v • v) = u - inner ℝ u v • v :=
    Submodule.reflection_mem_subspace_eq_self hu_orth
  have h2 : K.reflection (inner ℝ u v • v) = -(inner ℝ u v • v) :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hv_mem
  have hdecomp : u = (u - inner ℝ u v • v) + inner ℝ u v • v := by abel
  calc householderReflect hv u
      = K.reflection ((u - inner ℝ u v • v) + inner ℝ u v • v) := by
          change K.reflection u = _; rw [← hdecomp]
    _ = K.reflection (u - inner ℝ u v • v) + K.reflection (inner ℝ u v • v) := map_add _ _ _
    _ = (u - inner ℝ u v • v) + -(inner ℝ u v • v) := by rw [h1, h2]
    _ = u - (2 * inner ℝ u v) • v := by ext i; simp; ring

lemma householderReflect_inner_self {n : ℕ} {v : Eucl n} (hv : ‖v‖ = 1) (u : Eucl n) :
    inner ℝ (householderReflect hv u) v = -inner ℝ u v := by
  rw [householderReflect_apply, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv]
  simp; ring

lemma householderReflect_proj_orth {n : ℕ} {v : Eucl n} (hv : ‖v‖ = 1) (u : Eucl n) :
    householderReflect hv u - inner ℝ (householderReflect hv u) v • v =
    u - inner ℝ u v • v := by
  rw [householderReflect_inner_self, householderReflect_apply]
  ext i; simp; ring

/-- 1D marginal of `gaussPDF n` along any unit vector `v`. -/
lemma integral_inner_mul_gaussPDF {n : ℕ} (hn : 0 < n) {v : Eucl n} (hv : ‖v‖ = 1)
    (f : ℝ → ℝ) :
    ∫ w : Eucl n, f (inner ℝ w v) * gaussPDF n w = ∫ t : ℝ, f t * gaussPDF1 t := by
  rcases exists_isometry_mapping_e0 hn hv with ⟨R, hR⟩
  have h1 := integral_gaussPDF_comp_isometry R (fun w => f (inner ℝ w v))
  have h2 : ∀ w : Eucl n, f (inner ℝ (R w) v) = f (w ⟨0, hn⟩) := by
    intro w
    congr 1
    rw [← hR, R.inner_map_map]
    simp [EuclideanSpace.inner_single_right]
  have heq : (fun w : Eucl n => gaussPDF n w • f (inner ℝ w v)) =
      fun w => f (inner ℝ w v) * gaussPDF n w := by
    ext w; simp [smul_eq_mul, mul_comm]
  rw [← heq, ← h1]
  simp_rw [h2, smul_eq_mul, mul_comm (gaussPDF n _)]
  exact integral_coord_mul_gaussPDF (⟨0, hn⟩ : Fin n)

/-- Integrability of `w ↦ g w * exp (-‖w‖² / 4)` for any continuous polynomial growth. -/
lemma integrable_exp_neg_norm_sq_div_four (n : ℕ) :
    Integrable (fun w : Eucl n => Real.exp (-‖w‖ ^ 2 / 4)) := by
  rw [integrable_eucl_iff_pi]
  have h : (fun x : Fin n → ℝ => Real.exp (-‖(MeasurableEquiv.toLp 2 (Fin n → ℝ)) x‖ ^ 2 / 4)) =
      fun x => ∏ i : Fin n, Real.exp (-(1 / 4 : ℝ) * (x i) ^ 2) := by
    ext x
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1; ext i; simp; ring
  rw [h, MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod (f := fun _ t => Real.exp (-(1 / 4 : ℝ) * t ^ 2))
    fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)

lemma integrable_norm_pow_exp_neg_div_four (n k : ℕ) :
    Integrable (fun w : Eucl n => ‖w‖ ^ k * Real.exp (-‖w‖ ^ 2 / 4)) := by
  have hpi : Integrable (fun w : Eucl n => Real.exp (-‖w‖ ^ 2 / 8)) := by
    rw [integrable_eucl_iff_pi]
    have h : (fun x : Fin n → ℝ => Real.exp (-‖(MeasurableEquiv.toLp 2 (Fin n → ℝ)) x‖ ^ 2 / 8)) =
        fun x => ∏ i : Fin n, Real.exp (-(1 / 8 : ℝ) * (x i) ^ 2) := by
      ext x
      rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
      congr 1
      simp_rw [Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      congr 1; ext i; simp; ring
    rw [h, MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (f := fun _ t => Real.exp (-(1 / 8 : ℝ) * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
  -- Elementary bound: r^k * exp(-r^2/8) ≤ (8k)^k (since exp(r^2/(8k)) ≥ r^2/(8k))
  have hbd : ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-r ^ 2 / 8) ≤ (1 + 8 * (k : ℝ)) ^ k := by
    intro r hr
    by_cases hk : k = 0
    · subst hk; simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have h1 : 1 + r ^ 2 / (8 * (k : ℝ)) ≤ Real.exp (r ^ 2 / (8 * (k : ℝ))) := by
        linarith [Real.add_one_le_exp (r ^ 2 / (8 * (k : ℝ)))]
      have hr_le : r ≤ 1 + r ^ 2 / (8 * (k : ℝ)) * (8 * (k : ℝ)) := by
        have hpos : 0 < 8 * (k : ℝ) := by positivity
        field_simp [hpos.ne']
        nlinarith [sq_nonneg (r - 1)]
      have hpow : r ^ k ≤ (1 + 8 * (k : ℝ)) ^ k * (1 + r ^ 2 / (8 * (k : ℝ))) ^ k := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ hr
        have hpos : 0 < 8 * (k : ℝ) := by positivity
        have : r ^ 2 / (8 * (k : ℝ)) * (8 * (k : ℝ)) = r ^ 2 := div_mul_cancel₀ _ hpos.ne'
        nlinarith [sq_nonneg (r - 1)]
      have hexp_pow : (1 + r ^ 2 / (8 * (k : ℝ))) ^ k ≤ Real.exp (r ^ 2 / 8) := by
        calc (1 + r ^ 2 / (8 * (k : ℝ))) ^ k
            ≤ (Real.exp (r ^ 2 / (8 * (k : ℝ)))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
          _ = Real.exp ((k : ℝ) * (r ^ 2 / (8 * (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp (r ^ 2 / 8) := by congr 1; field_simp [hkpos.ne']
      have hprod : r ^ k ≤ (1 + 8 * (k : ℝ)) ^ k * Real.exp (r ^ 2 / 8) :=
        le_trans hpow (mul_le_mul_of_nonneg_left hexp_pow (by positivity))
      have := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-r ^ 2 / 8)).le
      calc r ^ k * Real.exp (-r ^ 2 / 8)
          ≤ (1 + 8 * (k : ℝ)) ^ k * Real.exp (r ^ 2 / 8) * Real.exp (-r ^ 2 / 8) := this
        _ = (1 + 8 * (k : ℝ)) ^ k * Real.exp (r ^ 2 / 8 + (-r ^ 2 / 8)) := by rw [mul_assoc, ← Real.exp_add]
        _ = (1 + 8 * (k : ℝ)) ^ k := by rw [show r ^ 2 / 8 + -r ^ 2 / 8 = 0 by ring, Real.exp_zero, mul_one]
  have hcont : Continuous (fun w : Eucl n => ‖w‖ ^ k * Real.exp (-‖w‖ ^ 2 / 4)) := by fun_prop
  refine (hpi.const_mul ((1 + 8 * (k : ℝ)) ^ k)).mono hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  have hnn : 0 ≤ ‖w‖ ^ k * Real.exp (-‖w‖ ^ 2 / 4) := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  have hsplit : Real.exp (-‖w‖ ^ 2 / 4) = Real.exp (-‖w‖ ^ 2 / 8) * Real.exp (-‖w‖ ^ 2 / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbd ‖w‖ (norm_nonneg w)) (Real.exp_pos _).le

/-- Simple directional derivative of `gaussSmooth σ h` along a unit vector `v`. -/
theorem hasDerivAt_gaussSmooth_line_simple {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {K : NNReal} {h : Eucl n → Y} (hh : LipschitzWith K h)
    {σ : ℝ} (hσ : 0 < σ) (z : Eucl n) {v : Eucl n} (hv : ‖v‖ = 1) :
    HasDerivAt (fun t : ℝ => gaussSmooth σ h (z + t • v))
      (σ⁻¹ • ∫ w : Eucl n, (inner ℝ w v * gaussPDF n w) • h (z + σ • w)) 0 := by
  -- Change of variables: gaussSmooth σ h (z + t • v) = ∫ u, gaussPDF n (u - (t/σ) • v) • h (z + σ • u)
  have hcov : ∀ t : ℝ, gaussSmooth σ h (z + t • v) =
      ∫ u : Eucl n, gaussPDF n (u - (t / σ) • v) • h (z + σ • u) := by
    intro t
    unfold gaussSmooth
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun u : Eucl n => gaussPDF n (u - (t / σ) • v) • h (z + σ • u)) ((t / σ) • v)
    rw [← hshift]
    congr 1; ext w
    simp only [add_sub_cancel_right]
    congr 2
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hσ.ne']
    abel
  simp_rw [hcov]
  let F : ℝ → Eucl n → Y := fun t u => gaussPDF n (u - (t / σ) • v) • h (z + σ • u)
  let F' : ℝ → Eucl n → Y := fun t u =>
    ((inner ℝ (u - (t / σ) • v) v / σ) * gaussPDF n (u - (t / σ) • v)) • h (z + σ • u)
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have hdom_bd : ∀ t ∈ Metric.ball (0 : ℝ) σ, ∀ u : Eucl n,
      ‖F' t u‖ ≤ (c * Real.exp (1 / 2) / σ) *
        ((‖u‖ + 1) * (‖h z‖ + (K : ℝ) * σ * ‖u‖) * Real.exp (-‖u‖ ^ 2 / 4)) := by
    intro t ht u
    have ht_lt : |t| < σ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have hs_le : |t / σ| ≤ 1 := by
      rw [abs_div, abs_of_pos hσ]; exact (div_le_one hσ).mpr ht_lt.le
    have hnorm_sub : ‖u - (t / σ) • v‖ ≤ ‖u‖ + 1 := by
      calc ‖u - (t / σ) • v‖
          ≤ ‖u‖ + ‖(t / σ) • v‖ := norm_sub_le _ _
        _ = ‖u‖ + |t / σ| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖u‖ + |t / σ| := by rw [hv, mul_one]
        _ ≤ ‖u‖ + 1 := by linarith
    have hinner_le : |inner ℝ (u - (t / σ) • v) v| ≤ ‖u‖ + 1 := by
      calc |inner ℝ (u - (t / σ) • v) v|
          ≤ ‖u - (t / σ) • v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖u - (t / σ) • v‖ := by rw [hv, mul_one]
        _ ≤ ‖u‖ + 1 := hnorm_sub
    have hsq_ge : ‖u‖ ^ 2 / 2 - 1 ≤ ‖u - (t / σ) • v‖ ^ 2 := by
      have h1 : ‖u‖ ≤ ‖u - (t / σ) • v‖ + 1 := by
        calc ‖u‖ = ‖(u - (t / σ) • v) + (t / σ) • v‖ := by abel_nf
          _ ≤ ‖u - (t / σ) • v‖ + ‖(t / σ) • v‖ := norm_add_le _ _
          _ = ‖u - (t / σ) • v‖ + |t / σ| := by rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
          _ ≤ ‖u - (t / σ) • v‖ + 1 := by linarith
      nlinarith [sq_nonneg (‖u - (t / σ) • v‖ - 1), norm_nonneg (u - (t / σ) • v)]
    have hexp_le : gaussPDF n (u - (t / σ) • v) ≤
        c * Real.exp (1 / 2) * Real.exp (-‖u‖ ^ 2 / 4) := by
      rw [gaussPDF_eq_exp]
      have harg : -‖u - (t / σ) • v‖ ^ 2 / 2 ≤ 1 / 2 + (-‖u‖ ^ 2 / 4) := by linarith
      calc c * Real.exp (-‖u - (t / σ) • v‖ ^ 2 / 2)
          ≤ c * Real.exp (1 / 2 + (-‖u‖ ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)
        _ = c * Real.exp (1 / 2) * Real.exp (-‖u‖ ^ 2 / 4) := by rw [Real.exp_add]; ring
    have hh_le : ‖h (z + σ • u)‖ ≤ ‖h z‖ + (K : ℝ) * σ * ‖u‖ := by
      have h1 : ‖h (z + σ • u) - h z‖ ≤ (K : ℝ) * σ * ‖u‖ := by
        have := hh.dist_le_mul (z + σ • u) z
        simpa [dist_eq_norm, norm_smul, Real.norm_of_nonneg hσ.le, mul_assoc] using this
      have h2 : ‖h (z + σ • u)‖ ≤ ‖h z‖ + ‖h (z + σ • u) - h z‖ := by
        simpa [add_comm] using norm_add_le (h (z + σ • u) - h z) (h z)
      linarith
    dsimp only [F']
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hσ,
      abs_of_pos (gaussPDF_pos n _)]
    calc |inner ℝ (u - (t / σ) • v) v| / σ * gaussPDF n (u - (t / σ) • v) * ‖h (z + σ • u)‖
        ≤ (‖u‖ + 1) / σ * (c * Real.exp (1 / 2) * Real.exp (-‖u‖ ^ 2 / 4)) *
            (‖h z‖ + (K : ℝ) * σ * ‖u‖) := by
          have := gaussPDF_nonneg n (u - (t / σ) • v)
          gcongr
      _ = (c * Real.exp (1 / 2) / σ) *
            ((‖u‖ + 1) * (‖h z‖ + (K : ℝ) * σ * ‖u‖) * Real.exp (-‖u‖ ^ 2 / 4)) := by ring
  let bound : Eucl n → ℝ := fun u =>
    (c * Real.exp (1 / 2) / σ) *
      ((‖u‖ + 1) * (‖h z‖ + (K : ℝ) * σ * ‖u‖) * Real.exp (-‖u‖ ^ 2 / 4))
  have hbound_int : Integrable bound := by
    have h0 := integrable_norm_pow_exp_neg_div_four n 0
    have h1 := integrable_norm_pow_exp_neg_div_four n 1
    have h2 := integrable_norm_pow_exp_neg_div_four n 2
    have hsum : Integrable (fun u : Eucl n =>
        ‖h z‖ * (‖u‖ ^ 0 * Real.exp (-‖u‖ ^ 2 / 4)) +
        (‖h z‖ + (K : ℝ) * σ) * (‖u‖ ^ 1 * Real.exp (-‖u‖ ^ 2 / 4)) +
        ((K : ℝ) * σ) * (‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 4))) :=
      ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
    exact (hsum.congr (Filter.Eventually.of_forall fun u => by simp; ring)).const_mul _
  have hF_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t => by
      have hc1 : Continuous (fun u : Eucl n => gaussPDF n (u - (t / σ) • v)) :=
        (gaussPDF_continuous n).comp (continuous_id.sub continuous_const)
      have hc2 : Continuous (fun u : Eucl n => h (z + σ • u)) :=
        hh.continuous.comp (continuous_const.add (continuous_id.const_smul σ))
      exact (hc1.smul hc2).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    simpa [F] using integrable_gaussPDF_smul_of_lip hh σ z
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hc : Continuous (F' 0) := by
      dsimp only [F']
      simp only [zero_div, zero_smul, sub_zero]
      exact (((continuous_id.inner continuous_const).div_const σ).mul (gaussPDF_continuous n)).smul
        (hh.continuous.comp (continuous_const.add (continuous_id.const_smul σ)))
    exact hc.aestronglyMeasurable
  have hF_diff : ∀ᵐ u ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) σ, HasDerivAt (F · u) (F' t u) t :=
    Filter.Eventually.of_forall fun u t _ => by
      dsimp only [F, F']
      have harg : HasDerivAt (fun s : ℝ => -‖u - (s / σ) • v‖ ^ 2 / 2)
          (inner ℝ (u - (t / σ) • v) v / σ) t := by
        have hsq_eq : (fun s : ℝ => -‖u - (s / σ) • v‖ ^ 2 / 2) =
            fun s => (-‖u‖ ^ 2 / 2) + (inner ℝ u v / σ) * s - (1 / (2 * σ ^ 2)) * s ^ 2 := by
          ext s
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, inner_smul_right, sq_abs]
          field_simp [hσ.ne']; ring
        rw [hsq_eq]
        have hd1 : HasDerivAt (fun s : ℝ => (-‖u‖ ^ 2 / 2) + (inner ℝ u v / σ) * s)
            (inner ℝ u v / σ) t := by
          simpa using ((hasDerivAt_id t).const_mul (inner ℝ u v / σ)).const_add (-‖u‖ ^ 2 / 2)
        have hd2 : HasDerivAt (fun s : ℝ => (1 / (2 * σ ^ 2)) * s ^ 2) (t / σ ^ 2) t := by
          exact ((hasDerivAt_pow 2 t).const_mul (1 / (2 * σ ^ 2))).congr_deriv (by field_simp [hσ.ne']; ring)
        refine (hd1.sub hd2).congr_deriv ?_
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv]
        simp; ring
      have hpdf : HasDerivAt (fun s : ℝ => gaussPDF n (u - (s / σ) • v))
          ((inner ℝ (u - (t / σ) • v) v / σ) * gaussPDF n (u - (t / σ) • v)) t := by
        have heq : (fun s : ℝ => gaussPDF n (u - (s / σ) • v)) =
            fun s => c * Real.exp (-‖u - (s / σ) • v‖ ^ 2 / 2) := by
          ext s; exact gaussPDF_eq_exp n _
        rw [heq]
        refine (harg.exp.const_mul c).congr_deriv ?_
        rw [gaussPDF_eq_exp]; ring
      exact hpdf.smul_const (h (z + σ • u))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hσ) hF_meas hF_int hF'_meas
    (Filter.Eventually.of_forall fun u t ht => hdom_bd t ht u) hbound_int hF_diff
  refine hmain.2.congr_deriv ?_
  dsimp only [F']
  simp only [zero_div, zero_smul, sub_zero]
  rw [← integral_smul]
  congr 1; ext w
  rw [smul_smul]
  congr 1; ring

/-- Integrability of `w ↦ (⟪w, v⟫ * gaussPDF n w) • h (z + σ • w)` for Lipschitz `h`. -/
lemma integrable_inner_gaussPDF_smul_of_lip {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : NNReal} {h : Eucl n → Y} (hh : LipschitzWith K h) (σ : ℝ) (z v : Eucl n) :
    Integrable (fun w : Eucl n => (inner ℝ w v * gaussPDF n w) • h (z + σ • w)) := by
  have hcont : Continuous (fun w : Eucl n => (inner ℝ w v * gaussPDF n w) • h (z + σ • w)) :=
    ((continuous_id.inner continuous_const).mul (gaussPDF_continuous n)).smul
      (hh.continuous.comp (continuous_const.add (continuous_id.const_smul σ)))
  have hdom : Integrable (fun w : Eucl n =>
      (‖v‖ * ‖h z‖) * (‖w‖ * gaussPDF n w) +
      (‖v‖ * (K : ℝ) * |σ|) * (‖w‖ ^ 2 * gaussPDF n w)) :=
    ((integrable_norm_mul_gaussPDF n).const_mul _).add
      ((integrable_norm_sq_mul_gaussPDF n).const_mul _)
  refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPDF_pos n w)]
  have hinner : |inner ℝ w v| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
  have hh_bd : ‖h (z + σ • w)‖ ≤ ‖h z‖ + (K : ℝ) * |σ| * ‖w‖ := by
    have h1 : ‖h (z + σ • w) - h z‖ ≤ (K : ℝ) * |σ| * ‖w‖ := by
      have := hh.dist_le_mul (z + σ • w) z
      simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, mul_assoc] using this
    have h2 : ‖h (z + σ • w)‖ ≤ ‖h z‖ + ‖h (z + σ • w) - h z‖ := by
      simpa [add_comm] using norm_add_le (h (z + σ • w) - h z) (h z)
    linarith
  have hgp := gaussPDF_nonneg n w
  have hnn : 0 ≤ (‖v‖ * ‖h z‖) * (‖w‖ * gaussPDF n w) +
      (‖v‖ * (K : ℝ) * |σ|) * (‖w‖ ^ 2 * gaussPDF n w) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hmul : |inner ℝ w v| * gaussPDF n w * ‖h (z + σ • w)‖ ≤
      (‖w‖ * ‖v‖) * gaussPDF n w * (‖h z‖ + (K : ℝ) * |σ| * ‖w‖) := by
    have := gaussPDF_nonneg n w; gcongr
  linarith

/-- Reflection-centered directional derivative formula (used for the sparse bound):
`D_v G_σ(z) = σ⁻¹ • ∫ w, (⟪w, v⟫ * gaussPDF n w) • (h (z + σ • w) - h (z + σ • (w - ⟪w, v⟫ • v)))`. -/
theorem hasDerivAt_gaussSmooth_line {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {K : NNReal} {h : Eucl n → Y} (hh : LipschitzWith K h)
    {σ : ℝ} (hσ : 0 < σ) (z : Eucl n) {v : Eucl n} (hv : ‖v‖ = 1) :
    HasDerivAt (fun t : ℝ => gaussSmooth σ h (z + t • v))
      (σ⁻¹ • ∫ w : Eucl n, (inner ℝ w v * gaussPDF n w) •
        (h (z + σ • w) - h (z + σ • (w - inner ℝ w v • v)))) 0 := by
  have hsimple := hasDerivAt_gaussSmooth_line_simple hh hσ z hv
  -- The orthogonal-projection term integrates to 0 by Householder reflection across vᗮ!
  have horth_zero : ∫ w : Eucl n, (inner ℝ w v * gaussPDF n w) •
      h (z + σ • (w - inner ℝ w v • v)) = 0 := by
    let g : Eucl n → Y := fun w => inner ℝ w v • h (z + σ • (w - inner ℝ w v • v))
    have hcomp := integral_gaussPDF_comp_isometry (householderReflect hv) g
    have hneg : (fun w : Eucl n => gaussPDF n w • g (householderReflect hv w)) =
        fun w => -(gaussPDF n w • g w) := by
      ext w
      dsimp only [g]
      rw [householderReflect_proj_orth, householderReflect_inner_self, neg_smul, smul_neg]
    rw [hneg, integral_neg] at hcomp
    have hrew : (fun w : Eucl n => (inner ℝ w v * gaussPDF n w) •
        h (z + σ • (w - inner ℝ w v • v))) =
        fun w => gaussPDF n w • g w := by
      ext w; dsimp only [g]; rw [smul_smul]; congr 1; ring
    rw [hrew]
    -- -I = I implies I = 0
    have h2 : (2 : ℝ) • ∫ w : Eucl n, gaussPDF n w • g w = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hcomp.symm
    exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)
  have hint_orth : Integrable (fun w : Eucl n =>
      (inner ℝ w v * gaussPDF n w) • h (z + σ • (w - inner ℝ w v • v))) := by
    have hcont : Continuous (fun w : Eucl n =>
        (inner ℝ w v * gaussPDF n w) • h (z + σ • (w - inner ℝ w v • v))) := by
      have hc1 : Continuous (fun w : Eucl n => inner ℝ w v * gaussPDF n w) :=
        (continuous_id.inner continuous_const).mul (gaussPDF_continuous n)
      have hc2 : Continuous (fun w : Eucl n => z + σ • (w - inner ℝ w v • v)) := by fun_prop
      exact hc1.smul (hh.continuous.comp hc2)
    have hdom : Integrable (fun w : Eucl n =>
        (‖h z‖) * (‖w‖ * gaussPDF n w) +
        ((K : ℝ) * σ) * (‖w‖ ^ 2 * gaussPDF n w)) :=
      ((integrable_norm_mul_gaussPDF n).const_mul _).add
        ((integrable_norm_sq_mul_gaussPDF n).const_mul _)
    refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPDF_pos n w)]
    have hinner : |inner ℝ w v| ≤ ‖w‖ := by
      calc |inner ℝ w v| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
        _ = ‖w‖ := by rw [hv, mul_one]
    have hproj_norm : ‖w - inner ℝ w v • v‖ ≤ ‖w‖ := by
      have hsq : ‖w - inner ℝ w v • v‖ ^ 2 = ‖w‖ ^ 2 - (inner ℝ w v) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, inner_smul_right, sq_abs]
        ring
      have : ‖w - inner ℝ w v • v‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ w v)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    have hh_bd : ‖h (z + σ • (w - inner ℝ w v • v))‖ ≤ ‖h z‖ + (K : ℝ) * σ * ‖w‖ := by
      have h1 : ‖h (z + σ • (w - inner ℝ w v • v)) - h z‖ ≤ (K : ℝ) * σ * ‖w‖ := by
        have := hh.dist_le_mul (z + σ • (w - inner ℝ w v • v)) z
        simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ.le] at this
        exact le_trans this (by rw [← mul_assoc]; gcongr)
      have h2 : ‖h (z + σ • (w - inner ℝ w v • v))‖ ≤
          ‖h z‖ + ‖h (z + σ • (w - inner ℝ w v • v)) - h z‖ := by
        simpa [add_comm] using norm_add_le (h (z + σ • (w - inner ℝ w v • v)) - h z) (h z)
      linarith
    have hgp := gaussPDF_nonneg n w
    rw [Real.norm_of_nonneg (by positivity)]
    have hmul : |inner ℝ w v| * gaussPDF n w * ‖h (z + σ • (w - inner ℝ w v • v))‖ ≤
        ‖w‖ * gaussPDF n w * (‖h z‖ + (K : ℝ) * σ * ‖w‖) := by gcongr
    linarith
  refine hsimple.congr_deriv ?_
  congr 1
  have hsub : (fun w : Eucl n => (inner ℝ w v * gaussPDF n w) •
      (h (z + σ • w) - h (z + σ • (w - inner ℝ w v • v)))) =
      fun w => (inner ℝ w v * gaussPDF n w) • h (z + σ • w) -
        (inner ℝ w v * gaussPDF n w) • h (z + σ • (w - inner ℝ w v • v)) := by
    ext w; rw [smul_sub]
  rw [hsub, integral_sub (integrable_inner_gaussPDF_smul_of_lip hh σ z v) hint_orth,
    horth_zero, sub_zero]

end EuclideanLattice

end ModuleGaussianDeriv

/-! ==== Module 8/18: EuclideanLattice/RandomRound.lean ==== -/
section ModuleRandomRound
namespace EuclideanLattice

open MeasureTheory Real

/-- Coordinatewise smoothing map `η(x)_i = eta (x i)`. -/
def etaVec {n : ℕ} (x : Eucl n) : Eucl n :=
  WithLp.toLp 2 fun i => eta (x i)

@[simp]
lemma etaVec_apply {n : ℕ} (x : Eucl n) (i : Fin n) : etaVec x i = eta (x i) := rfl

lemma etaVec_eq_self_of_mem_intLattice {n : ℕ} {x : Eucl n} (hx : x ∈ intLattice n) :
    etaVec x = x := by
  ext i
  rcases hx i with ⟨k, hk⟩
  simp [etaVec, hk, eta_int]

lemma etaVec_lipschitz (n : ℕ) : LipschitzWith ⟨Real.pi, Real.pi_pos.le⟩ (etaVec (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm]
  have hsq : ‖etaVec x - etaVec y‖ ^ 2 ≤ (Real.pi * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    simp only [PiLp.sub_apply, Real.norm_eq_abs, etaVec_apply]
    have h := eta_lipschitz (x i) (y i)
    calc |eta (x i) - eta (y i)| ^ 2
        ≤ (Real.pi * |x i - y i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = Real.pi ^ 2 * |x i - y i| ^ 2 := mul_pow _ _ _
  have hnn : 0 ≤ Real.pi * ‖x - y‖ := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Coordinatewise Euclidean distance to the nearest integer: `|x - round x|`. -/
def distInt1D (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt1D_nonneg (x : ℝ) : 0 ≤ distInt1D x := abs_nonneg _

lemma distInt1D_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt1D x ≤ |x - (k : ℝ)| := by
  unfold distInt1D
  have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  by_cases hge : |x - (k : ℝ)| ≥ 1 / 2
  · linarith
  · push Not at hge
    have hlt := abs_lt.mp hge
    have hfl : round x = k := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> linarith
    rw [hfl]

lemma distInt1D_lipschitz (x y : ℝ) : |distInt1D x - distInt1D y| ≤ |x - y| := by
  have h1 : distInt1D x ≤ distInt1D y + |x - y| := by
    calc distInt1D x ≤ |x - (round y : ℝ)| := distInt1D_le_abs_sub_int x (round y)
      _ = |(x - y) + (y - (round y : ℝ))| := by ring_nf
      _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _
      _ = distInt1D y + |x - y| := by unfold distInt1D; ring
  have h2 : distInt1D y ≤ distInt1D x + |x - y| := by
    calc distInt1D y ≤ |y - (round x : ℝ)| := distInt1D_le_abs_sub_int y (round x)
      _ = |(y - x) + (x - (round x : ℝ))| := by ring_nf
      _ ≤ |y - x| + |x - (round x : ℝ)| := abs_add_le _ _
      _ = distInt1D x + |x - y| := by unfold distInt1D; rw [abs_sub_comm y x]; ring
  rw [abs_le]; constructor <;> linarith

lemma distInt1D_eq_zero_of_int (k : ℤ) : distInt1D (k : ℝ) = 0 := by
  unfold distInt1D
  simp [round_intCast]

/-- Euclidean distance from `x` to the integer lattice `ℤ^n`. -/
def distLattice (n : ℕ) (x : Eucl n) : ℝ :=
  Real.sqrt (∑ i : Fin n, (distInt1D (x i)) ^ 2)

lemma distLattice_nonneg (n : ℕ) (x : Eucl n) : 0 ≤ distLattice n x :=
  Real.sqrt_nonneg _

lemma distLattice_eq_zero_of_mem {n : ℕ} {x : Eucl n} (hx : x ∈ intLattice n) :
    distLattice n x = 0 := by
  unfold distLattice
  have hsum : ∑ i : Fin n, (distInt1D (x i)) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rcases hx i with ⟨k, hk⟩
    simp [hk, distInt1D_eq_zero_of_int]
  simp [hsum]

lemma distLattice_lipschitz (n : ℕ) : LipschitzWith 1 (distLattice n) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs]
  -- Triangle inequality in EuclideanSpace: ‖d_x‖ ≤ ‖d_y‖ + ‖d_x - d_y‖ ≤ ‖d_y‖ + ‖x - y‖
  let dx : Eucl n := WithLp.toLp 2 fun i => distInt1D (x i)
  let dy : Eucl n := WithLp.toLp 2 fun i => distInt1D (y i)
  have hnx : ‖dx‖ = distLattice n x := by
    unfold distLattice
    rw [EuclideanSpace.norm_eq]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp [dx, Real.norm_eq_abs]
  have hny : ‖dy‖ = distLattice n y := by
    unfold distLattice
    rw [EuclideanSpace.norm_eq]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp [dy, Real.norm_eq_abs]
  have hdiff : ‖dx - dy‖ ≤ ‖x - y‖ := by
    have hsq : ‖dx - dy‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_le_sum; intro i _
      simp only [PiLp.sub_apply, Real.norm_eq_abs, dx, dy]
      exact pow_le_pow_left₀ (abs_nonneg _) (distInt1D_lipschitz (x i) (y i)) 2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc |distLattice n x - distLattice n y|
      = |‖dx‖ - ‖dy‖| := by rw [hnx, hny]
    _ ≤ ‖dx - dy‖ := abs_norm_sub_norm_le dx dy
    _ ≤ ‖x - y‖ := hdiff

/-- Active coordinates of `x`: indices `i` where `0 < smoothP (Int.fract (x i)) < 1`. -/
def activeCoords {n : ℕ} (x : Eucl n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    0 < smoothP (Int.fract (x i)) ∧ smoothP (Int.fract (x i)) < 1

/-- Key geometric bound: `#(activeCoords x) ≤ 16 * (distLattice n x)^2`. -/
lemma activeCoords_card_le {n : ℕ} (x : Eucl n) :
    ((activeCoords x).card : ℝ) ≤ 16 * (distLattice n x) ^ 2 := by
  have hsq : (distLattice n x) ^ 2 = ∑ i : Fin n, (distInt1D (x i)) ^ 2 := by
    unfold distLattice
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hsq, Finset.mul_sum]
  have hcard : ((activeCoords x).card : ℝ) =
      ∑ i : Fin n, if 0 < smoothP (Int.fract (x i)) ∧ smoothP (Int.fract (x i)) < 1 then (1 : ℝ) else 0 := by
    simp [activeCoords]
  rw [hcard]
  apply Finset.sum_le_sum; intro i _
  by_cases hi : 0 < smoothP (Int.fract (x i)) ∧ smoothP (Int.fract (x i)) < 1
  · simp only [hi, and_self, ↓reduceIte]
    have hq := active_coord_sq_dist_ge (x := x i) hi.1 hi.2 (round (x i))
    unfold distInt1D
    rw [sq_abs]
    linarith
  · simp only [hi, ↓reduceIte]
    positivity

/-- The lattice vertex `q(z, b)` with coordinate `⌊z_i⌋ + 1_{b_i = true}`. -/
def roundPt {n : ℕ} (z : Eucl n) (b : Fin n → Bool) : Eucl n :=
  WithLp.toLp 2 fun i => (⌊z i⌋ : ℝ) + if b i then 1 else 0

lemma roundPt_mem_intLattice {n : ℕ} (z : Eucl n) (b : Fin n → Bool) :
    roundPt z b ∈ intLattice n := by
  intro i
  by_cases hb : b i
  · exact ⟨⌊z i⌋ + 1, by simp [roundPt, hb]⟩
  · exact ⟨⌊z i⌋, by simp [roundPt, hb]⟩

lemma roundPt_dist_sq_eq_hamming {n : ℕ} (z : Eucl n) (b c : Fin n → Bool) :
    ‖roundPt z b - roundPt z c‖ ^ 2 = (LocalEstimate.hammingDist b c : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold LocalEstimate.hammingDist
  have hterm : ∀ i : Fin n, ‖(roundPt z b - roundPt z c) i‖ ^ 2 = if b i ≠ c i then (1 : ℝ) else 0 := by
    intro i
    simp only [PiLp.sub_apply, Real.norm_eq_abs, roundPt]
    cases hb : b i <;> cases hc : c i <;> simp
  simp_rw [hterm]
  simp only [ne_eq, ite_not, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Random rounding expectation `Φ(z) = E_U[f(q_U(z))]`, written as a finite Bernoulli sum. -/
def Phi {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Eucl n → Y) (z : Eucl n) : Y :=
  ∑ b : Fin n → Bool,
    LocalEstimate.bernWeight (fun i => Int.fract (z i)) b • f (roundPt z b)

/-- The smoothed lattice extension `P(x) = Φ(η(x))`. -/
def extP {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Eucl n → Y) (x : Eucl n) : Y :=
  Phi f (etaVec x)

lemma Phi_eq_self_of_mem_intLattice {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Eucl n → Y) {z : Eucl n} (hz : z ∈ intLattice n) :
    Phi f z = f z := by
  unfold Phi
  have hfract : ∀ i : Fin n, Int.fract (z i) = 0 := by
    intro i; rcases hz i with ⟨k, hk⟩; simp [hk]
  have hweight : ∀ b : Fin n → Bool,
      LocalEstimate.bernWeight (fun i => Int.fract (z i)) b = if b = fun _ => false then 1 else 0 := by
    intro b
    unfold LocalEstimate.bernWeight
    by_cases hb : b = fun _ => false
    · subst hb; simp [hfract]
    · simp only [hb, ↓reduceIte]
      have ⟨i, hi⟩ : ∃ i, b i = true := by
        by_contra h; push Not at h
        exact hb (funext fun i => Bool.eq_false_iff.mpr (h i))
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hfract])
  simp_rw [hweight]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [↓reduceIte, one_smul]
    congr 1; ext i; rcases hz i with ⟨k, hk⟩; simp [roundPt, hk]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma extP_eq_self_of_mem_intLattice {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Eucl n → Y) {x : Eucl n} (hx : x ∈ intLattice n) :
    extP f x = f x := by
  unfold extP
  rw [etaVec_eq_self_of_mem_intLattice hx, Phi_eq_self_of_mem_intLattice f hx]

/-- One-coordinate Lipschitzness of `Phi`: changing only coordinate `i` changes `Phi` by at most `|t - s|`. -/
lemma Phi_coord_lipschitz {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    (z : Eucl n) (i : Fin n) (s t : ℝ) :
    ‖Phi f (WithLp.toLp 2 (Function.update z.ofLp i t)) -
     Phi f (WithLp.toLp 2 (Function.update z.ofLp i s))‖ ≤ |t - s| := by
  -- Helper: within a single unit interval [k, k+1), Phi in coordinate i is affine with slope ≤ 1.
  have hcell : ∀ (k : ℤ) (a b : ℝ), (k : ℝ) ≤ a → a ≤ (k : ℝ) + 1 →
      (k : ℝ) ≤ b → b ≤ (k : ℝ) + 1 →
      ‖Phi f (WithLp.toLp 2 (Function.update z.ofLp i b)) -
       Phi f (WithLp.toLp 2 (Function.update z.ofLp i a))‖ ≤ |b - a| := by
    intro k a b ha0 ha1 hb0 hb1
    -- Define the affine interpolation on [k, k+1] using the fixed floor k
    let p_of : ℝ → (Fin n → ℝ) := fun r => Function.update (fun j => Int.fract (z j)) i (r - k)
    let q_of : (Fin n → Bool) → Eucl n := fun bit =>
      WithLp.toLp 2 fun j =>
        if j = i then (k : ℝ) + (if bit j then 1 else 0)
        else (⌊z j⌋ : ℝ) + (if bit j then 1 else 0)
    let A : ℝ → Y := fun r => ∑ bit : Fin n → Bool, LocalEstimate.bernWeight (p_of r) bit • f (q_of bit)
    -- Show A r = Phi f (update z i r) for ALL r ∈ [k, k+1]!
    have hA_eq : ∀ r : ℝ, (k : ℝ) ≤ r → r ≤ (k : ℝ) + 1 →
        A r = Phi f (WithLp.toLp 2 (Function.update z.ofLp i r)) := by
      intro r hr0 hr1
      by_cases hr_lt : r < (k : ℝ) + 1
      · have hfl : ⌊r⌋ = k := Int.floor_eq_iff.mpr ⟨hr0, hr_lt⟩
        have hfr : Int.fract r = r - k := by unfold Int.fract; rw [hfl]
        unfold A Phi
        apply Finset.sum_congr rfl; intro bit _
        have hp : p_of r = fun j => Int.fract ((WithLp.toLp 2 (Function.update z.ofLp i r)) j) := by
          ext j; by_cases hji : j = i <;> simp [p_of, hji, hfr]
        have hq : q_of bit = roundPt (WithLp.toLp 2 (Function.update z.ofLp i r)) bit := by
          ext j; by_cases hji : j = i <;> simp [q_of, roundPt, hji, hfl]
        rw [hp, hq]
      · have hr_eq : r = (k : ℝ) + 1 := le_antisymm hr1 (not_lt.mp hr_lt)
        subst hr_eq
        have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by exact_mod_cast Int.floor_intCast (k + 1)
        have hfr : Int.fract ((k : ℝ) + 1) = 0 := by exact_mod_cast Int.fract_intCast (k + 1)
        -- Both sides sum over bit with bit i = true (for A) vs bit i = false (for Phi)
        let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun bit => Function.update bit i (!bit i)
            invFun := fun bit => Function.update bit i (!bit i)
            left_inv := fun bit => by ext j; by_cases h : j = i <;> simp [h]
            right_inv := fun bit => by ext j; by_cases h : j = i <;> simp [h] }
        unfold A Phi
        rw [← Equiv.sum_comp flip]
        apply Finset.sum_congr rfl; intro bit _
        by_cases hbi : bit i = true
        · have hw1 : LocalEstimate.bernWeight (p_of ((k : ℝ) + 1)) (flip bit) = 0 := by
            unfold LocalEstimate.bernWeight
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [flip, p_of, hbi])
          have hw2 : LocalEstimate.bernWeight
              (fun j => Int.fract ((WithLp.toLp 2 (Function.update z.ofLp i ((k : ℝ) + 1))) j)) bit = 0 := by
            unfold LocalEstimate.bernWeight
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hbi, hfr])
          rw [hw1, hw2, zero_smul, zero_smul]
        · have hbi_f : bit i = false := Bool.eq_false_iff.mpr hbi
          have hw : LocalEstimate.bernWeight (p_of ((k : ℝ) + 1)) (flip bit) =
              LocalEstimate.bernWeight
                (fun j => Int.fract ((WithLp.toLp 2 (Function.update z.ofLp i ((k : ℝ) + 1))) j)) bit := by
            unfold LocalEstimate.bernWeight
            apply Finset.prod_congr rfl; intro j _
            by_cases hji : j = i
            · subst hji; simp [flip, p_of, hbi_f, hfr]
            · simp [flip, p_of, hji]
          have hq : q_of (flip bit) = roundPt (WithLp.toLp 2 (Function.update z.ofLp i ((k : ℝ) + 1))) bit := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [flip, q_of, roundPt, hbi_f, hfl]
            · simp [flip, q_of, roundPt, hji]
          rw [hw, hq]
    rw [← hA_eq b hb0 hb1, ← hA_eq a ha0 ha1]
    -- A b - A a = (b - a) • ∑_{bit : bit i = true} w_rest(bit) • (f (q_of bit) - f (q_of (update bit i false)))
    have hdiff_eq : A b - A a =
        (b - a) • ∑ bit ∈ Finset.univ.filter (fun bit : Fin n → Bool => bit i = true),
          (∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) •
          (f (q_of bit) - f (q_of (Function.update bit i false))) := by
      let S_true := Finset.univ.filter (fun bit : Fin n → Bool => bit i = true)
      have hterm : ∀ bit : Fin n → Bool,
          (LocalEstimate.bernWeight (p_of b) bit - LocalEstimate.bernWeight (p_of a) bit) • f (q_of bit) =
          (if bit i then b - a else -(b - a)) •
          ((∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) • f (q_of bit)) := by
        intro bit
        unfold LocalEstimate.bernWeight
        rw [← Finset.mul_prod_erase Finset.univ (fun j => if bit j then p_of b j else 1 - p_of b j) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => if bit j then p_of a j else 1 - p_of a j) (Finset.mem_univ i)]
        have hp_eq : ∀ r : ℝ, ∏ j ∈ Finset.univ.erase i, (if bit j then p_of r j else 1 - p_of r j) =
            ∏ j ∈ Finset.univ.erase i, (if bit j then Int.fract (z j) else 1 - Int.fract (z j)) := by
          intro r; apply Finset.prod_congr rfl; intro j hj
          simp [p_of, Finset.ne_of_mem_erase hj]
        rw [hp_eq b, hp_eq a, smul_smul]
        congr 1
        by_cases hbi : bit i <;> simp [p_of, hbi] <;> ring
      unfold A
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_smul, hterm]
      rw [Finset.smul_sum]
      -- Pair each bit with bit i = true with Function.update bit i false
      have hsplit : ∑ bit : Fin n → Bool,
          (if bit i then b - a else -(b - a)) •
            ((∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) • f (q_of bit)) =
          ∑ bit ∈ S_true, (b - a) •
            ((∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) •
              (f (q_of bit) - f (q_of (Function.update bit i false)))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun bit : Fin n → Bool => bit i = true)]
        have hfalse : ∑ bit ∈ Finset.univ.filter (fun bit : Fin n → Bool => ¬bit i = true),
            (if bit i then b - a else -(b - a)) •
              ((∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) • f (q_of bit)) =
            ∑ bit ∈ S_true, (-(b - a)) •
              ((∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) •
                f (q_of (Function.update bit i false))) := by
          apply Finset.sum_nbij (fun bit => Function.update bit i true)
          · intro bit _; simp [S_true]
          · intro x hx y hy hxy
            have hxf : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
            have hyf : y i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hy).2
            ext j; by_cases hji : j = i
            · subst hji; rw [hxf, hyf]
            · have := congr_fun hxy j; simpa [hji] using this
          · intro y hy
            refine ⟨Function.update y i false, by simp, ?_⟩
            ext j; by_cases hji : j = i
            · subst hji; simp [(Finset.mem_filter.mp hy).2]
            · simp [hji]
          · intro bit hbit
            have hbi : bit i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hbit).2
            have hupd : Function.update (Function.update bit i true) i false = bit := by
              ext j; by_cases hji : j = i
              · subst hji; simp [hbi]
              · simp [hji]
            rw [hupd]
            have hp : ∏ j ∈ Finset.univ.erase i,
                (if Function.update bit i true j then Int.fract (z j) else 1 - Int.fract (z j)) =
                ∏ j ∈ Finset.univ.erase i,
                (if bit j then Int.fract (z j) else 1 - Int.fract (z j)) := by
              apply Finset.prod_congr rfl; intro j hj
              simp [Finset.ne_of_mem_erase hj]
            rw [hp, hbi]; simp
        rw [hfalse, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro bit hbit
        have hbi : bit i = true := (Finset.mem_filter.mp hbit).2
        simp only [hbi, ↓reduceIte, smul_add, smul_neg, sub_eq_add_neg, neg_smul]
      exact hsplit
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs]
    have hnorm_sum : ‖∑ bit ∈ Finset.univ.filter (fun bit : Fin n → Bool => bit i = true),
        (∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) •
        (f (q_of bit) - f (q_of (Function.update bit i false)))‖ ≤ 1 := by
      calc ‖∑ bit ∈ Finset.univ.filter (fun bit : Fin n → Bool => bit i = true), _‖
          ≤ ∑ bit ∈ Finset.univ.filter (fun bit : Fin n → Bool => bit i = true),
              ‖(∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) •
                (f (q_of bit) - f (q_of (Function.update bit i false)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ bit ∈ Finset.univ.filter (fun bit : Fin n → Bool => bit i = true),
              (∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j)) := by
            apply Finset.sum_le_sum; intro bit hbit
            have hw_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, if bit j then Int.fract (z j) else 1 - Int.fract (z j) := by
              apply Finset.prod_nonneg; intro j _
              by_cases hbj : bit j <;> simp [hbj, Int.fract_nonneg, (Int.fract_lt_one _).le]
            rw [norm_smul, Real.norm_of_nonneg hw_nn]
            have hq1 : q_of bit ∈ intLattice n := by
              intro j
              by_cases hji : j = i
              · subst hji; by_cases hbj : bit j
                · exact ⟨k + 1, by simp [q_of, hbj]⟩
                · exact ⟨k, by simp [q_of, hbj]⟩
              · by_cases hbj : bit j
                · exact ⟨⌊z j⌋ + 1, by simp [q_of, hji, hbj]⟩
                · exact ⟨⌊z j⌋, by simp [q_of, hji, hbj]⟩
            have hq2 : q_of (Function.update bit i false) ∈ intLattice n := by
              intro j; by_cases hji : j = i
              · exact ⟨k, by simp [q_of, hji]⟩
              · by_cases hbj : bit j
                · exact ⟨⌊z j⌋ + 1, by simp [q_of, hji, hbj]⟩
                · exact ⟨⌊z j⌋, by simp [q_of, hji, hbj]⟩
            have hdist1 : ‖q_of bit - q_of (Function.update bit i false)‖ = 1 := by
              have hsq : ‖q_of bit - q_of (Function.update bit i false)‖ ^ 2 = 1 := by
                rw [EuclideanSpace.norm_sq_eq]
                have hpt : ∀ j : Fin n, ‖(q_of bit - q_of (Function.update bit i false)) j‖ ^ 2 =
                    if j = i then 1 else 0 := by
                  intro j
                  by_cases hji : j = i
                  · subst hji; simp [q_of, (Finset.mem_filter.mp hbit).2]
                  · simp [q_of, hji]
                simp_rw [hpt]; simp
              nlinarith [norm_nonneg (q_of bit - q_of (Function.update bit i false))]
            have hfl : ‖f (q_of bit) - f (q_of (Function.update bit i false))‖ ≤ 1 := by
              have := hf.dist_le_mul (q_of bit) hq1 (q_of (Function.update bit i false)) hq2
              simpa [dist_eq_norm, hdist1] using this
            nlinarith
        _ = 1 := by
            -- Sum of weights over bit i = true equals E[1_{b_i = true}] with p_i = 1
            have hsum1 := LocalEstimate.bernWeight_sum_eq_one
              (Function.update (fun j => Int.fract (z j)) i 1)
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun bit : Fin n → Bool => bit i = true)] at hsum1
            have hf0 : ∑ bit ∈ Finset.univ.filter (fun bit : Fin n → Bool => ¬bit i = true),
                LocalEstimate.bernWeight (Function.update (fun j => Int.fract (z j)) i 1) bit = 0 := by
              apply Finset.sum_eq_zero; intro bit hbit
              unfold LocalEstimate.bernWeight
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (by simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hbit).2])
            rw [hf0, add_zero] at hsum1
            convert hsum1 using 1
            apply Finset.sum_congr rfl; intro bit hbit
            unfold LocalEstimate.bernWeight
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [(Finset.mem_filter.mp hbit).2, ↓reduceIte, Function.update_self, one_mul]
            apply Finset.prod_congr rfl; intro j hj
            simp [Finset.ne_of_mem_erase hj]
    calc |b - a| * ‖∑ bit ∈ _, _‖ ≤ |b - a| * 1 :=
        mul_le_mul_of_nonneg_left hnorm_sum (abs_nonneg _)
      _ = |b - a| := mul_one _
  -- Induction on ⌊b⌋ - ⌊a⌋ for a ≤ b
  have hle : ∀ a b : ℝ, a ≤ b →
      ‖Phi f (WithLp.toLp 2 (Function.update z.ofLp i b)) -
       Phi f (WithLp.toLp 2 (Function.update z.ofLp i a))‖ ≤ b - a := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ x y : ℝ, x ≤ y → ⌊y⌋ - ⌊x⌋ = (d : ℤ) →
        ‖Phi f (WithLp.toLp 2 (Function.update z.ofLp i y)) -
         Phi f (WithLp.toLp 2 (Function.update z.ofLp i x))‖ ≤ y - x := by
      intro d
      induction d with
      | zero =>
        intro x y hxy hd
        have hfl_eq : ⌊x⌋ = ⌊y⌋ := by omega
        have hx0 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
        have hx1 : x ≤ (⌊x⌋ : ℝ) + 1 := (Int.lt_floor_add_one x).le
        have hy0 : (⌊x⌋ : ℝ) ≤ y := by linarith
        have hy1 : y ≤ (⌊x⌋ : ℝ) + 1 := by rw [hfl_eq]; exact (Int.lt_floor_add_one y).le
        simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using hcell ⌊x⌋ x y hx0 hx1 hy0 hy1
      | succ d ih =>
        intro x y hxy hd
        let mid : ℝ := (⌊x⌋ : ℝ) + 1
        have hxm : x ≤ mid := (Int.lt_floor_add_one x).le
        have hmy : mid ≤ y := by
          have : ⌊x⌋ + 1 ≤ ⌊y⌋ := by omega
          have h1 : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast this
          have h2 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
          push_cast at h1; linarith
        have h1 : ‖Phi f (WithLp.toLp 2 (Function.update z.ofLp i mid)) -
            Phi f (WithLp.toLp 2 (Function.update z.ofLp i x))‖ ≤ mid - x := by
          simpa [abs_of_nonneg (sub_nonneg.mpr hxm)] using
            hcell ⌊x⌋ x mid (Int.floor_le x) (Int.lt_floor_add_one x).le (by linarith) (le_refl _)
        have hfl_mid : ⌊mid⌋ = ⌊x⌋ + 1 := by
          dsimp only [mid]; exact_mod_cast Int.floor_intCast (⌊x⌋ + 1)
        have h2 : ‖Phi f (WithLp.toLp 2 (Function.update z.ofLp i y)) -
            Phi f (WithLp.toLp 2 (Function.update z.ofLp i mid))‖ ≤ y - mid :=
          ih mid y hmy (by omega)
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (Phi f (WithLp.toLp 2 (Function.update z.ofLp i y)))
          (Phi f (WithLp.toLp 2 (Function.update z.ofLp i mid)))
          (Phi f (WithLp.toLp 2 (Function.update z.ofLp i x)))
        linarith
    have hfl_le : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
    exact hstep (⌊b⌋ - ⌊a⌋).toNat a b hab (Int.toNat_of_nonneg (by omega)).symm
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hle s t hst
  · rw [norm_sub_rev, abs_sub_comm]
    simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using hle t s hts

/-- Global `√n`-Lipschitzness of `Phi f`. -/
theorem Phi_lipschitz {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n)) :
    LipschitzWith ⟨Real.sqrt (n : ℝ), Real.sqrt_nonneg _⟩ (Phi f) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  simp only [dist_eq_norm]
  have hl1 : ‖Phi f z - Phi f w‖ ≤ ∑ i : Fin n, |z i - w i| := by
    let path : ℕ → Eucl n := fun k =>
      WithLp.toLp 2 fun i => if i.val < k then z i else w i
    have h0 : path 0 = w := by ext i; simp [path]
    have hn : path n = z := by ext i; simp [path, i.isLt]
    have hstep : ∀ k : ℕ, (hk : k < n) →
        ‖Phi f (path (k + 1)) - Phi f (path k)‖ ≤ |z ⟨k, hk⟩ - w ⟨k, hk⟩| := by
      intro k hk
      have heq1 : path (k + 1) = WithLp.toLp 2 (Function.update (path k).ofLp ⟨k, hk⟩ (z ⟨k, hk⟩)) := by
        ext i; by_cases h : i = ⟨k, hk⟩
        · subst h; simp [path]
        · have : i.val ≠ k := fun heq => h (Fin.ext heq)
          simp [path, h, le_iff_lt_or_eq, this]
      have heq2 : path k = WithLp.toLp 2 (Function.update (path k).ofLp ⟨k, hk⟩ (w ⟨k, hk⟩)) := by
        ext i; by_cases h : i = ⟨k, hk⟩
        · subst h; simp [path]
        · simp [path, h]
      have h := Phi_coord_lipschitz hf (path k) ⟨k, hk⟩ (w ⟨k, hk⟩) (z ⟨k, hk⟩)
      rwa [← heq1, ← heq2] at h
    have htel : ∀ m : ℕ, m ≤ n →
        ‖Phi f (path m) - Phi f (path 0)‖ ≤ ∑ i : Fin n, if i.val < m then |z i - w i| else 0 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hlt : m < n := Nat.lt_of_succ_le hm
        have h1 := ih hlt.le
        have h2 := hstep m hlt
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (Phi f (path (m + 1))) (Phi f (path m)) (Phi f (path 0))
        have hsum : ∑ i : Fin n, (if i.val < m + 1 then |z i - w i| else 0) =
            (∑ i : Fin n, if i.val < m then |z i - w i| else 0) + |z ⟨m, hlt⟩ - w ⟨m, hlt⟩| := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨m, hlt⟩)]
          rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n => if i.val < m then |z i - w i| else 0)
            (Finset.mem_univ ⟨m, hlt⟩)]
          have hrest : ∑ i ∈ Finset.univ.erase ⟨m, hlt⟩, (if i.val < m + 1 then |z i - w i| else 0) =
              ∑ i ∈ Finset.univ.erase ⟨m, hlt⟩, (if i.val < m then |z i - w i| else 0) := by
            apply Finset.sum_congr rfl; intro i hi
            have hne : i.val ≠ m := fun heq => Finset.ne_of_mem_erase hi (Fin.ext heq)
            simp [le_iff_lt_or_eq, hne]
          rw [hrest]; simp only [Nat.lt_add_one, ↓reduceIte, lt_self_iff_false]; ring
        linarith
    have := htel n (le_refl n)
    rw [hn, h0] at this
    simpa [Fin.isLt] using this
  have hcs : ∑ i : Fin n, |z i - w i| ≤ Real.sqrt (n : ℝ) * ‖z - w‖ := by
    have hsq : (∑ i : Fin n, |z i - w i|) ^ 2 ≤ (n : ℝ) * ‖z - w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (∑ i : Fin n, |z i - w i|) = ∑ i : Fin n, 1 * |z i - w i| := by simp
      rw [h1]
      calc (∑ i : Fin n, 1 * |z i - w i|) ^ 2
          ≤ (∑ _ : Fin n, (1 : ℝ) ^ 2) * (∑ i : Fin n, |z i - w i| ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (n : ℝ) * ∑ i : Fin n, ‖(z - w) i‖ ^ 2 := by simp [Real.norm_eq_abs]
    have hsq2 : (Real.sqrt (n : ℝ) * ‖z - w‖) ^ 2 = (n : ℝ) * ‖z - w‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp (hsq.trans_eq hsq2.symm)
  exact hl1.trans hcs

end EuclideanLattice
end ModuleRandomRound

/-! ==== Module 9/18: EuclideanLattice/SparseContinuity.lean ==== -/
section ModuleSparseContinuity
namespace EuclideanLattice

open MeasureTheory Real

lemma measurable_intFloor_real : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  (show Monotone (fun x : ℝ => (⌊x⌋ : ℝ)) from fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)).measurable

/-- The unit cube probability measure on `Fin n → ℝ`. -/
def unifCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1)

instance isProbabilityMeasure_Ico :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Ico]

instance isProbabilityMeasure_unifCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (unifCubeMeasure n) := by
  unfold unifCubeMeasure
  infer_instance

/-- The 1D uniform-shift rounding indicator: `true` iff `⌊x + u⌋ = ⌊x⌋ + 1`. -/
def roundBit1D (x u : ℝ) : Bool :=
  decide (1 - Int.fract x ≤ u)

lemma floor_add_eq_of_Ico {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (⌊x + u⌋ : ℝ) = (⌊x⌋ : ℝ) + if roundBit1D x u then 1 else 0 := by
  have hx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases h : 1 - Int.fract x ≤ u
  · have hb : roundBit1D x u = true := by simp [roundBit1D, h]
    have hfl : ⌊x + u⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    simp [hb, hfl]
  · push Not at h
    have hb : roundBit1D x u = false := by simp [roundBit1D, not_le.mpr h]
    have hfl : ⌊x + u⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    simp [hb, hfl]

/-- Measure of the 1D event `{u ∈ [0, 1) | roundBit1D x u = b}` is `p` for `true`, `1 - p` for `false`. -/
lemma unif1D_roundBit_prob (x : ℝ) (b : Bool) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real {u : ℝ | roundBit1D x u = b} =
      if b then Int.fract x else 1 - Int.fract x := by
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hset : {u : ℝ | roundBit1D x u = false} ∩ Set.Ico 0 1 = Set.Ico 0 (1 - Int.fract x) := by
      ext u; simp [roundBit1D, Set.mem_Ico]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, by linarith⟩
    rw [Measure.real, Measure.restrict_apply', hset, Real.volume_Ico]
    · rw [sub_zero, ENNReal.toReal_ofReal (by linarith)]
    · exact measurableSet_Ico
  · simp only [↓reduceIte]
    have hset : {u : ℝ | roundBit1D x u = true} ∩ Set.Ico 0 1 = Set.Ico (1 - Int.fract x) 1 := by
      ext u; simp [roundBit1D, Set.mem_Ico]; intro h1 h2; linarith
    rw [Measure.real, Measure.restrict_apply', hset, Real.volume_Ico]
    · rw [show (1 : ℝ) - (1 - Int.fract x) = Int.fract x by ring, ENNReal.toReal_ofReal hfr0]
    · exact measurableSet_Ico

/-- The vector rounding map `q(z, u)_i = ⌊z_i + u_i⌋`. -/
def roundVec {n : ℕ} (z : Eucl n) (u : Fin n → ℝ) : Eucl n :=
  WithLp.toLp 2 fun i => (⌊z i + u i⌋ : ℝ)

lemma roundVec_mem_intLattice {n : ℕ} (z : Eucl n) (u : Fin n → ℝ) :
    roundVec z u ∈ intLattice n :=
  fun i => ⟨⌊z i + u i⌋, rfl⟩

/-- `Phi f z` equals the integral of `f (roundVec z u)` over the unit cube `[0, 1)^n`. -/
lemma Phi_eq_unifCube_integral {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (f : Eucl n → Y) (z : Eucl n) :
    Phi f z = ∫ u : Fin n → ℝ, f (roundVec z u) ∂unifCubeMeasure n := by
  let S : (Fin n → Bool) → Set (Fin n → ℝ) := fun b =>
    Set.univ.pi fun i => {u : ℝ | roundBit1D (z i) u = b i}
  have hS_meas : ∀ b, MeasurableSet (S b) := fun b =>
    MeasurableSet.univ_pi fun i => by
      cases b i
      · have : {u : ℝ | roundBit1D (z i) u = false} = Set.Iio (1 - Int.fract (z i)) := by
          ext u; simp [roundBit1D]; constructor <;> intro h <;> linarith
        rw [this]; exact measurableSet_Iio
      · have : {u : ℝ | roundBit1D (z i) u = true} = Set.Ici (1 - Int.fract (z i)) := by
          ext u; simp [roundBit1D]
        rw [this]; exact measurableSet_Ici
  have hS_prob : ∀ b, (unifCubeMeasure n).real (S b) =
      LocalEstimate.bernWeight (fun i => Int.fract (z i)) b := by
    intro b
    unfold unifCubeMeasure LocalEstimate.bernWeight
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl; intro i _
    exact unif1D_roundBit_prob (z i) (b i)
  have hpt : ∀ᵐ u ∂unifCubeMeasure n,
      f (roundVec z u) = ∑ b : Fin n → Bool, (S b).indicator (fun _ => f (roundPt z b)) u := by
    have hae : ∀ᵐ u ∂unifCubeMeasure n, ∀ i : Fin n, u i ∈ Set.Ico (0 : ℝ) 1 := by
      rw [MeasureTheory.ae_all_iff]
      intro i
      have hsub : {u : Fin n → ℝ | u i ∉ Set.Ico (0 : ℝ) 1} ⊆
          Set.univ.pi fun j => if j = i then (Set.Ico (0 : ℝ) 1)ᶜ else Set.univ := by
        intro u hu j _; by_cases hji : j = i
        · subst hji; simpa using hu
        · simp [hji]
      refine measure_mono_null hsub ?_
      unfold unifCubeMeasure
      rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp
    filter_upwards [hae] with u hu
    let b₀ : Fin n → Bool := fun i => roundBit1D (z i) (u i)
    rw [Finset.sum_eq_single b₀]
    · have hmem : u ∈ S b₀ := fun i _ => rfl
      rw [Set.indicator_of_mem hmem]
      congr 1; ext i
      exact floor_add_eq_of_Ico (hu i).1 (hu i).2
    · intro b _ hb
      have hnot : u ∉ S b := by
        intro hm
        exact hb (funext fun i => (hm i (Set.mem_univ i)).symm)
      rw [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  rw [integral_congr_ae hpt, integral_finsetSum]
  · unfold Phi
    apply Finset.sum_congr rfl; intro b _
    rw [integral_indicator_const _ (hS_meas b), hS_prob b]
  · intro b _
    exact integrable_indicator_iff (hS_meas b) |>.mpr (integrable_const _)

/-- Integrability of `u ↦ (⌊x + u⌋ - ⌊y + u⌋)^2` on `[0, 1)`. -/
lemma integrable_floor_diff_sq_Ico (x y : ℝ) :
    Integrable (fun u : ℝ => ((⌊x + u⌋ : ℝ) - (⌊y + u⌋ : ℝ)) ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hbd : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      ((⌊x + u⌋ : ℝ) - (⌊y + u⌋ : ℝ)) ^ 2 ≤ (|x - y| + 2) ^ 2 := by
    intro u _
    have h1 : |((⌊x + u⌋ : ℝ) - (⌊y + u⌋ : ℝ))| ≤ |x - y| + 2 := by
      have hx := Int.floor_le (x + u)
      have hx' := Int.lt_floor_add_one (x + u)
      have hy := Int.floor_le (y + u)
      have hy' := Int.lt_floor_add_one (y + u)
      rw [abs_le]; constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hmeas : Measurable (fun u : ℝ => ((⌊x + u⌋ : ℝ) - (⌊y + u⌋ : ℝ)) ^ 2) := by
    have hm1 : Measurable (fun u : ℝ => (⌊x + u⌋ : ℝ)) :=
      (measurable_intFloor_real.comp (measurable_const.add measurable_id))
    have hm2 : Measurable (fun u : ℝ => (⌊y + u⌋ : ℝ)) :=
      (measurable_intFloor_real.comp (measurable_const.add measurable_id))
    exact (hm1.sub hm2).pow_const 2
  refine (integrable_const ((|x - y| + 2) ^ 2)).mono hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hbd u hu

/-- `SharedRounding.shared_rounding_second_moment_le` rewritten over `Ico 0 1`. -/
lemma shared_rounding_Ico_le (x y : ℝ) :
    ∫ u : ℝ, ((⌊x + u⌋ : ℝ) - (⌊y + u⌋ : ℝ)) ^ 2 ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) ≤
      (x - y) ^ 2 + |x - y| := by
  have heq : ∫ u : ℝ, ((⌊x + u⌋ : ℝ) - (⌊y + u⌋ : ℝ)) ^ 2 ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) =
      ∫ u in (0 : ℝ)..1, ((⌊x + u⌋ : ℝ) - (⌊y + u⌋ : ℝ)) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ico_eq_integral_Ioo]
  rw [heq]
  exact SharedRounding.shared_rounding_second_moment_le x y

/-- Key second-moment bound for `Phi` via the shared uniform rounding coupling:
`‖Phi f z - Phi f w‖^2 ≤ ∑ i, ((z i - w i)^2 + |z i - w i|)`. -/
theorem Phi_sub_sq_le {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    (z w : Eucl n) :
    ‖Phi f z - Phi f w‖ ^ 2 ≤ ∑ i : Fin n, ((z i - w i) ^ 2 + |z i - w i|) := by
  rw [Phi_eq_unifCube_integral f z, Phi_eq_unifCube_integral f w]
  have hint_z : Integrable (fun u => f (roundVec z u)) (unifCubeMeasure n) := by
    let S : (Fin n → Bool) → Set (Fin n → ℝ) := fun b =>
      Set.univ.pi fun i => {u : ℝ | roundBit1D (z i) u = b i}
    have hS_meas : ∀ b, MeasurableSet (S b) := fun b =>
      MeasurableSet.univ_pi fun i => by
        cases b i
        · have : {u : ℝ | roundBit1D (z i) u = false} = Set.Iio (1 - Int.fract (z i)) := by
            ext u; simp [roundBit1D]; constructor <;> intro h <;> linarith
          rw [this]; exact measurableSet_Iio
        · have : {u : ℝ | roundBit1D (z i) u = true} = Set.Ici (1 - Int.fract (z i)) := by
            ext u; simp [roundBit1D]
          rw [this]; exact measurableSet_Ici
    have hfin : Integrable (fun u => ∑ b : Fin n → Bool, (S b).indicator (fun _ => f (roundPt z b)) u)
        (unifCubeMeasure n) :=
      integrable_finsetSum _ fun b _ => (integrable_indicator_iff (hS_meas b)).mpr (integrable_const _)
    refine hfin.congr ?_
    have hae : ∀ᵐ u ∂unifCubeMeasure n, ∀ i : Fin n, u i ∈ Set.Ico (0 : ℝ) 1 := by
      rw [MeasureTheory.ae_all_iff]; intro i
      have hsub : {u : Fin n → ℝ | u i ∉ Set.Ico (0 : ℝ) 1} ⊆
          Set.univ.pi fun j => if j = i then (Set.Ico (0 : ℝ) 1)ᶜ else Set.univ := by
        intro u hu j _; by_cases hji : j = i
        · subst hji; simpa using hu
        · simp [hji]
      refine measure_mono_null hsub ?_
      unfold unifCubeMeasure; rw [Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    filter_upwards [hae] with u hu
    let b₀ : Fin n → Bool := fun i => roundBit1D (z i) (u i)
    rw [Finset.sum_eq_single b₀]
    · have hmem : u ∈ S b₀ := fun i _ => rfl
      rw [Set.indicator_of_mem hmem]
      congr 1; ext i; exact (floor_add_eq_of_Ico (hu i).1 (hu i).2).symm
    · intro b _ hb
      rw [Set.indicator_of_notMem (fun hm => hb (funext fun i => (hm i (Set.mem_univ i)).symm))]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have hint_w : Integrable (fun u => f (roundVec w u)) (unifCubeMeasure n) := by
    let S : (Fin n → Bool) → Set (Fin n → ℝ) := fun b =>
      Set.univ.pi fun i => {u : ℝ | roundBit1D (w i) u = b i}
    have hS_meas : ∀ b, MeasurableSet (S b) := fun b =>
      MeasurableSet.univ_pi fun i => by
        cases b i
        · have : {u : ℝ | roundBit1D (w i) u = false} = Set.Iio (1 - Int.fract (w i)) := by
            ext u; simp [roundBit1D]; constructor <;> intro h <;> linarith
          rw [this]; exact measurableSet_Iio
        · have : {u : ℝ | roundBit1D (w i) u = true} = Set.Ici (1 - Int.fract (w i)) := by
            ext u; simp [roundBit1D]
          rw [this]; exact measurableSet_Ici
    have hfin : Integrable (fun u => ∑ b : Fin n → Bool, (S b).indicator (fun _ => f (roundPt w b)) u)
        (unifCubeMeasure n) :=
      integrable_finsetSum _ fun b _ => (integrable_indicator_iff (hS_meas b)).mpr (integrable_const _)
    refine hfin.congr ?_
    have hae : ∀ᵐ u ∂unifCubeMeasure n, ∀ i : Fin n, u i ∈ Set.Ico (0 : ℝ) 1 := by
      rw [MeasureTheory.ae_all_iff]; intro i
      have hsub : {u : Fin n → ℝ | u i ∉ Set.Ico (0 : ℝ) 1} ⊆
          Set.univ.pi fun j => if j = i then (Set.Ico (0 : ℝ) 1)ᶜ else Set.univ := by
        intro u hu j _; by_cases hji : j = i
        · subst hji; simpa using hu
        · simp [hji]
      refine measure_mono_null hsub ?_
      unfold unifCubeMeasure; rw [Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    filter_upwards [hae] with u hu
    let b₀ : Fin n → Bool := fun i => roundBit1D (w i) (u i)
    rw [Finset.sum_eq_single b₀]
    · have hmem : u ∈ S b₀ := fun i _ => rfl
      rw [Set.indicator_of_mem hmem]
      congr 1; ext i; exact (floor_add_eq_of_Ico (hu i).1 (hu i).2).symm
    · intro b _ hb
      rw [Set.indicator_of_notMem (fun hm => hb (funext fun i => (hm i (Set.mem_univ i)).symm))]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  rw [← integral_sub hint_z hint_w]
  have hnorm_le : ‖∫ u, (f (roundVec z u) - f (roundVec w u)) ∂unifCubeMeasure n‖ ≤
      ∫ u, ‖roundVec z u - roundVec w u‖ ∂unifCubeMeasure n := by
    calc ‖∫ u, (f (roundVec z u) - f (roundVec w u)) ∂unifCubeMeasure n‖
        ≤ ∫ u, ‖f (roundVec z u) - f (roundVec w u)‖ ∂unifCubeMeasure n :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u, ‖roundVec z u - roundVec w u‖ ∂unifCubeMeasure n := by
          apply integral_mono (hint_z.sub hint_w).norm
          · have hcoord_int : ∀ i : Fin n,
                Integrable (fun u : Fin n → ℝ => ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2)
                  (unifCubeMeasure n) := by
              intro i
              have hmp := MeasureTheory.measurePreserving_eval
                (fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1)) i
              exact hmp.integrable_comp_of_integrable (integrable_floor_diff_sq_Ico (z i) (w i))
            have hsq_int : Integrable (fun u : Fin n → ℝ => ‖roundVec z u - roundVec w u‖ ^ 2)
                (unifCubeMeasure n) := by
              have h : (fun u => ‖roundVec z u - roundVec w u‖ ^ 2) =
                  fun u => ∑ i : Fin n, ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2 := by
                ext u; rw [EuclideanSpace.norm_sq_eq]; congr 1; ext i
                simp [roundVec, Real.norm_eq_abs]
              rw [h]; exact integrable_finsetSum _ fun i _ => hcoord_int i
            have hdom : Integrable (fun u => 1 + ‖roundVec z u - roundVec w u‖ ^ 2) (unifCubeMeasure n) :=
              (integrable_const 1).add hsq_int
            have hmeas : Measurable (fun u : Fin n → ℝ => ‖roundVec z u - roundVec w u‖) := by
              have heq : (fun u : Fin n → ℝ => ‖roundVec z u - roundVec w u‖) =
                  fun u => Real.sqrt (∑ i : Fin n, ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2) := by
                ext u; rw [EuclideanSpace.norm_eq]; congr 1; apply Finset.sum_congr rfl; intro i _
                simp [roundVec, Real.norm_eq_abs]
              rw [heq]
              exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
                ((measurable_intFloor_real.comp (measurable_const.add (measurable_pi_apply i))).sub
                  (measurable_intFloor_real.comp (measurable_const.add (measurable_pi_apply i)))).pow_const 2)
            refine hdom.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
            nlinarith [sq_nonneg (‖roundVec z u - roundVec w u‖ - 1)]
          · intro u
            have := hf.dist_le_mul (roundVec z u) (roundVec_mem_intLattice z u)
              (roundVec w u) (roundVec_mem_intLattice w u)
            simpa [dist_eq_norm] using this
  -- Jensen / Cauchy-Schwarz: (∫ g)^2 ≤ ∫ g^2 on a probability space
  let g : (Fin n → ℝ) → ℝ := fun u => ‖roundVec z u - roundVec w u‖
  have hcoord_int : ∀ i : Fin n,
      Integrable (fun u : Fin n → ℝ => ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2)
        (unifCubeMeasure n) := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1)) i
    exact hmp.integrable_comp_of_integrable (integrable_floor_diff_sq_Ico (z i) (w i))
  have hsq_eq : (fun u => g u ^ 2) =
      fun u => ∑ i : Fin n, ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2 := by
    ext u; dsimp only [g]; rw [EuclideanSpace.norm_sq_eq]; congr 1; ext i
    simp [roundVec, Real.norm_eq_abs]
  have hsq_int : Integrable (fun u => g u ^ 2) (unifCubeMeasure n) := by
    rw [hsq_eq]; exact integrable_finsetSum _ fun i _ => hcoord_int i
  have hg_int : Integrable g (unifCubeMeasure n) := by
    have hdom := (integrable_const (1 : ℝ)).add hsq_int
    have hmeas : Measurable g := by
      have heq : g = fun u => Real.sqrt (∑ i : Fin n, ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2) := by
        ext u; dsimp only [g]; rw [EuclideanSpace.norm_eq]; congr 1; apply Finset.sum_congr rfl; intro i _
        simp [roundVec, Real.norm_eq_abs]
      rw [heq]
      exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
        ((measurable_intFloor_real.comp (measurable_const.add (measurable_pi_apply i))).sub
          (measurable_intFloor_real.comp (measurable_const.add (measurable_pi_apply i)))).pow_const 2)
    refine hdom.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    have hgnn : 0 ≤ g u := norm_nonneg _
    rw [Real.norm_of_nonneg hgnn, Real.norm_of_nonneg (by dsimp only [Pi.add_apply]; positivity)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (g u - 1)]
  have hjensen : (∫ u, g u ∂unifCubeMeasure n) ^ 2 ≤ ∫ u, g u ^ 2 ∂unifCubeMeasure n := by
    set μ := ∫ u, g u ∂unifCubeMeasure n
    have hnn : 0 ≤ ∫ u, (g u - μ) ^ 2 ∂unifCubeMeasure n :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : ∫ u, (g u - μ) ^ 2 ∂unifCubeMeasure n = (∫ u, g u ^ 2 ∂unifCubeMeasure n) - μ ^ 2 := by
      have hsub : (fun u => (g u - μ) ^ 2) = fun u => g u ^ 2 - (2 * μ) * g u + μ ^ 2 := by
        ext u; ring
      rw [hsub, integral_add (f := fun u => g u ^ 2 - (2 * μ) * g u) (hsq_int.sub (hg_int.const_mul _)) (integrable_const _),
        integral_sub hsq_int (hg_int.const_mul _), integral_const_mul, integral_const]
      simp [Measure.real, μ]; ring
    linarith
  have hcoord_eval : ∀ i : Fin n,
      ∫ u, ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2 ∂unifCubeMeasure n =
      ∫ t : ℝ, ((⌊z i + t⌋ : ℝ) - (⌊w i + t⌋ : ℝ)) ^ 2 ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1)) i
    have h := integral_map (μ := unifCubeMeasure n) hmp.measurable.aemeasurable
      (f := fun t : ℝ => ((⌊z i + t⌋ : ℝ) - (⌊w i + t⌋ : ℝ)) ^ 2)
      (by exact ((measurable_intFloor_real.comp (measurable_const.add measurable_id)).sub
            (measurable_intFloor_real.comp (measurable_const.add measurable_id))).pow_const 2 |>.aestronglyMeasurable)
    have hmap : Measure.map (Function.eval i) (unifCubeMeasure n) = volume.restrict (Set.Ico (0 : ℝ) 1) := hmp.map_eq
    rw [hmap] at h; exact h.symm
  calc ‖∫ u, (f (roundVec z u) - f (roundVec w u)) ∂unifCubeMeasure n‖ ^ 2
      ≤ (∫ u, g u ∂unifCubeMeasure n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ ∫ u, g u ^ 2 ∂unifCubeMeasure n := hjensen
    _ = ∑ i : Fin n, ∫ u, ((⌊z i + u i⌋ : ℝ) - (⌊w i + u i⌋ : ℝ)) ^ 2 ∂unifCubeMeasure n := by
        rw [hsq_eq, integral_finsetSum _ fun i _ => hcoord_int i]
    _ = ∑ i : Fin n, ∫ t : ℝ, ((⌊z i + t⌋ : ℝ) - (⌊w i + t⌋ : ℝ)) ^ 2
          ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) := by
        simp_rw [hcoord_eval]
    _ ≤ ∑ i : Fin n, ((z i - w i) ^ 2 + |z i - w i|) :=
        Finset.sum_le_sum fun i _ => shared_rounding_Ico_le (z i) (w i)

/-- Sparse continuity `\eqref{eq:sparse}`:
if `z` and `w` agree outside a finset `S` with `S.card ≤ a`, then
`‖Phi f z - Phi f w‖ ≤ ‖z - w‖ + a^{1/4} * √‖z - w‖`. -/
theorem Phi_sparse_sub_le {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    (z w : Eucl n) (S : Finset (Fin n)) (hsupp : ∀ i ∉ S, z i = w i) {a : ℕ} (ha : S.card ≤ a) :
    ‖Phi f z - Phi f w‖ ≤
      ‖z - w‖ + (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ‖z - w‖ := by
  have hsq := Phi_sub_sq_le hf z w
  have hl1 : ∑ i : Fin n, |z i - w i| ≤ Real.sqrt (a : ℝ) * ‖z - w‖ := by
    have hrew : ∑ i : Fin n, |z i - w i| = ∑ i ∈ S, |z i - w i| := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro i _ hi; simp [hsupp i hi]
    rw [hrew]
    have hcs : (∑ i ∈ S, |z i - w i|) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, |z i - w i| ^ 2 := by
      have h1 : (∑ i ∈ S, |z i - w i|) = ∑ i ∈ S, 1 * |z i - w i| := by simp
      rw [h1]
      calc (∑ i ∈ S, 1 * |z i - w i|) ^ 2
          ≤ (∑ _ ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, |z i - w i| ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (S.card : ℝ) * ∑ i ∈ S, |z i - w i| ^ 2 := by simp
    have hsub : ∑ i ∈ S, |z i - w i| ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i ∈ S, |z i - w i| ^ 2
          ≤ ∑ i : Fin n, |z i - w i| ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = ∑ i : Fin n, ‖(z - w) i‖ ^ 2 := by simp [Real.norm_eq_abs]
    have hcard : (S.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hsq_le : (∑ i ∈ S, |z i - w i|) ^ 2 ≤ (Real.sqrt (a : ℝ) * ‖z - w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
      exact hcs.trans (mul_le_mul hcard hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg a))
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp hsq_le
  have hl2 : ∑ i : Fin n, (z i - w i) ^ 2 = ‖z - w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; congr 1; ext i; simp [Real.norm_eq_abs]
  have hsum_le : ‖Phi f z - Phi f w‖ ^ 2 ≤ ‖z - w‖ ^ 2 + Real.sqrt (a : ℝ) * ‖z - w‖ := by
    rw [Finset.sum_add_distrib, hl2] at hsq
    linarith
  have hrhs_sq : ‖z - w‖ ^ 2 + Real.sqrt (a : ℝ) * ‖z - w‖ ≤
      (‖z - w‖ + (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ‖z - w‖) ^ 2 := by
    have h1 : ((a : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (a : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg a), Real.sqrt_eq_rpow]
      norm_num
    have h2 : (Real.sqrt ‖z - w‖) ^ 2 = ‖z - w‖ := Real.sq_sqrt (norm_nonneg _)
    have hcross : 0 ≤ 2 * ‖z - w‖ * ((a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ‖z - w‖) := by positivity
    nlinarith [mul_pow ((a : ℝ) ^ (1 / 4 : ℝ)) (Real.sqrt ‖z - w‖) 2]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsum_le.trans hrhs_sq)

end EuclideanLattice
end ModuleSparseContinuity

/-! ==== Module 10/18: EuclideanLattice/UpperBound.lean ==== -/
section ModuleUpperBound
namespace EuclideanLattice

open MeasureTheory Real

/-- Smoothed extension at scale `σ`: `H_σ(x) = G_σ(η(x)) = E[Φ(η(x) + σ Z)]`. -/
def extH {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (σ : ℝ) (f : Eucl n → Y) (x : Eucl n) : Y :=
  gaussSmooth σ (Phi f) (etaVec x)

lemma extH_zero {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (f : Eucl n → Y) (x : Eucl n) :
    extH 0 f x = extP f x := by
  unfold extH extP
  exact gaussSmooth_zero (Phi f) (etaVec x)

lemma extH_continuous {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n)) (σ : ℝ) :
    Continuous (extH σ f) :=
  (gaussSmooth_lipschitz (Phi_lipschitz hf) σ).continuous.comp (etaVec_lipschitz n).continuous

lemma extP_continuous {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n)) :
    Continuous (extP f) :=
  (Phi_lipschitz hf).continuous.comp (etaVec_lipschitz n).continuous

/-- Helper: `HasDerivAt` for `t ↦ g(t)` when `‖g(t) - h(t)‖ = o(t)` and `HasDerivAt h d 0`. -/
lemma hasDerivAt_of_sub_littleO {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g h : ℝ → Y} {d : Y} (hh : HasDerivAt h d 0)
    (ho : Asymptotics.IsLittleO (nhds 0) (fun t => g t - h t) (fun t : ℝ => t)) :
    HasDerivAt g d 0 := by
  rw [hasDerivAt_iff_isLittleO] at hh ⊢
  have h0 : g 0 = h 0 := by
    have := ho.bound (by norm_num : (0 : ℝ) < 1)
    have hmem : ‖g 0 - h 0‖ ≤ 1 * ‖(0 : ℝ)‖ := this.self_of_nhds
    simp only [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hmem
    exact hmem
  rw [h0]
  have heq : (fun t : ℝ => g t - h 0 - (t - 0) • d) =
      fun t => (g t - h t) + (h t - h 0 - (t - 0) • d) := by
    ext t; abel
  rw [heq]
  have ho' : Asymptotics.IsLittleO (nhds 0) (fun t => g t - h t) (fun t : ℝ => t - 0) := by
    simpa only [sub_zero] using ho
  exact ho'.add hh

/-- Helper: if `x` is inactive (`smoothP (Int.fract x) = 0 ∨ 1`), then `etaDeriv x = 0`. -/
lemma etaDeriv_eq_zero_of_inactive {x : ℝ}
    (h : ¬ (0 < smoothP (Int.fract x) ∧ smoothP (Int.fract x) < 1)) :
    etaDeriv x = 0 := by
  unfold etaDeriv
  apply smoothPDeriv_eq_zero_of_inactive
  by_contra hc
  push Not at hc
  exact h ⟨lt_of_le_of_ne (smoothP_nonneg _) (Ne.symm hc.1),
           lt_of_le_of_ne (smoothP_le_one _) hc.2⟩

/-- Helper: for any `x` and `v`, `eta (x i + t * v i) - eta (x i) = o(t)` when `i ∉ activeCoords x`. -/
lemma eta_sub_isLittleO_of_inactive {x v : ℝ}
    (hi : ¬ (0 < smoothP (Int.fract x) ∧ smoothP (Int.fract x) < 1)) :
    Asymptotics.IsLittleO (nhds 0) (fun t : ℝ => eta (x + t * v) - eta x) (fun t : ℝ => t) := by
  have hd : HasDerivAt (fun t : ℝ => eta (x + t * v)) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
    have h2 : HasDerivAt eta (etaDeriv x) (x + 0 * v) := by simpa using eta_hasDerivAt x
    have hcomp := h2.comp (0 : ℝ) h1
    rw [etaDeriv_eq_zero_of_inactive hi, zero_mul] at hcomp
    exact hcomp
  rw [hasDerivAt_iff_isLittleO] at hd
  simpa using hd

/-- Helper: difference estimate `\eqref{eq:diff}` between `H_σ` and `H_τ`:
`‖H_σ(x) - H_τ(x)‖ ≤ √(2n) * |σ - τ|` whenever `1 ≤ |σ - τ|`. -/
theorem extH_sub_le {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    (σ τ : ℝ) (hδ : 1 ≤ |σ - τ|) (x : Eucl n) :
    ‖extH σ f x - extH τ f x‖ ≤ Real.sqrt (2 * (n : ℝ)) * |σ - τ| := by
  unfold extH gaussSmooth
  rw [← integral_sub (integrable_gaussPDF_smul_of_lip (Phi_lipschitz hf) σ (etaVec x))
    (integrable_gaussPDF_smul_of_lip (Phi_lipschitz hf) τ (etaVec x))]
  set δ := |σ - τ|
  have hδ_pos : 0 < δ := by linarith
  have hdom : Integrable (fun w : Eucl n =>
      (δ ^ 2 * ‖w‖ ^ 2 + δ * ∑ i : Fin n, |w i|) * gaussPDF n w) := by
    have h1 : Integrable (fun w : Eucl n => δ ^ 2 * (‖w‖ ^ 2 * gaussPDF n w)) :=
      (integrable_norm_sq_mul_gaussPDF n).const_mul _
    have h2 : Integrable (fun w : Eucl n => δ * ((∑ i : Fin n, |w i|) * gaussPDF n w)) := by
      have hsum : (fun w : Eucl n => δ * ((∑ i : Fin n, |w i|) * gaussPDF n w)) =
          fun w => δ * ∑ i : Fin n, |w i| * gaussPDF n w := by
        ext w; rw [Finset.sum_mul]
      rw [hsum]
      exact (integrable_finsetSum _ fun i _ => integrable_coord_abs_mul_gaussPDF i).const_mul _
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; ring)
  have hsq : ‖∫ w : Eucl n, (gaussPDF n w • Phi f (etaVec x + σ • w) -
      gaussPDF n w • Phi f (etaVec x + τ • w))‖ ^ 2 ≤
      (n : ℝ) * (δ ^ 2 + Real.sqrt (2 / Real.pi) * δ) := by
    have hint_diff : Integrable (fun w : Eucl n =>
        ‖Phi f (etaVec x + σ • w) - Phi f (etaVec x + τ • w)‖ * gaussPDF n w) := by
      have h1 := ((integrable_gaussPDF_smul_of_lip (Phi_lipschitz hf) σ (etaVec x)).sub
        (integrable_gaussPDF_smul_of_lip (Phi_lipschitz hf) τ (etaVec x))).norm
      refine h1.congr (Filter.Eventually.of_forall fun w => ?_)
      dsimp only [Pi.sub_apply]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gaussPDF_nonneg n w), mul_comm]
    have hnorm : ‖∫ w : Eucl n, (gaussPDF n w • Phi f (etaVec x + σ • w) -
        gaussPDF n w • Phi f (etaVec x + τ • w))‖ ≤
        ∫ w : Eucl n, ‖Phi f (etaVec x + σ • w) - Phi f (etaVec x + τ • w)‖ * gaussPDF n w := by
      calc ‖∫ w : Eucl n, _‖
          ≤ ∫ w : Eucl n, ‖gaussPDF n w • Phi f (etaVec x + σ • w) -
              gaussPDF n w • Phi f (etaVec x + τ • w)‖ := norm_integral_le_integral_norm _
        _ = ∫ w : Eucl n, ‖Phi f (etaVec x + σ • w) - Phi f (etaVec x + τ • w)‖ * gaussPDF n w := by
            congr 1; ext w
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (gaussPDF_nonneg n w), mul_comm]
    -- Cauchy-Schwarz under Gaussian probability measure: (E[g])^2 ≤ E[g^2]
    set g : Eucl n → ℝ := fun w => ‖Phi f (etaVec x + σ • w) - Phi f (etaVec x + τ • w)‖
    set μ := ∫ w : Eucl n, g w * gaussPDF n w
    have hg_sq_le : ∀ w : Eucl n, g w ^ 2 ≤ δ ^ 2 * ‖w‖ ^ 2 + δ * ∑ i : Fin n, |w i| := by
      intro w
      have h := Phi_sub_sq_le hf (etaVec x + σ • w) (etaVec x + τ • w)
      have hcoord : ∀ i : Fin n,
          ((etaVec x + σ • w) i - (etaVec x + τ • w) i) ^ 2 +
            |(etaVec x + σ • w) i - (etaVec x + τ • w) i| =
          δ ^ 2 * (w i) ^ 2 + δ * |w i| := by
        intro i
        have : (etaVec x + σ • w) i - (etaVec x + τ • w) i = (σ - τ) * w i := by
          simp; ring
        rw [this, mul_pow, abs_mul, ← sq_abs (σ - τ)]
      simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum] at h
      have hl2 : ∑ i : Fin n, (w i) ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; congr 1; ext i; simp [Real.norm_eq_abs]
      rwa [hl2] at h
    have hgsq_int : Integrable (fun w : Eucl n => g w ^ 2 * gaussPDF n w) := by
      have hcont : Continuous (fun w : Eucl n => g w ^ 2 * gaussPDF n w) := by
        have hg_c : Continuous g :=
          ((Phi_lipschitz hf).continuous.comp (continuous_const.add (continuous_id.const_smul σ)) |>.sub
            ((Phi_lipschitz hf).continuous.comp (continuous_const.add (continuous_id.const_smul τ)))).norm
        exact (hg_c.pow 2).mul (gaussPDF_continuous n)
      refine hdom.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
      have hgp := gaussPDF_nonneg n w
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hgp),
        Real.norm_of_nonneg (mul_nonneg (by positivity) hgp)]
      exact mul_le_mul_of_nonneg_right (hg_sq_le w) hgp
    have hjensen : μ ^ 2 ≤ ∫ w : Eucl n, g w ^ 2 * gaussPDF n w := by
      have hnn : 0 ≤ ∫ w : Eucl n, (g w - μ) ^ 2 * gaussPDF n w :=
        integral_nonneg fun w => mul_nonneg (sq_nonneg _) (gaussPDF_nonneg n w)
      have hsub : (fun w : Eucl n => (g w - μ) ^ 2 * gaussPDF n w) =
          fun w => (g w ^ 2 * gaussPDF n w - (2 * μ) * (g w * gaussPDF n w)) + μ ^ 2 * gaussPDF n w := by
        ext w; ring
      have hexp : ∫ w : Eucl n, (g w - μ) ^ 2 * gaussPDF n w =
          (∫ w : Eucl n, g w ^ 2 * gaussPDF n w) - μ ^ 2 := by
        rw [hsub, integral_add (f := fun w => g w ^ 2 * gaussPDF n w - (2 * μ) * (g w * gaussPDF n w))
          (hgsq_int.sub (hint_diff.const_mul _))
          ((integrable_gaussPDF n).const_mul _),
          integral_sub hgsq_int (hint_diff.const_mul _),
          integral_const_mul, integral_const_mul, integral_gaussPDF]
        ring
      linarith
    have hdom_eval : ∫ w : Eucl n, (δ ^ 2 * ‖w‖ ^ 2 + δ * ∑ i : Fin n, |w i|) * gaussPDF n w =
        (n : ℝ) * (δ ^ 2 + Real.sqrt (2 / Real.pi) * δ) := by
      have hsplit : (fun w : Eucl n => (δ ^ 2 * ‖w‖ ^ 2 + δ * ∑ i : Fin n, |w i|) * gaussPDF n w) =
          fun w => δ ^ 2 * (‖w‖ ^ 2 * gaussPDF n w) + δ * ((∑ i : Fin n, |w i|) * gaussPDF n w) := by
        ext w; ring
      have h1 : Integrable (fun w : Eucl n => δ ^ 2 * (‖w‖ ^ 2 * gaussPDF n w)) :=
        (integrable_norm_sq_mul_gaussPDF n).const_mul _
      have h2 : Integrable (fun w : Eucl n => δ * ((∑ i : Fin n, |w i|) * gaussPDF n w)) := by
        have hsum : (fun w : Eucl n => δ * ((∑ i : Fin n, |w i|) * gaussPDF n w)) =
            fun w => δ * ∑ i : Fin n, |w i| * gaussPDF n w := by
          ext w; rw [Finset.sum_mul]
        rw [hsum]
        exact (integrable_finsetSum _ fun i _ => integrable_coord_abs_mul_gaussPDF i).const_mul _
      rw [hsplit, integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_norm_sq_mul_gaussPDF, integral_l1_mul_gaussPDF]
      ring
    calc ‖∫ w : Eucl n, _‖ ^ 2
        ≤ μ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ ∫ w : Eucl n, g w ^ 2 * gaussPDF n w := hjensen
      _ ≤ ∫ w : Eucl n, (δ ^ 2 * ‖w‖ ^ 2 + δ * ∑ i : Fin n, |w i|) * gaussPDF n w :=
          integral_mono hgsq_int hdom fun w => mul_le_mul_of_nonneg_right (hg_sq_le w) (gaussPDF_nonneg n w)
      _ = (n : ℝ) * (δ ^ 2 + Real.sqrt (2 / Real.pi) * δ) := hdom_eval
  have hsqrt_le : Real.sqrt (2 / Real.pi) ≤ 1 := by
    have : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    exact Real.sqrt_le_one.mpr this
  have hfinal_sq : ‖∫ w : Eucl n, (gaussPDF n w • Phi f (etaVec x + σ • w) -
      gaussPDF n w • Phi f (etaVec x + τ • w))‖ ^ 2 ≤ (Real.sqrt (2 * (n : ℝ)) * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hδ_le_sq : δ ≤ δ ^ 2 := by nlinarith
    have hbound : δ ^ 2 + Real.sqrt (2 / Real.pi) * δ ≤ 2 * δ ^ 2 := by nlinarith
    calc ‖∫ w : Eucl n, _‖ ^ 2
        ≤ (n : ℝ) * (δ ^ 2 + Real.sqrt (2 / Real.pi) * δ) := hsq
      _ ≤ (n : ℝ) * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n)
      _ = 2 * (n : ℝ) * δ ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hfinal_sq

/-- Local directional derivative bound `\eqref{eq:local}`:
for every `x, v : Eucl n`, `t ↦ extP f (x + t • v)` has a derivative `d` at `0`
with `‖d‖ ≤ 4π √(distLattice n x) ‖v‖`. -/
theorem extP_hasDerivAt_line_norm_le {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    (x v : Eucl n) :
    ∃ d : Y, HasDerivAt (fun t : ℝ => extP f (x + t • v)) d 0 ∧
      ‖d‖ ≤ 4 * Real.pi * Real.sqrt (distLattice n x) * ‖v‖ := by
  let S : Finset (Fin n) := activeCoords x
  -- Build the modified path η̃(t) that holds inactive coordinates fixed at eta (x i)
  let etaTilde : ℝ → Eucl n := fun t =>
    WithLp.toLp 2 fun i => if i ∈ S then eta (x i + t * v i) else eta (x i)
  -- Show extP f (x + t • v) - Phi f (etaTilde t) = o(t) using Phi_coord_lipschitz
  have ho : Asymptotics.IsLittleO (nhds 0)
      (fun t : ℝ => extP f (x + t • v) - Phi f (etaTilde t)) (fun t : ℝ => t) := by
    have hbd : ∀ t : ℝ, ‖extP f (x + t • v) - Phi f (etaTilde t)‖ ≤
        ∑ i ∈ Finset.univ.filter (· ∉ S), |eta (x i + t * v i) - eta (x i)| := by
      intro t
      let path : ℕ → Eucl n := fun k =>
        WithLp.toLp 2 fun i =>
          if i.val < k then (if i ∈ S then eta (x i + t * v i) else eta (x i + t * v i))
          else (if i ∈ S then eta (x i + t * v i) else eta (x i))
      have h0 : path 0 = etaTilde t := by ext i; simp [path, etaTilde]
      have hn : path n = etaVec (x + t • v) := by ext i; simp [path, etaVec, i.isLt]
      have htel : ∀ m : ℕ, m ≤ n →
          ‖Phi f (path m) - Phi f (path 0)‖ ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ∉ S),
            |eta (x i + t * v i) - eta (x i)| := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hlt : m < n := Nat.lt_of_succ_le hm
          have h1 := ih hlt.le
          have htri := norm_sub_le_norm_sub_add_norm_sub
            (Phi f (path (m + 1))) (Phi f (path m)) (Phi f (path 0))
          by_cases hmS : (⟨m, hlt⟩ : Fin n) ∈ S
          · have heq : path (m + 1) = path m := by
              ext i; by_cases hi : i = ⟨m, hlt⟩
              · subst hi; simp [path, hmS]
              · have hne : i.val ≠ m := fun h => hi (Fin.ext h)
                simp [path, le_iff_lt_or_eq, hne]
            rw [heq, sub_self, norm_zero, zero_add] at htri
            calc ‖Phi f (path (m + 1)) - Phi f (path 0)‖
                = ‖Phi f (path m) - Phi f (path 0)‖ := by rw [heq]
              _ ≤ _ := h1
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                    (fun i hi => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                      exact ⟨Nat.lt_succ_of_lt hi.1, hi.2⟩)
                    (fun _ _ _ => abs_nonneg _)
          · have heq1 : path (m + 1) = WithLp.toLp 2 (Function.update (path m).ofLp ⟨m, hlt⟩
                (eta (x ⟨m, hlt⟩ + t * v ⟨m, hlt⟩))) := by
              ext i; by_cases hi : i = ⟨m, hlt⟩
              · subst hi; simp [path, hmS]
              · have hne : i.val ≠ m := fun h => hi (Fin.ext h)
                simp [path, hi, le_iff_lt_or_eq, hne]
            have heq2 : path m = WithLp.toLp 2 (Function.update (path m).ofLp ⟨m, hlt⟩
                (eta (x ⟨m, hlt⟩))) := by
              ext i; by_cases hi : i = ⟨m, hlt⟩
              · subst hi; simp [path, hmS]
              · simp [path, hi]
            have hstep := Phi_coord_lipschitz hf (path m) ⟨m, hlt⟩
              (eta (x ⟨m, hlt⟩)) (eta (x ⟨m, hlt⟩ + t * v ⟨m, hlt⟩))
            rw [← heq1, ← heq2] at hstep
            have hset_eq : Finset.univ.filter (fun i : Fin n => i.val < m + 1 ∧ i ∉ S) =
                insert ⟨m, hlt⟩ (Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ∉ S)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt', hni⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
                · exact Or.inr ⟨h, hni⟩
                · exact Or.inl (Fin.ext h)
              · rintro (rfl | ⟨h, hni⟩)
                · exact ⟨Nat.lt_add_one m, hmS⟩
                · exact ⟨Nat.lt_succ_of_lt h, hni⟩
            have hnotmem : (⟨m, hlt⟩ : Fin n) ∉
                Finset.univ.filter (fun i : Fin n => i.val < m ∧ i ∉ S) := by
              simp
            rw [hset_eq, Finset.sum_insert hnotmem]
            linarith
      have hfin := htel n (le_refl n)
      rw [hn, h0] at hfin
      unfold extP
      refine hfin.trans (le_of_eq ?_)
      congr 1; ext i; simp
    have hsum_o : Asymptotics.IsLittleO (nhds 0)
        (fun t : ℝ => ∑ i ∈ Finset.univ.filter (· ∉ S), |eta (x i + t * v i) - eta (x i)|)
        (fun t : ℝ => t) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      by_cases hcard : (Finset.univ.filter (· ∉ S)).card = 0
      · have hempty : Finset.univ.filter (· ∉ S) = ∅ := Finset.card_eq_zero.mp hcard
        exact Filter.Eventually.of_forall fun t => by simp [hempty]; positivity
      · have hc' : 0 < c / ((Finset.univ.filter (· ∉ S)).card : ℝ) := by
          positivity
        have hall : ∀ i : Fin n,
            ∀ᶠ t in nhds (0 : ℝ), i ∉ S →
              ‖eta (x i + t * v i) - eta (x i)‖ ≤
                (c / ((Finset.univ.filter (· ∉ S)).card : ℝ)) * ‖t‖ := by
          intro i
          by_cases hi : i ∈ S
          · exact Filter.Eventually.of_forall fun _ h => absurd hi h
          · have hnot : ¬ (0 < smoothP (Int.fract (x i)) ∧ smoothP (Int.fract (x i)) < 1) := by
              simpa [S, activeCoords] using hi
            filter_upwards [(eta_sub_isLittleO_of_inactive hnot).bound hc'] with t ht _
            exact ht
        filter_upwards [Filter.eventually_all.mpr hall] with t ht
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        calc ∑ i ∈ Finset.univ.filter (· ∉ S), |eta (x i + t * v i) - eta (x i)|
            ≤ ∑ _ ∈ Finset.univ.filter (· ∉ S),
                (c / ((Finset.univ.filter (· ∉ S)).card : ℝ)) * ‖t‖ := by
              apply Finset.sum_le_sum; intro i hi
              have hni : i ∉ S := (Finset.mem_filter.mp hi).2
              simpa [Real.norm_eq_abs] using ht i hni
          _ = c * ‖t‖ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hne : ((Finset.univ.filter (· ∉ S)).card : ℝ) ≠ 0 := by positivity
              field_simp [hne]
    rw [Asymptotics.isLittleO_iff] at hsum_o ⊢
    intro c hc
    filter_upwards [hsum_o hc] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at ht
    exact (hbd t).trans ht
  -- Now differentiate Phi f (etaTilde t) at t = 0:
  -- For i ∈ S, ⌊eta (x i + t * v i)⌋ = ⌊x i⌋ locally and Int.fract (eta ...) = smoothP (Int.fract ...)
  have hact_range : ∀ i ∈ S,
      0 < smoothP (Int.fract (x i)) ∧ smoothP (Int.fract (x i)) < 1 := by
    intro i hi; exact (Finset.mem_filter.mp hi).2
  have hact_floor : ∀ i ∈ S,
      ∀ᶠ t in nhds (0 : ℝ), ⌊eta (x i + t * v i)⌋ = ⌊x i⌋ ∧
        Int.fract (eta (x i + t * v i)) = smoothP (Int.fract (x i + t * v i)) := by
    intro i hi
    have ⟨hp0, hp1⟩ := hact_range i hi
    have hfr_gt : 1 / 4 < Int.fract (x i) := by
      by_contra h; push Not at h
      linarith [smoothP_eq_zero_of_le h]
    have hfr_lt : Int.fract (x i) < 3 / 4 := by
      by_contra h; push Not at h
      linarith [smoothP_eq_one_of_ge h]
    have hcont : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
    have hlo : ∀ᶠ t in nhds (0 : ℝ), (⌊x i⌋ : ℝ) + 1 / 4 < x i + t * v i := by
      have : (⌊x i⌋ : ℝ) + 1 / 4 < x i + 0 * v i := by
        simp; linarith [Int.floor_add_fract (x i)]
      exact (isOpen_lt continuous_const hcont).mem_nhds this
    have hhi : ∀ᶠ t in nhds (0 : ℝ), x i + t * v i < (⌊x i⌋ : ℝ) + 3 / 4 := by
      have : x i + 0 * v i < (⌊x i⌋ : ℝ) + 3 / 4 := by
        simp; linarith [Int.floor_add_fract (x i)]
      exact (isOpen_lt hcont continuous_const).mem_nhds this
    filter_upwards [hlo, hhi] with t hlt1 hlt2
    have hfl_x : ⌊x i + t * v i⌋ = ⌊x i⌋ :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfr_eq : Int.fract (x i + t * v i) = x i + t * v i - ⌊x i⌋ := by
      unfold Int.fract; rw [hfl_x]
    have hp_pos : 0 < smoothP (Int.fract (x i + t * v i)) := by
      rw [hfr_eq]
      unfold smoothP
      have h1 : 1 / 4 < x i + t * v i - ⌊x i⌋ := by linarith
      have h2 : x i + t * v i - ⌊x i⌋ ≤ 3 / 4 := by linarith
      simp only [not_le.mpr h1, ↓reduceIte, h2]
      exact sq_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    have hp_lt1 : smoothP (Int.fract (x i + t * v i)) < 1 := by
      rw [hfr_eq]
      unfold smoothP
      have h1 : 1 / 4 < x i + t * v i - ⌊x i⌋ := by linarith
      have h2 : x i + t * v i - ⌊x i⌋ ≤ 3 / 4 := by linarith
      simp only [not_le.mpr h1, ↓reduceIte, h2]
      have harg0 : 0 < Real.pi * (x i + t * v i - ⌊x i⌋ - 1 / 4) := by nlinarith [Real.pi_pos]
      have harg1 : Real.pi * (x i + t * v i - ⌊x i⌋ - 1 / 4) < Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hlt : Real.sin (Real.pi * (x i + t * v i - ⌊x i⌋ - 1 / 4)) < 1 := by
        have := Real.strictMonoOn_sin
          (show Real.pi * (x i + t * v i - ⌊x i⌋ - 1 / 4) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
            constructor <;> linarith [Real.pi_pos])
          (show Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
            constructor <;> linarith [Real.pi_pos])
          harg1
        simpa [Real.sin_pi_div_two] using this
      have hpos : 0 < Real.sin (Real.pi * (x i + t * v i - ⌊x i⌋ - 1 / 4)) :=
        Real.sin_pos_of_pos_of_lt_pi harg0 (by linarith [Real.pi_pos])
      nlinarith
    have heta_eq : eta (x i + t * v i) = (⌊x i⌋ : ℝ) + smoothP (Int.fract (x i + t * v i)) := by
      unfold eta; rw [hfl_x]
    have hfl_eta : ⌊eta (x i + t * v i)⌋ = ⌊x i⌋ := by
      rw [heta_eq, Int.floor_eq_iff]; constructor <;> linarith
    refine ⟨hfl_eta, ?_⟩
    change eta (x i + t * v i) - (⌊eta (x i + t * v i)⌋ : ℝ) = smoothP (Int.fract (x i + t * v i))
    rw [hfl_eta, heta_eq]; ring
  -- Define the fixed-floor version A(t) = ∑ b, w(t, b) • f (roundPt (etaVec x) b)
  let p_t : ℝ → (Fin n → ℝ) := fun t i =>
    if i ∈ S then smoothP (Int.fract (x i + t * v i)) else Int.fract (eta (x i))
  let A : ℝ → Y := fun t =>
    ∑ b : Fin n → Bool, LocalEstimate.bernWeight (p_t t) b • f (roundPt (etaVec x) b)
  have hA_eq : ∀ᶠ t in nhds (0 : ℝ), Phi f (etaTilde t) = A t := by
    have hall : ∀ i : Fin n, ∀ᶠ t in nhds (0 : ℝ),
        i ∈ S → ⌊eta (x i + t * v i)⌋ = ⌊x i⌋ ∧
          Int.fract (eta (x i + t * v i)) = smoothP (Int.fract (x i + t * v i)) := by
      intro i
      by_cases hi : i ∈ S
      · filter_upwards [hact_floor i hi] with t ht _; exact ht
      · exact Filter.Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [Filter.eventually_all.mpr hall] with t ht
    unfold Phi A
    apply Finset.sum_congr rfl; intro b _
    have hw : LocalEstimate.bernWeight (fun i => Int.fract (etaTilde t i)) b =
        LocalEstimate.bernWeight (p_t t) b := by
      unfold LocalEstimate.bernWeight
      apply Finset.prod_congr rfl; intro i _
      by_cases hi : i ∈ S
      · simp [etaTilde, p_t, hi, (ht i hi).2]
      · simp [etaTilde, p_t, hi]
    have hq : roundPt (etaTilde t) b = roundPt (etaVec x) b := by
      ext i
      by_cases hi : i ∈ S
      · simp only [roundPt, etaTilde, etaVec, hi, ↓reduceIte, (ht i hi).1]
        have h0 : ⌊eta (x i)⌋ = ⌊x i⌋ := by
          have ⟨hp0, hp1⟩ := hact_range i hi
          unfold eta; rw [Int.floor_eq_iff]; constructor <;> linarith
        rw [h0]
      · simp [roundPt, etaTilde, etaVec, hi]
    rw [hw, hq]
  -- Differentiate A(t) at t = 0 term-by-term (product rule on finite product bernWeight)
  have hp_hasDeriv : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => p_t t i) (if i ∈ S then etaDeriv (x i) * v i else 0) 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [p_t, hi, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
      have heq_ev : (fun t : ℝ => smoothP (Int.fract (x i + t * v i))) =ᶠ[nhds 0]
          (fun t : ℝ => eta (x i + t * v i) - (⌊x i⌋ : ℝ)) := by
        filter_upwards [hact_floor i hi] with t ht
        have h2 := ht.2
        have hfl := ht.1
        calc smoothP (Int.fract (x i + t * v i))
            = Int.fract (eta (x i + t * v i)) := h2.symm
          _ = eta (x i + t * v i) - (⌊eta (x i + t * v i)⌋ : ℝ) := rfl
          _ = eta (x i + t * v i) - (⌊x i⌋ : ℝ) := by rw [hfl]
      have h2 := ((show HasDerivAt eta (etaDeriv (x i)) (x i + 0 * v i) by
        simpa using eta_hasDerivAt (x i)).comp (0 : ℝ) h1).sub_const (⌊x i⌋ : ℝ)
      exact (h2.congr_of_eventuallyEq heq_ev).congr_deriv (by ring)
    · simp only [p_t, hi, ↓reduceIte]
      exact hasDerivAt_const 0 _
  let p0 : Fin n → ℝ := p_t 0
  let p' : Fin n → ℝ := fun i => if i ∈ S then etaDeriv (x i) * v i else 0
  have hw_deriv : ∀ b : Fin n → Bool,
      HasDerivAt (fun t : ℝ => LocalEstimate.bernWeight (p_t t) b)
        (∑ i ∈ S, (if b i then p' i else -p' i) *
          ∏ j ∈ Finset.univ.erase i, (if b j then p0 j else 1 - p0 j)) 0 := by
    intro b
    unfold LocalEstimate.bernWeight
    have hfac : ∀ i : Fin n,
        HasDerivAt (fun t : ℝ => if b i then p_t t i else 1 - p_t t i)
          (if b i then p' i else -p' i) 0 := by
      intro i
      by_cases hbi : b i
      · simp only [hbi, ↓reduceIte]; exact hp_hasDeriv i
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        exact (hasDerivAt_const 0 (1 : ℝ)).sub (hp_hasDeriv i) |>.congr_deriv (by ring)
    have hprod := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun i t => if b i then p_t t i else 1 - p_t t i)
      (f' := fun i => if b i then p' i else -p' i)
      (x := 0) (fun i _ => hfac i)
    have hprod' : HasDerivAt (fun t => ∏ i : Fin n, if b i then p_t t i else 1 - p_t t i)
        (∑ i : Fin n, (if b i then p' i else -p' i) *
          ∏ j ∈ Finset.univ.erase i, (if b j then p0 j else 1 - p0 j)) 0 :=
      (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [Finset.prod_apply])).congr_deriv
        (Finset.sum_congr rfl fun i _ => by simp [p0, smul_eq_mul, mul_comm])
    refine hprod'.congr_deriv ?_
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro i _ hi
    have : p' i = 0 := by simp [p', hi]
    simp [this]
  let d : Y := ∑ b : Fin n → Bool,
    (∑ i ∈ S, (if b i then p' i else -p' i) *
      ∏ j ∈ Finset.univ.erase i, (if b j then p0 j else 1 - p0 j)) • f (roundPt (etaVec x) b)
  have hA_deriv : HasDerivAt A d 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun b t => LocalEstimate.bernWeight (p_t t) b • f (roundPt (etaVec x) b))
      (x := 0) fun b _ => (hw_deriv b).smul_const (f (roundPt (etaVec x) b))
    exact h
  have hP_deriv : HasDerivAt (fun t : ℝ => extP f (x + t • v)) d 0 :=
    hasDerivAt_of_sub_littleO (hA_deriv.congr_of_eventuallyEq hA_eq) ho
  refine ⟨d, hP_deriv, ?_⟩
  -- Bound ‖d‖ via Hahn-Banach dual φ : Y →L[ℝ] ℝ with ‖φ‖ = 1 and φ d = ‖d‖
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; positivity
  · rcases exists_dual_vector ℝ d (norm_ne_zero_iff.mpr hd0) with ⟨φ, hφ_norm, hφ_d⟩
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_d
    rw [← hφ_d]
    have hφ_le : ∀ y : Y, |φ y| ≤ ‖y‖ := by
      intro y
      have := φ.le_opNorm y
      rw [hφ_norm, one_mul, Real.norm_eq_abs] at this
      exact this
    -- Express φ d as ∑_{i ∈ S} p' i * (μ₁(i) - μ₀(i)) on the active cube Fin S.card → Bool
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let pS : Fin S.card → ℝ := fun k => p0 (eS k).1
    have hpS0 : ∀ k : Fin S.card, 0 < pS k := by
      intro k
      have hi : (eS k).1 ∈ S := (eS k).2
      simpa [pS, p0, p_t, hi] using (hact_range (eS k).1 hi).1
    have hpS1 : ∀ k : Fin S.card, pS k < 1 := by
      intro k
      have hi : (eS k).1 ∈ S := (eS k).2
      simpa [pS, p0, p_t, hi] using (hact_range (eS k).1 hi).2
    -- Conditional expectation of φ(f(roundPt (etaVec x) b)) over the inactive coordinates
    let inact := Finset.univ.filter (· ∉ S)
    let gS : (Fin S.card → Bool) → ℝ := fun bs =>
      ∑ bi : ({i : Fin n // i ∉ S} → Bool),
        (∏ j : {i : Fin n // i ∉ S}, if bi j then p0 j.1 else 1 - p0 j.1) *
        φ (f (roundPt (etaVec x) (fun i => if hi : i ∈ S then bs (eS.symm ⟨i, hi⟩) else bi ⟨i, hi⟩)))
    -- gS is 1-Lipschitz w.r.t. √(hammingDist) on Fin S.card → Bool
    have hgS_lip : ∀ bs cs : Fin S.card → Bool, (gS bs - gS cs) ^ 2 ≤ (LocalEstimate.hammingDist bs cs : ℝ) := by
      intro bs cs
      let eI : {i : Fin n // i ∉ S} ≃ Fin (Fintype.card {i : Fin n // i ∉ S}) := Fintype.equivFin _
      let pI : Fin (Fintype.card {i : Fin n // i ∉ S}) → ℝ := fun k => p0 (eI.symm k).1
      have hpI0 : ∀ k, 0 ≤ pI k := by
        intro k; simp only [pI, p0, p_t, (eI.symm k).2, ↓reduceIte]; exact Int.fract_nonneg _
      have hpI1 : ∀ k, pI k ≤ 1 := by
        intro k; simp only [pI, p0, p_t, (eI.symm k).2, ↓reduceIte]; exact (Int.fract_lt_one _).le
      have hsum_eq : ∑ bi : ({i : Fin n // i ∉ S} → Bool),
          (∏ j : {i : Fin n // i ∉ S}, if bi j then p0 j.1 else 1 - p0 j.1) = 1 := by
        have := LocalEstimate.bernWeight_sum_eq_one pI
        let eqv : (Fin (Fintype.card {i : Fin n // i ∉ S}) → Bool) ≃ ({i : Fin n // i ∉ S} → Bool) :=
          Equiv.arrowCongr eI.symm (Equiv.refl Bool)
        rw [← Equiv.sum_comp eqv]
        refine (Finset.sum_congr rfl fun bi _ => ?_).trans this
        unfold LocalEstimate.bernWeight
        rw [← Equiv.prod_comp eI.symm]
        apply Finset.prod_congr rfl; intro k _
        simp [eqv, pI]
      have habs : |gS bs - gS cs| ≤ Real.sqrt (LocalEstimate.hammingDist bs cs : ℝ) := by
        let wI : ({i : Fin n // i ∉ S} → Bool) → ℝ := fun bi =>
          ∏ j : {i : Fin n // i ∉ S}, if bi j then p0 j.1 else 1 - p0 j.1
        let mPt : (Fin S.card → Bool) → ({i : Fin n // i ∉ S} → Bool) → Eucl n := fun bs' bi =>
          roundPt (etaVec x) (fun i => if hi : i ∈ S then bs' (eS.symm ⟨i, hi⟩) else bi ⟨i, hi⟩)
        change |∑ bi, wI bi * φ (f (mPt bs bi)) - ∑ bi, wI bi * φ (f (mPt cs bi))| ≤ _
        rw [← Finset.sum_sub_distrib]
        calc |∑ bi, (wI bi * φ (f (mPt bs bi)) - wI bi * φ (f (mPt cs bi)))|
            ≤ ∑ bi, |wI bi * (φ (f (mPt bs bi)) - φ (f (mPt cs bi)))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              apply Finset.sum_congr rfl; intro bi _; rw [mul_sub]
          _ ≤ ∑ bi, wI bi * Real.sqrt (LocalEstimate.hammingDist bs cs : ℝ) := by
              apply Finset.sum_le_sum; intro bi _
              have hw_nn : 0 ≤ ∏ j : {i : Fin n // i ∉ S}, if bi j then p0 j.1 else 1 - p0 j.1 := by
                apply Finset.prod_nonneg; intro j _
                simp only [p0, p_t, j.2, ↓reduceIte]
                by_cases hbj : bi j <;> simp [hbj, Int.fract_nonneg, (Int.fract_lt_one _).le]
              rw [abs_mul, abs_of_nonneg hw_nn, ← map_sub]
              apply mul_le_mul_of_nonneg_left _ hw_nn
              refine (hφ_le _).trans ?_
              have hfl := hf.dist_le_mul (mPt bs bi) (roundPt_mem_intLattice (etaVec x) _) (mPt cs bi) (roundPt_mem_intLattice (etaVec x) _)
              simp only [dist_eq_norm, NNReal.coe_one, one_mul] at hfl
              refine hfl.trans ?_
              have hsq_eq : ‖roundPt (etaVec x) (fun i => if hi : i ∈ S then bs (eS.symm ⟨i, hi⟩) else bi ⟨i, hi⟩) -
                  roundPt (etaVec x) (fun i => if hi : i ∈ S then cs (eS.symm ⟨i, hi⟩) else bi ⟨i, hi⟩)‖ ^ 2 =
                  (LocalEstimate.hammingDist bs cs : ℝ) := by
                rw [roundPt_dist_sq_eq_hamming]
                congr 1
                unfold LocalEstimate.hammingDist
                apply Finset.card_bij (fun i hi => eS.symm ⟨i, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  by_contra hni; simp [hni] at hi⟩)
                · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  by_cases hS : i ∈ S
                  · simpa [hS] using hi
                  · simp [hS] at hi
                · intro i hi j hj hij
                  have := congr_arg (fun k => (eS k).1) hij
                  simpa using this
                · intro k hk
                  refine ⟨(eS k).1, ?_, by simp⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                  simpa [(eS k).2] using hk
              rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq]
          _ = Real.sqrt (LocalEstimate.hammingDist bs cs : ℝ) := by
              rw [← Finset.sum_mul, hsum_eq, one_mul]
      calc (gS bs - gS cs) ^ 2
          = |gS bs - gS cs| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt (LocalEstimate.hammingDist bs cs : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (LocalEstimate.hammingDist bs cs : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    -- Rewrite φ d = ∑ k : Fin S.card, p' (eS k) * (μ₁(k) - μ₀(k))
    have hφd_eq : φ d = ∑ k : Fin S.card, p' (eS k).1 *
        (LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k true)) -
         LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k false))) := by
      dsimp only [d]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_attach S, show S.attach = Finset.univ from rfl, ← Equiv.sum_comp eS]
      apply Finset.sum_congr rfl; intro k _
      set i := (eS k).1
      have hiS : i ∈ S := (eS k).2
      -- Split b : Fin n → Bool into (bs, bi) via equiv
      let eqvB : (Fin S.card → Bool) × ({j : Fin n // j ∉ S} → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun ⟨bs, bi⟩ j => if hj : j ∈ S then bs (eS.symm ⟨j, hj⟩) else bi ⟨j, hj⟩
          invFun := fun b => (fun m => b (eS m).1, fun j => b j.1)
          left_inv := fun ⟨bs, bi⟩ => by
            ext m
            · simp [(eS m).2]
            · simp [m.2]
          right_inv := fun b => by
            ext j; by_cases hj : j ∈ S <;> simp [hj] }
      rw [← Equiv.sum_comp eqvB, Fintype.sum_prod_type]
      have hfac_w : ∀ (bs : Fin S.card → Bool) (bi : {j : Fin n // j ∉ S} → Bool),
          (if eqvB (bs, bi) i then p' i else -p' i) *
            ∏ j ∈ Finset.univ.erase i, (if eqvB (bs, bi) j then p0 j else 1 - p0 j) =
          p' i * ((if bs k then (1 : ℝ) else -1) *
            (∏ m ∈ Finset.univ.erase k, if bs m then pS m else 1 - pS m) *
            (∏ j : {j : Fin n // j ∉ S}, if bi j then p0 j.1 else 1 - p0 j.1)) := by
        intro bs bi
        have hbi_k : eqvB (bs, bi) i = bs k := by simp [eqvB, i, hiS]
        rw [hbi_k]
        have hprod_split : ∏ j ∈ Finset.univ.erase i, (if eqvB (bs, bi) j then p0 j else 1 - p0 j) =
            (∏ m ∈ Finset.univ.erase k, if bs m then pS m else 1 - pS m) *
            (∏ j : {j : Fin n // j ∉ S}, if bi j then p0 j.1 else 1 - p0 j.1) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (· ∈ S)]
          congr 1
          · refine Finset.prod_bij (fun j hj => eS.symm ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
              rw [Finset.mem_erase]
              refine ⟨fun h => hj.1 (by have := congr_arg (fun m => (eS m).1) h; simpa [i] using this),
                Finset.mem_univ _⟩
            · intro j1 hj1 j2 hj2 heq
              have := congr_arg (fun m => (eS m).1) heq
              simpa using this
            · intro m hm
              have hne : m ≠ k := Finset.ne_of_mem_erase hm
              refine ⟨(eS m).1, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
              exact ⟨fun h => hne (eS.injective (Subtype.ext h)), (eS m).2⟩
            · intro j hj
              have hjS : j ∈ S := (Finset.mem_filter.mp hj).2
              simp [eqvB, pS, hjS]
          · refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : Fin n // j ∉ S})) ?_ ?_ ?_ ?_
            · intro j _; exact Finset.mem_univ _
            · intro j1 _ j2 _ heq; exact congr_arg Subtype.val heq
            · intro j _
              refine ⟨j.1, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
              exact ⟨fun h => j.2 (h ▸ hiS), j.2⟩
            · intro j hj
              have hnj : j ∉ S := (Finset.mem_filter.mp hj).2
              simp [eqvB, hnj]
        rw [hprod_split]
        by_cases hbk : bs k <;> simp [hbk] <;> ring
      -- Pull p' i and factor out gS
      calc ∑ bs : Fin S.card → Bool, ∑ bi : {j : Fin n // j ∉ S} → Bool,
              (if eqvB (bs, bi) i then p' i else -p' i) *
              (∏ j ∈ Finset.univ.erase i, if eqvB (bs, bi) j then p0 j else 1 - p0 j) *
              φ (f (roundPt (etaVec x) (eqvB (bs, bi))))
          = p' i * ∑ bs : Fin S.card → Bool,
              ((if bs k then (1 : ℝ) else -1) *
                ∏ m ∈ Finset.univ.erase k, if bs m then pS m else 1 - pS m) * gS bs := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bs _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro bi _
            rw [hfac_w bs bi]; dsimp only [eqvB]; simp only [Equiv.coe_fn_mk]; ring
        _ = p' i * (LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k true)) -
              LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k false))) := by
            congr 1
            have h1 := LocalEstimate.bernExpect_mul_zeta_eq_diff hpS0 hpS1 gS k
            have hrew : LocalEstimate.bernExpect pS (fun bs => gS bs * LocalEstimate.zeta pS k bs) =
                Real.sqrt (pS k * (1 - pS k)) *
                ∑ bs : Fin S.card → Bool,
                  ((if bs k then (1 : ℝ) else -1) *
                    ∏ m ∈ Finset.univ.erase k, if bs m then pS m else 1 - pS m) * gS bs := by
              unfold LocalEstimate.bernExpect
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro bs _
              unfold LocalEstimate.bernWeight LocalEstimate.zeta
              rw [← Finset.mul_prod_erase Finset.univ (fun m => if bs m then pS m else 1 - pS m) (Finset.mem_univ k)]
              have hpos : 0 < pS k * (1 - pS k) := mul_pos (hpS0 k) (sub_pos.mpr (hpS1 k))
              have hsq := Real.mul_self_sqrt hpos.le
              have hne : Real.sqrt (pS k * (1 - pS k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              by_cases hbk : bs k
              · simp only [hbk, ↓reduceIte]
                field_simp [hne]; rw [Real.sq_sqrt hpos.le]; ring
              · simp only [hbk, Bool.false_eq_true, ↓reduceIte]
                field_simp [hne]; rw [Real.sq_sqrt hpos.le]; ring
            rw [hrew] at h1
            have hpos : 0 < pS k * (1 - pS k) := mul_pos (hpS0 k) (sub_pos.mpr (hpS1 k))
            have hne : Real.sqrt (pS k * (1 - pS k)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            exact mul_left_cancel₀ hne h1.symm
    -- Now apply Cauchy-Schwarz + bernoulli_cube_grad_sq_le!
    have hgrad := LocalEstimate.bernoulli_cube_grad_sq_le hpS0 hpS1 gS hgS_lip
    have hcs_sq : (φ d) ^ 2 ≤ (4 * Real.pi ^ 2 * Real.sqrt (S.card : ℝ)) * ‖v‖ ^ 2 := by
      rw [hφd_eq]
      have hfactor : ∀ k : Fin S.card,
          p' (eS k).1 *
            (LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k true)) -
             LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k false))) =
          (2 * Real.pi * Real.sqrt (pS k * (1 - pS k)) *
            (LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k true)) -
             LocalEstimate.bernExpect pS (fun bs => gS (Function.update bs k false)))) *
          v (eS k).1 := by
        intro k
        have hi : (eS k).1 ∈ S := (eS k).2
        simp only [p', hi, ↓reduceIte, pS, p0, p_t]
        rw [etaDeriv_eq_sqrt (x (eS k).1)]
        ring
      simp_rw [hfactor]
      calc (∑ k : Fin S.card, _ * v (eS k).1) ^ 2
          ≤ (∑ k : Fin S.card, (2 * Real.pi * Real.sqrt (pS k * (1 - pS k)) * _) ^ 2) *
              (∑ k : Fin S.card, (v (eS k).1) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (4 * Real.pi ^ 2 * Real.sqrt (S.card : ℝ)) * ‖v‖ ^ 2 := by
            apply mul_le_mul hgrad _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ k : Fin S.card, (v (eS k).1) ^ 2
                = ∑ i ∈ S, (v i) ^ 2 := by
                  rw [← Finset.sum_attach S]
                  exact Equiv.sum_comp eS (fun i => (v i.1) ^ 2)
              _ ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
              _ = ∑ i : Fin n, ‖v i‖ ^ 2 := by simp [Real.norm_eq_abs]
    have hcard_le : Real.sqrt (S.card : ℝ) ≤ 4 * distLattice n x := by
      have h1 : (S.card : ℝ) ≤ (4 * distLattice n x) ^ 2 := by
        have := activeCoords_card_le x
        dsimp only [S]; nlinarith
      have hdnn := distLattice_nonneg n x
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hfinal_sq : (φ d) ^ 2 ≤ (4 * Real.pi * Real.sqrt (distLattice n x) * ‖v‖) ^ 2 := by
      calc (φ d) ^ 2
          ≤ (4 * Real.pi ^ 2 * Real.sqrt (S.card : ℝ)) * ‖v‖ ^ 2 := hcs_sq
        _ ≤ (4 * Real.pi ^ 2 * (4 * distLattice n x)) * ‖v‖ ^ 2 := by gcongr
        _ = (4 * Real.pi * Real.sqrt (distLattice n x) * ‖v‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (distLattice_nonneg n x)]; ring
    have hd_eq : ‖d‖ = φ d := hφ_d.symm
    have : |φ d| ≤ 4 * Real.pi * Real.sqrt (distLattice n x) * ‖v‖ :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
    exact le_trans (le_abs_self _) this

end EuclideanLattice
end ModuleUpperBound

/-! ==== Module 11/18: EuclideanLattice/Gluing.lean ==== -/
section ModuleGluing
open MeasureTheory Filter Topology Real

namespace EuclideanLattice

/-! ### 1. Moments of `|⟪w, v⟫|` under the standard nD Gaussian -/

private lemma integral_rpow_mul_gaussPDF1_eq_coord {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    ∫ w : Eucl n, g (w ⟨0, hn⟩) * gaussPDF n w = ∫ t : ℝ, g t * gaussPDF1 t := by
  cases n with
  | zero => omega
  | succ m =>
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
    have heq : (fun w : Eucl (m + 1) => g (w ⟨0, hn⟩) * gaussPDF (m + 1) w) =
        fun w => g ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm w 0) *
          ∏ i : Fin (m + 1), gaussPDF1 ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm w i) := by
      ext w; rfl
    rw [heq, hmp.integral_comp' (g := fun y : Fin (m + 1) → ℝ => g (y 0) * ∏ i : Fin (m + 1), gaussPDF1 (y i))]
    have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    rw [← hsplit.integral_comp' (g := fun y : Fin (m + 1) → ℝ => g (y 0) * ∏ i : Fin (m + 1), gaussPDF1 (y i))]
    have hfun : (fun p : ℝ × (Fin m → ℝ) =>
        g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p 0) *
        ∏ i : Fin (m + 1), gaussPDF1 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p i)) =
        fun p : ℝ × (Fin m → ℝ) =>
          (g p.1 * gaussPDF1 p.1) * ∏ j : Fin m, gaussPDF1 (p.2 j) := by
      ext ⟨t, y⟩
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [Fin.prod_univ_succ]
      simp
      ring
    rw [hfun, show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
      integral_prod_mul (f := fun t : ℝ => g t * gaussPDF1 t)
        (g := fun y : Fin m → ℝ => ∏ j : Fin m, gaussPDF1 (y j))]
    have hrest : ∫ y : Fin m → ℝ, ∏ j : Fin m, gaussPDF1 (y j) = 1 := by
      rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ => volume) from rfl, integral_fintype_prod_eq_prod]
      simp [integral_gaussPDF1]
    rw [hrest, mul_one]

lemma integral_abs_inner_sq_mul_gaussPDF {n : ℕ} (hn : 0 < n) {v : Eucl n} (hv : ‖v‖ = 1) :
    ∫ w : Eucl n, (inner ℝ w v) ^ 2 * gaussPDF n w = 1 := by
  rcases exists_isometry_mapping_e0 hn hv with ⟨U, hU⟩
  have hcomp := integral_gaussPDF_comp_isometry U (fun w : Eucl n => (inner ℝ w v) ^ 2)
  simp only [smul_eq_mul] at hcomp
  have hrew : (fun w : Eucl n => gaussPDF n w * (inner ℝ (U w) v) ^ 2) =
      fun w => (w ⟨0, hn⟩) ^ 2 * gaussPDF n w := by
    ext w
    rw [← hU, LinearIsometryEquiv.inner_map_map]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm]
  rw [show (fun w : Eucl n => gaussPDF n w * (inner ℝ w v) ^ 2) =
      fun w => (inner ℝ w v) ^ 2 * gaussPDF n w from funext fun w => mul_comm _ _] at hcomp
  rw [← hcomp, hrew]
  rw [integral_rpow_mul_gaussPDF1_eq_coord hn (fun t => t ^ 2), integral_sq_mul_gaussPDF1]

lemma integral_abs_inner_rpow_three_halves_mul_gaussPDF_le_one {n : ℕ} (hn : 0 < n)
    {v : Eucl n} (hv : ‖v‖ = 1) :
    ∫ w : Eucl n, |inner ℝ w v| ^ (3 / 2 : ℝ) * gaussPDF n w ≤ 1 := by
  rcases exists_isometry_mapping_e0 hn hv with ⟨U, hU⟩
  have hcomp := integral_gaussPDF_comp_isometry U
    (fun w : Eucl n => |inner ℝ w v| ^ (3 / 2 : ℝ))
  simp only [smul_eq_mul] at hcomp
  have hrew : (fun w : Eucl n => gaussPDF n w * |inner ℝ (U w) v| ^ (3 / 2 : ℝ)) =
      fun w => |w ⟨0, hn⟩| ^ (3 / 2 : ℝ) * gaussPDF n w := by
    ext w
    rw [← hU, LinearIsometryEquiv.inner_map_map]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm]
  rw [show (fun w : Eucl n => gaussPDF n w * |inner ℝ w v| ^ (3 / 2 : ℝ)) =
      fun w => |inner ℝ w v| ^ (3 / 2 : ℝ) * gaussPDF n w from funext fun w => mul_comm _ _] at hcomp
  rw [← hcomp, hrew]
  rw [integral_rpow_mul_gaussPDF1_eq_coord hn (fun t => |t| ^ (3 / 2 : ℝ))]
  exact integral_rpow_three_halves_mul_gaussPDF1_le_one

lemma integrable_abs_inner_sq_mul_gaussPDF {n : ℕ} {v : Eucl n} (hv : ‖v‖ = 1) :
    Integrable (fun w : Eucl n => (inner ℝ w v) ^ 2 * gaussPDF n w) volume := by
  have hbound := integrable_norm_pow_exp_neg_div_four n 2
  refine (hbound.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ ^ n)).mono' ?_ ?_
  · exact ((continuous_id.inner continuous_const).pow 2 |>.mul (gaussPDF_continuous n)).aestronglyMeasurable
  · filter_upwards with w
    have hg_nn : 0 ≤ gaussPDF n w := (gaussPDF_pos n w).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hg_nn), gaussPDF_eq_exp]
    have hcs : (inner ℝ w v) ^ 2 ≤ ‖w‖ ^ 2 := by
      have := abs_real_inner_le_norm w v
      rw [hv, mul_one] at this
      have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr this
      rwa [sq_abs] at hsq
    have hexp : Real.exp (-‖w‖ ^ 2 / 2) ≤ Real.exp (-‖w‖ ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg ‖w‖]
    have hpos_c : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ n := by positivity
    calc (inner ℝ w v) ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖w‖ ^ 2 / 2))
        ≤ ‖w‖ ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖w‖ ^ 2 / 4)) := by
          gcongr
      _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ n * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 4)) := by ring

lemma integrable_abs_inner_rpow_three_halves_mul_gaussPDF {n : ℕ}
    {v : Eucl n} (hv : ‖v‖ = 1) :
    Integrable (fun w : Eucl n => |inner ℝ w v| ^ (3 / 2 : ℝ) * gaussPDF n w) volume := by
  refine (integral_gaussPDF_integrable n |>.add (integrable_abs_inner_sq_mul_gaussPDF hv)).mono' ?_ ?_
  · exact ((continuous_abs.comp (continuous_id.inner continuous_const)).rpow_const
      (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2)) |>.mul (gaussPDF_continuous n)).aestronglyMeasurable
  · filter_upwards with w
    have hg_nn : 0 ≤ gaussPDF n w := (gaussPDF_pos n w).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hg_nn)]
    set t := inner ℝ w v
    have hle : |t| ^ (3 / 2 : ℝ) ≤ 1 + t ^ 2 := by
      by_cases h1 : |t| ≤ 1
      · calc |t| ^ (3 / 2 : ℝ) ≤ 1 ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
          _ = 1 := Real.one_rpow _
          _ ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
      · push Not at h1
        calc |t| ^ (3 / 2 : ℝ) ≤ |t| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
          _ = t ^ 2 := by norm_cast; exact sq_abs t
          _ ≤ 1 + t ^ 2 := by linarith
    calc |t| ^ (3 / 2 : ℝ) * gaussPDF n w
        ≤ (1 + t ^ 2) * gaussPDF n w := mul_le_mul_of_nonneg_right hle hg_nn
      _ = gaussPDF n w + t ^ 2 * gaussPDF n w := by ring
where
  integral_gaussPDF_integrable (n : ℕ) : Integrable (gaussPDF n) volume := by
    have h := integrable_exp_neg_norm_sq_div_four n
    refine (h.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ ^ n)).mono' (gaussPDF_continuous n).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (gaussPDF_pos n w).le, gaussPDF_eq_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])) (by positivity)

/-! ### 2. Sparse directional derivative bound for `G_σ = gaussSmooth σ (Phi f)` -/

theorem gaussSmooth_Phi_hasDerivAt_line_norm_le {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    {σ : ℝ} (hσ : 0 < σ) (z u : Eucl n) (S : Finset (Fin n))
    (hsupp : ∀ i ∉ S, u i = 0) {a : ℕ} (ha : S.card ≤ a) :
    ∃ d : Y, HasDerivAt (fun t : ℝ => gaussSmooth σ (Phi f) (z + t • u)) d 0 ∧
      ‖d‖ ≤ (1 + (a : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt σ) * ‖u‖ := by
  by_cases hu0 : u = 0
  · refine ⟨0, ?_, by simp [hu0]⟩
    have : (fun t : ℝ => gaussSmooth σ (Phi f) (z + t • u)) = fun _ => gaussSmooth σ (Phi f) z := by
      ext t; simp [hu0]
    rw [this]; exact hasDerivAt_const 0 _
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hn : 0 < n := by
      by_contra h
      push Not at h
      interval_cases n
      exact hu0 (Subsingleton.elim u 0)
    let v : Eucl n := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_supp : ∀ i ∉ S, v i = 0 := by
      intro i hi; simp [v, hsupp i hi]
    have hd_v := hasDerivAt_gaussSmooth_line (Phi_lipschitz hf) hσ z hv
    set d_v := σ⁻¹ • ∫ w : Eucl n, (inner ℝ w v * gaussPDF n w) •
      (Phi f (z + σ • w) - Phi f (z + σ • (w - inner ℝ w v • v)))
    have hd_u : HasDerivAt (fun t : ℝ => gaussSmooth σ (Phi f) (z + t • u)) (‖u‖ • d_v) 0 := by
      have hlin : (fun t : ℝ => gaussSmooth σ (Phi f) (z + t • u)) =
          fun t => gaussSmooth σ (Phi f) (z + (t * ‖u‖) • v) := by
        ext t; congr 1; simp [v, smul_smul, mul_assoc, mul_inv_cancel₀ hu_pos.ne']
      rw [hlin]
      have hlin_d : HasDerivAt (fun t : ℝ => t * ‖u‖) ‖u‖ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖u‖
      have hcomp := HasDerivAt.scomp (0 : ℝ) (by simpa [zero_mul] using hd_v) hlin_d
      simpa [Function.comp_def] using hcomp
    refine ⟨‖u‖ • d_v, hd_u, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hu_pos.le, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hu_pos.le
    -- Bound ‖d_v‖
    dsimp only [d_v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    have hnorm_int : ‖∫ w : Eucl n, (inner ℝ w v * gaussPDF n w) •
        (Phi f (z + σ • w) - Phi f (z + σ • (w - inner ℝ w v • v)))‖ ≤
        ∫ w : Eucl n, (σ * (inner ℝ w v) ^ 2 + (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ *
          |inner ℝ w v| ^ (3 / 2 : ℝ)) * gaussPDF n w := by
      refine norm_integral_le_of_norm_le ?_ ?_
      · refine ((integrable_abs_inner_sq_mul_gaussPDF hv).const_mul σ |>.add
          ((integrable_abs_inner_rpow_three_halves_mul_gaussPDF hv).const_mul
            ((a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ))).congr ?_
        filter_upwards with w; dsimp only [Pi.add_apply]; ring
      · filter_upwards with w
        set r := σ * inner ℝ w v
        have hdiff_eq : (z + σ • w) - (z + σ • (w - inner ℝ w v • v)) = r • v := by
          simp [r, smul_sub, smul_smul]
        have hsparse := Phi_sparse_sub_le hf (z + σ • w) (z + σ • (w - inner ℝ w v • v)) S
          (fun i hi => by
            have := congr_arg (fun y : Eucl n => y i) hdiff_eq
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hv_supp i hi, mul_zero] at this
            linarith) ha
        have hnorm_diff : ‖(z + σ • w) - (z + σ • (w - inner ℝ w v • v))‖ = |r| := by
          rw [hdiff_eq, norm_smul, hv, mul_one, Real.norm_eq_abs]
        rw [hnorm_diff] at hsparse
        have hg_nn : 0 ≤ gaussPDF n w := (gaussPDF_pos n w).le
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_nn]
        calc |inner ℝ w v| * gaussPDF n w *
              ‖Phi f (z + σ • w) - Phi f (z + σ • (w - inner ℝ w v • v))‖
            ≤ |inner ℝ w v| * gaussPDF n w * (|r| + (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt |r|) := by
              gcongr
          _ = (σ * (inner ℝ w v) ^ 2 + (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ *
                |inner ℝ w v| ^ (3 / 2 : ℝ)) * gaussPDF n w := by
              have habs_r : |r| = σ * |inner ℝ w v| := by
                simp [r, abs_mul, abs_of_pos hσ]
              rw [habs_r, Real.sqrt_mul hσ.le]
              have hsq_t : |inner ℝ w v| * |inner ℝ w v| = (inner ℝ w v) ^ 2 := by
                rw [← sq, sq_abs]
              have h32 : |inner ℝ w v| * Real.sqrt |inner ℝ w v| = |inner ℝ w v| ^ (3 / 2 : ℝ) := by
                rw [Real.sqrt_eq_rpow]
                conv_lhs => arg 1; rw [← Real.rpow_one |inner ℝ w v|]
                rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num)]
                norm_num
              calc |inner ℝ w v| * gaussPDF n w *
                    (σ * |inner ℝ w v| + (a : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt σ * Real.sqrt |inner ℝ w v|))
                  = (σ * (|inner ℝ w v| * |inner ℝ w v|) +
                      (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ * (|inner ℝ w v| * Real.sqrt |inner ℝ w v|)) *
                      gaussPDF n w := by ring
                _ = _ := by rw [hsq_t, h32]
    calc σ⁻¹ * ‖∫ w : Eucl n, (inner ℝ w v * gaussPDF n w) •
            (Phi f (z + σ • w) - Phi f (z + σ • (w - inner ℝ w v • v)))‖
        ≤ σ⁻¹ * ∫ w : Eucl n, (σ * (inner ℝ w v) ^ 2 + (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ *
            |inner ℝ w v| ^ (3 / 2 : ℝ)) * gaussPDF n w := by gcongr
      _ = σ⁻¹ * (σ * (∫ w : Eucl n, (inner ℝ w v) ^ 2 * gaussPDF n w) +
            (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ *
              (∫ w : Eucl n, |inner ℝ w v| ^ (3 / 2 : ℝ) * gaussPDF n w)) := by
            congr 1
            have h1 := (integrable_abs_inner_sq_mul_gaussPDF hv).const_mul σ
            have h2 := (integrable_abs_inner_rpow_three_halves_mul_gaussPDF hv).const_mul
              ((a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ)
            rw [show (fun w : Eucl n => (σ * (inner ℝ w v) ^ 2 +
                (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ * |inner ℝ w v| ^ (3 / 2 : ℝ)) * gaussPDF n w) =
                fun w => σ * ((inner ℝ w v) ^ 2 * gaussPDF n w) +
                  ((a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ) * (|inner ℝ w v| ^ (3 / 2 : ℝ) * gaussPDF n w)
              from funext fun w => by ring]
            rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
      _ ≤ σ⁻¹ * (σ * 1 + (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt σ * 1) := by
            have hsq1 := integral_abs_inner_sq_mul_gaussPDF hn hv
            have h32 := integral_abs_inner_rpow_three_halves_mul_gaussPDF_le_one hn hv
            rw [hsq1]; gcongr
      _ = 1 + (a : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt σ := by
            have hsq_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
            have hmul : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
            field_simp [hσ.ne', hsq_pos.ne']
            linear_combination (a : ℝ) ^ (1 / 4 : ℝ) * hmul

/-! ### 3. Smooth directional derivative bound `\eqref{eq:smooth}` for `H_σ` -/

theorem extH_hasDerivAt_line_norm_le {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    {σ : ℝ} (hσ : 0 < σ) (x v : Eucl n) :
    ∃ d : Y, HasDerivAt (fun t : ℝ => extH σ f (x + t • v)) d 0 ∧
      ‖d‖ ≤ Real.pi * (1 + 2 * Real.sqrt (distLattice n x / σ)) * ‖v‖ := by
  let S : Finset (Fin n) := activeCoords x
  let u : Eucl n := WithLp.toLp 2 fun i => if i ∈ S then etaDeriv (x i) * v i else 0
  have hu_supp : ∀ i ∉ S, u i = 0 := by
    intro i hi; simp [u, hi]
  have hu_norm : ‖u‖ ≤ Real.pi * ‖v‖ := by
    have hsq : ‖u‖ ^ 2 ≤ (Real.pi * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      simp only [u, Real.norm_eq_abs, sq_abs]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, mul_pow]
        have hderiv_le : |etaDeriv (x i)| ≤ Real.pi := by
          rw [abs_of_nonneg (etaDeriv_nonneg _)]
          exact etaDeriv_le_pi _
        have hsq_le : (etaDeriv (x i)) ^ 2 ≤ Real.pi ^ 2 := by
          exact (sq_le_sq₀ (etaDeriv_nonneg _) Real.pi_pos.le).mpr
            (by simpa [abs_of_nonneg (etaDeriv_nonneg _)] using hderiv_le)
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      · simp only [hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  -- G_σ is globally √n-Lipschitz
  have hG_lip : LipschitzWith ⟨Real.sqrt n, Real.sqrt_nonneg _⟩ (gaussSmooth σ (Phi f)) :=
    gaussSmooth_lipschitz (Phi_lipschitz hf) σ
  -- Show extH σ f (x + t • v) - G_σ (etaVec x + t • u) = o(t)
  have hdiff_le : ∀ t : ℝ,
      ‖extH σ f (x + t • v) - gaussSmooth σ (Phi f) (etaVec x + t • u)‖ ≤
        Real.sqrt n * ‖etaVec (x + t • v) - (etaVec x + t • u)‖ := by
    intro t
    have h := hG_lip.dist_le_mul (etaVec (x + t • v)) (etaVec x + t • u)
    change ‖gaussSmooth σ (Phi f) (etaVec (x + t • v)) - gaussSmooth σ (Phi f) (etaVec x + t • u)‖ ≤ _
    rw [← dist_eq_norm]
    exact h.trans_eq (by rw [dist_eq_norm]; rfl)
  have heta_o : (fun t : ℝ => etaVec (x + t • v) - (etaVec x + t • u)) =o[nhds 0] (fun t => t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcoord : ∀ i : Fin n,
        ∀ᶠ t : ℝ in nhds 0,
          |eta (x i + t * v i) - (eta (x i) + t * (if i ∈ S then etaDeriv (x i) * v i else 0))| ≤
            (c / Real.sqrt (max n 1 : ℝ)) * |t| := by
      intro i
      have hci : 0 < c / Real.sqrt (max n 1 : ℝ) := div_pos hc (Real.sqrt_pos.mpr (by positivity))
      by_cases hi : i ∈ S
      · have hlin : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
        have hη : HasDerivAt eta (etaDeriv (x i)) (x i + 0 * v i) := by simpa using eta_hasDerivAt (x i)
        have hd := hη.comp (0 : ℝ) hlin
        have hlo : (fun t : ℝ => eta (x i + t * v i) - (eta (x i) + t * (etaDeriv (x i) * v i))) =o[nhds 0]
            (fun t => t) := by
          have := hd.isLittleO
          simpa [smul_eq_mul, mul_comm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have h := Asymptotics.isLittleO_iff.mp hlo hci
        filter_upwards [h] with t ht
        simpa [hi, Real.norm_eq_abs] using ht
      · have hlo := eta_sub_isLittleO_of_inactive (x := x i) (v := v i) (by
          intro h0; by_contra h1; push Not at h1; exact hi (by simp [S, activeCoords, h0]))
        have h := Asymptotics.isLittleO_iff.mp hlo hci
        filter_upwards [h] with t ht
        simpa [hi, Real.norm_eq_abs] using ht
    have hall : ∀ᶠ t : ℝ in nhds 0, ∀ i : Fin n,
        |eta (x i + t * v i) - (eta (x i) + t * (if i ∈ S then etaDeriv (x i) * v i else 0))| ≤
          (c / Real.sqrt (max n 1 : ℝ)) * |t| := Filter.eventually_all.mpr hcoord
    filter_upwards [hall] with t ht
    rw [Real.norm_eq_abs]
    have hsq : ‖etaVec (x + t • v) - (etaVec x + t • u)‖ ^ 2 ≤ (c * |t|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(etaVec (x + t • v) - (etaVec x + t • u)) i‖ ^ 2
          = ∑ i : Fin n, |eta (x i + t * v i) -
              (eta (x i) + t * (if i ∈ S then etaDeriv (x i) * v i else 0))| ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            simp [etaVec, u, Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin n, ((c / Real.sqrt (max n 1 : ℝ)) * |t|) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            exact pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
        _ = (n : ℝ) * (c ^ 2 / (max n 1 : ℝ) * |t| ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_pow, div_pow]
            rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ max (n : ℝ) 1)]
        _ ≤ (c * |t|) ^ 2 := by
            have hle : (n : ℝ) / (max n 1 : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact le_max_left _ _
            have : (n : ℝ) * (c ^ 2 / (max n 1 : ℝ) * |t| ^ 2) =
                ((n : ℝ) / (max n 1 : ℝ)) * (c * |t|) ^ 2 := by ring
            rw [this]
            exact mul_le_of_le_one_left (sq_nonneg _) hle
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have ho : (fun t : ℝ => extH σ f (x + t • v) - gaussSmooth σ (Phi f) (etaVec x + t • u))
      =o[nhds 0] (fun t => t) := by
    refine (Asymptotics.IsBigO.of_bound (Real.sqrt n) (Filter.Eventually.of_forall fun t => ?_)).trans_isLittleO heta_o
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hdiff_le t
  -- Apply sparse directional derivative bound to G_σ at (etaVec x) along u
  rcases gaussSmooth_Phi_hasDerivAt_line_norm_le hf hσ (etaVec x) u S hu_supp (le_refl S.card) with
    ⟨d, hd, hdn⟩
  refine ⟨d, hasDerivAt_of_sub_littleO hd ho, ?_⟩
  have ha_rpow : (S.card : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt (distLattice n x) := by
    have hcard : (S.card : ℝ) ≤ 16 * (distLattice n x) ^ 2 := activeCoords_card_le x
    have h1 : (S.card : ℝ) ^ (1 / 4 : ℝ) ≤ (16 * (distLattice n x) ^ 2) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by norm_num)
    have h2 : (16 * (distLattice n x) ^ 2) ^ (1 / 4 : ℝ) = 2 * Real.sqrt (distLattice n x) := by
      have hd_nn := distLattice_nonneg n x
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hd2 : ((distLattice n x) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (distLattice n x) := by
        rw [Real.sqrt_eq_rpow, show (distLattice n x) ^ 2 = (distLattice n x) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hd_nn]
        norm_num
      rw [h16, hd2]
    linarith
  calc ‖d‖
      ≤ (1 + (S.card : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt σ) * ‖u‖ := hdn
    _ ≤ (1 + 2 * Real.sqrt (distLattice n x) / Real.sqrt σ) * (Real.pi * ‖v‖) := by gcongr
    _ = Real.pi * (1 + 2 * Real.sqrt (distLattice n x / σ)) * ‖v‖ := by
          rw [Real.sqrt_div (distLattice_nonneg n x)]; ring

end EuclideanLattice
end ModuleGluing

/-! ==== Module 12/18: EuclideanLattice/DyadicGlue.lean ==== -/
section ModuleDyadicGlue
open MeasureTheory Filter Topology Real

namespace EuclideanLattice

/-! ### 1. Elementary supremum lemma for global Lipschitz bound along `[0, 1]` -/

lemma norm_sub_le_of_right_lip {Y : Type*} [NormedAddCommGroup Y]
    {g : ℝ → Y} (hg_cont : ContinuousOn g (Set.Icc 0 1)) {L : ℝ} (_hL : 0 ≤ L)
    (hright : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ ε > 0,
      ∃ δ > 0, ∀ s, t < s → s ≤ t + δ → s ≤ 1 → ‖g s - g t‖ ≤ (L + ε) * (s - t)) :
    ‖g 1 - g 0‖ ≤ L := by
  have hε_bound : ∀ ε > 0, ‖g 1 - g 0‖ ≤ L + ε := by
    intro ε hε
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ‖g s - g 0‖ ≤ (L + ε) * s}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ hs => hs.1.2⟩
    let c : ℝ := sSup S
    have hc_ge : 0 ≤ c := le_csSup hS_bdd h0S
    have hc_le : c ≤ 1 := csSup_le hS_ne fun _ hs => hs.1.2
    have hS_closed : IsClosed S := by
      have h2 : ContinuousOn (fun s => ‖g s - g 0‖) (Set.Icc 0 1) :=
        (hg_cont.sub continuousOn_const).norm
      have h3 : ContinuousOn (fun s : ℝ => (L + ε) * s) (Set.Icc 0 1) :=
        continuousOn_const.mul continuousOn_id
      exact (isClosed_Icc.isClosed_le h2 h3)
    have hcS : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hc_eq : c = 1 := by
      by_contra hne
      have hlt : c < 1 := lt_of_le_of_ne hc_le hne
      rcases hright c ⟨hc_ge, hlt⟩ ε hε with ⟨δ, hδ, hstep⟩
      let s : ℝ := min 1 (c + δ)
      have hcs : c < s := lt_min hlt (by linarith)
      have hs1 : s ≤ 1 := min_le_left _ _
      have hsδ : s ≤ c + δ := min_le_right _ _
      have hsS : s ∈ S := by
        refine ⟨⟨by linarith, hs1⟩, ?_⟩
        calc ‖g s - g 0‖
            = ‖(g s - g c) + (g c - g 0)‖ := by congr 1; abel
          _ ≤ ‖g s - g c‖ + ‖g c - g 0‖ := norm_add_le _ _
          _ ≤ (L + ε) * (s - c) + (L + ε) * c := add_le_add (hstep s hcs hsδ hs1) hcS.2
          _ = (L + ε) * s := by ring
      exact absurd (le_csSup hS_bdd hsS) (not_le.mpr hcs)
    have h1S : (1 : ℝ) ∈ S := hc_eq ▸ hcS
    simpa using h1S.2
  by_contra hlt
  push Not at hlt
  have hε : 0 < (‖g 1 - g 0‖ - L) / 2 := by linarith
  have := hε_bound _ hε
  linarith

/-! ### 2. `clamp01` weight function -/

def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma clamp01_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  simp [clamp01, min_eq_right (ht.trans zero_le_one), max_eq_left ht]

lemma clamp01_eq_one_of_ge {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  simp [clamp01, min_eq_left ht]

lemma clamp01_lipschitz (s t : ℝ) : |clamp01 s - clamp01 t| ≤ |s - t| := by
  have h1 : |min 1 s - min 1 t| ≤ |s - t| := by
    rw [abs_le]
    have hst := abs_le.mp (le_refl |s - t|)
    constructor <;> cases le_total 1 s <;> cases le_total 1 t <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  have h2 : |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |min 1 s - min 1 t| := by
    rw [abs_le]
    have hst := abs_le.mp (le_refl |min 1 s - min 1 t|)
    constructor <;> cases le_total 0 (min 1 s) <;> cases le_total 0 (min 1 t) <;>
      simp only [max_eq_left, max_eq_right, *] <;> linarith
  exact h2.trans h1

/-! ### 3. Layer ramp weight `ramp a b d = clamp01 ((d - a) / (b - a))` -/

def ramp (a b d : ℝ) : ℝ := clamp01 ((d - a) / (b - a))

lemma ramp_nonneg (a b d : ℝ) : 0 ≤ ramp a b d := clamp01_nonneg _

lemma ramp_le_one (a b d : ℝ) : ramp a b d ≤ 1 := clamp01_le_one _

lemma ramp_eq_zero_of_le {a b d : ℝ} (hab : a < b) (hd : d ≤ a) : ramp a b d = 0 :=
  clamp01_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma ramp_eq_one_of_ge {a b d : ℝ} (hab : a < b) (hd : b ≤ d) : ramp a b d = 1 :=
  clamp01_eq_one_of_ge ((one_le_div (by linarith)).mpr (by linarith))

lemma ramp_lipschitz {a b : ℝ} (hab : a < b) (d₁ d₂ : ℝ) :
    |ramp a b d₁ - ramp a b d₂| ≤ (b - a)⁻¹ * |d₁ - d₂| := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  calc |ramp a b d₁ - ramp a b d₂|
      ≤ |(d₁ - a) / (b - a) - (d₂ - a) / (b - a)| := clamp01_lipschitz _ _
    _ = |(d₁ - d₂) / (b - a)| := by congr 1; ring
    _ = (b - a)⁻¹ * |d₁ - d₂| := by rw [abs_div, abs_of_pos hpos, div_eq_inv_mul]

/-! ### 4. Scale sequence `scaleSeq` and glued extension `gluedExt` -/

def layerScale (k : ℕ) : ℝ := if k = 0 then 0 else (2 : ℝ) ^ (k - 1)

def layerLeft (D : ℝ) (k : ℕ) : ℝ := if k = 0 then D / 2 else (2 : ℝ) ^ (k - 1) * D

def layerRight (D : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ k * D

lemma layerScale_zero : layerScale 0 = 0 := rfl

lemma layerScale_succ (k : ℕ) : layerScale (k + 1) = (2 : ℝ) ^ k := rfl

lemma layerLeft_lt_right {D : ℝ} (hD : 0 < D) (k : ℕ) : layerLeft D k < layerRight D k := by
  cases k with
  | zero => simp [layerLeft, layerRight]; linarith
  | succ j =>
    simp only [layerLeft, layerRight, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have : 0 < (2 : ℝ) ^ j * D := by positivity
    rw [pow_succ]; linarith

lemma layerRight_eq_left_succ (D : ℝ) (k : ℕ) : layerRight D k = layerLeft D (k + 1) := by
  simp [layerLeft, layerRight]

/-- Finite-sum representation of the dyadic glued extension:
`gluedExt n f x = H_0(x) + ∑ k ∈ Finset.range n, ramp (layerLeft D k) (layerRight D k) (d x) • (H_{layerScale (k+1)}(x) - H_{layerScale k}(x))`.
Since `d(x) ≤ √n / 2 ≤ 2^n * n^{1/3}` for all `n ≥ 1`, `n` layers always suffice! -/
def gluedExt (n : ℕ) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Eucl n → Y) (x : Eucl n) : Y :=
  let D : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  extH 0 f x + ∑ k ∈ Finset.range n,
    ramp (layerLeft D k) (layerRight D k) (distLattice n x) •
      (extH (layerScale (k + 1)) f x - extH (layerScale k) f x)

lemma gluedExt_eq_self_of_mem_intLattice {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : Eucl n → Y) {x : Eucl n} (hx : x ∈ intLattice n) :
    gluedExt n f x = f x := by
  unfold gluedExt; dsimp only
  have hd : distLattice n x = 0 := distLattice_eq_zero_of_mem hx
  rw [hd]
  have hsum : ∑ k ∈ Finset.range n,
      ramp (layerLeft ((n : ℝ) ^ (1 / 3 : ℝ)) k) (layerRight ((n : ℝ) ^ (1 / 3 : ℝ)) k) 0 •
        (extH (layerScale (k + 1)) f x - extH (layerScale k) f x) = 0 := by
    apply Finset.sum_eq_zero; intro k _
    have hD_nn : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hn : n = 0
    · subst hn; simp at *
    · have hD : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have ha_nn : 0 ≤ layerLeft ((n : ℝ) ^ (1 / 3 : ℝ)) k := by
        cases k <;> simp [layerLeft] <;> positivity
      rw [ramp_eq_zero_of_le (layerLeft_lt_right hD k) ha_nn, zero_smul]
  rw [hsum, add_zero, extH_zero]
  exact extP_eq_self_of_mem_intLattice f hx

lemma gluedExt_continuous {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n)) :
    Continuous (gluedExt n f) := by
  unfold gluedExt
  refine (extH_continuous hf 0).add (continuous_finsetSum _ fun k _ => ?_)
  have hramp_cont : Continuous (fun x : Eucl n =>
      ramp (layerLeft ((n : ℝ) ^ (1 / 3 : ℝ)) k) (layerRight ((n : ℝ) ^ (1 / 3 : ℝ)) k) (distLattice n x)) := by
    have hc01 : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
    exact (hc01.comp ((continuous_id.sub continuous_const).div_const _)).comp
      (distLattice_lipschitz n).continuous
  exact hramp_cont.smul ((extH_continuous hf _).sub (extH_continuous hf _))

lemma distLattice_le_sqrt_div_two {n : ℕ} (x : Eucl n) :
    distLattice n x ≤ Real.sqrt n / 2 := by
  have hsq : (distLattice n x) ^ 2 ≤ (Real.sqrt n / 2) ^ 2 := by
    unfold distLattice
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : Fin n, (distInt1D (x i)) ^ 2
        ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          have hle : distInt1D (x i) ≤ 1 / 2 := by
            unfold distInt1D
            exact abs_sub_round (x i)
          exact pow_le_pow_left₀ (distInt1D_nonneg _) hle 2
      _ = (n : ℝ) / 2 ^ 2 := by simp; ring
  exact (sq_le_sq₀ (distLattice_nonneg n x) (by positivity)).mp hsq

lemma sqrt_div_two_le_layerRight {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n / 2 ≤ layerRight ((n : ℝ) ^ (1 / 3 : ℝ)) (n - 1) := by
  unfold layerRight
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : Real.sqrt n / 2 ≤ (n : ℝ) := by
    have : Real.sqrt n ≤ (n : ℝ) := by
      have hsq : (Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hn_pos.le).mp hsq
    linarith
  have h2 : (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h3 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    have h4 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    by_cases hn2 : n ≤ 2
    · interval_cases n
      · norm_num
      · calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one _
          _ = (2 : ℝ) ^ (2 - 1) := by norm_num
    · have hnat3 : n ≤ 2 ^ (n - 1) := by
        have : ∀ m, 3 ≤ m → m ≤ 2 ^ (m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            by_cases hk : 3 ≤ k
            · have hih := ih hk
              have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
                ring
              simp only [Nat.add_sub_cancel]; omega
            · have hk2 : k = 2 := by omega
              subst hk2; norm_num
        exact this n (by omega)
      have hreal : (n : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast hnat3
      linarith
  calc Real.sqrt n / 2 ≤ (n : ℝ) := h1
    _ = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := h2
    _ ≤ (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ (1 / 3 : ℝ) := by gcongr

/-! ### 5. Telescoping identity on each layer and global Lipschitz bound -/

lemma gluedExt_eq_in_layer {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Eucl n → Y) (x : Eucl n) (hn : 1 ≤ n) :
    let D : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    let d : ℝ := distLattice n x
    (d ≤ D / 2 ∧ gluedExt n f x = extH 0 f x) ∨
    (∃ k < n, layerLeft D k ≤ d ∧ d ≤ layerRight D k ∧
      gluedExt n f x =
        extH (layerScale k) f x +
          ramp (layerLeft D k) (layerRight D k) d •
            (extH (layerScale (k + 1)) f x - extH (layerScale k) f x)) := by
  intro D d
  have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  by_cases hd0 : d ≤ D / 2
  · left
    refine ⟨hd0, ?_⟩
    unfold gluedExt; dsimp only
    change extH 0 f x + ∑ k ∈ Finset.range n, ramp (layerLeft D k) (layerRight D k) d • (extH (layerScale (k + 1)) f x - extH (layerScale k) f x) = _
    have hsum : ∑ k ∈ Finset.range n,
        ramp (layerLeft D k) (layerRight D k) d •
          (extH (layerScale (k + 1)) f x - extH (layerScale k) f x) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hle : d ≤ layerLeft D k := by
        cases k with
        | zero => exact hd0
        | succ j =>
          simp only [layerLeft, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
      rw [ramp_eq_zero_of_le (layerLeft_lt_right hD k) hle, zero_smul]
    rw [hsum, add_zero]
  · right
    push Not at hd0
    have hd_max : d ≤ layerRight D (n - 1) :=
      (distLattice_le_sqrt_div_two x).trans (sqrt_div_two_le_layerRight hn)
    -- Find smallest k < n with d ≤ layerRight D k
    have hex : ∃ k, k < n ∧ d ≤ layerRight D k := ⟨n - 1, by omega, hd_max⟩
    let k0 := Nat.find hex
    have hk0_lt : k0 < n := (Nat.find_spec hex).1
    have hk0_hi : d ≤ layerRight D k0 := (Nat.find_spec hex).2
    have hk0_lo : layerLeft D k0 ≤ d := by
      cases hk : k0 with
      | zero => simpa [layerLeft] using hd0.le
      | succ j =>
        have hj_not : ¬(j < n ∧ d ≤ layerRight D j) := Nat.find_min hex (by omega)
        have hj_lt : j < n := by omega
        have hgt : layerRight D j < d := lt_of_not_ge (fun h => hj_not ⟨hj_lt, h⟩)
        rw [← layerRight_eq_left_succ]
        exact hgt.le
    refine ⟨k0, hk0_lt, hk0_lo, hk0_hi, ?_⟩
    unfold gluedExt; dsimp only
    change extH 0 f x + ∑ k ∈ Finset.range n, ramp (layerLeft D k) (layerRight D k) d • (extH (layerScale (k + 1)) f x - extH (layerScale k) f x) = _
    have hsplit : ∑ k ∈ Finset.range n,
        ramp (layerLeft D k) (layerRight D k) d •
          (extH (layerScale (k + 1)) f x - extH (layerScale k) f x) =
      (∑ k ∈ Finset.range k0, (extH (layerScale (k + 1)) f x - extH (layerScale k) f x)) +
      ramp (layerLeft D k0) (layerRight D k0) d •
        (extH (layerScale (k0 + 1)) f x - extH (layerScale k0) f x) := by
      have hsub : Finset.range (k0 + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_range_succ]
        congr 1
        apply Finset.sum_congr rfl; intro k hk
        have hk_lt : k < k0 := Finset.mem_range.mp hk
        have hle_right : layerRight D k ≤ d := by
          have : layerRight D k ≤ layerLeft D k0 := by
            rw [layerRight_eq_left_succ]
            have hmono : ∀ a b, a ≤ b → layerLeft D a ≤ layerLeft D b := by
              intro a b hab
              induction hab with
              | refl => exact le_rfl
              | step _ ih =>
                refine ih.trans ?_
                rw [← layerRight_eq_left_succ]
                exact (layerLeft_lt_right hD _).le
            exact hmono (k + 1) k0 (by omega)
          exact this.trans hk0_lo
        rw [ramp_eq_one_of_ge (layerLeft_lt_right hD k) hle_right, one_smul]
      · intro k _ hk_not
        have hk_gt : k0 < k := by
          have := Finset.mem_range.not.mp hk_not; omega
        have hge_left : d ≤ layerLeft D k := by
          have : layerRight D k0 ≤ layerLeft D k := by
            rw [layerRight_eq_left_succ]
            have hmono : ∀ a b, a ≤ b → layerLeft D a ≤ layerLeft D b := by
              intro a b hab
              induction hab with
              | refl => exact le_rfl
              | step _ ih =>
                refine ih.trans ?_
                rw [← layerRight_eq_left_succ]
                exact (layerLeft_lt_right hD _).le
            exact hmono (k0 + 1) k (by omega)
          exact hk0_hi.trans this
        rw [ramp_eq_zero_of_le (layerLeft_lt_right hD k) hge_left, zero_smul]
    rw [hsplit, ← add_assoc]
    congr 1
    have htele : ∑ k ∈ Finset.range k0,
        (extH (layerScale (k + 1)) f x - extH (layerScale k) f x) =
      extH (layerScale k0) f x - extH (layerScale 0) f x :=
      Finset.sum_range_sub (fun k => extH (layerScale k) f x) k0
    rw [htele, layerScale_zero]; abel

/-! ### 6. Per-layer derivative bound and global Lipschitz constant -/

private lemma one_add_two_sqrt_two_le_four : 1 + 2 * Real.sqrt 2 ≤ 4 := by
  have h : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

private lemma extH_layer_deriv_le {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    (hn : 1 ≤ n) (x v : Eucl n) (k : ℕ)
    (hd_hi : distLattice n x ≤ layerRight ((n : ℝ) ^ (1 / 3 : ℝ)) k) :
    (∃ d : Y, HasDerivAt (fun t : ℝ => extH (layerScale k) f (x + t • v)) d 0 ∧
      ‖d‖ ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) ^ (1 / 3 : ℝ)) * ‖v‖) ∧
    (∃ d : Y, HasDerivAt (fun t : ℝ => extH (layerScale (k + 1)) f (x + t • v)) d 0 ∧
      ‖d‖ ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) ^ (1 / 3 : ℝ)) * ‖v‖) := by
  set D : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hD_ge1 : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hsqrtD_ge1 : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD_ge1
  have hD_pos : 0 < D := by linarith
  have hbound_σ : ∀ σ : ℝ, 0 < σ → distLattice n x / σ ≤ 2 * D →
      ∃ d : Y, HasDerivAt (fun t : ℝ => extH σ f (x + t • v)) d 0 ∧
        ‖d‖ ≤ 4 * Real.pi * Real.sqrt D * ‖v‖ := by
    intro σ hσ hrat
    rcases extH_hasDerivAt_line_norm_le hf hσ x v with ⟨d, hd, hdn⟩
    refine ⟨d, hd, hdn.trans ?_⟩
    have hcoeff : 1 + 2 * Real.sqrt (distLattice n x / σ) ≤ 4 * Real.sqrt D := by
      have hsq : Real.sqrt (distLattice n x / σ) ≤ Real.sqrt 2 * Real.sqrt D := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt hrat
      have h1 := one_add_two_sqrt_two_le_four
      nlinarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff Real.pi_pos.le) (norm_nonneg v)
    linarith
  have hscale_bound : ∀ m : ℕ, (m = k ∨ m = k + 1) →
      ∃ d : Y, HasDerivAt (fun t : ℝ => extH (layerScale m) f (x + t • v)) d 0 ∧
        ‖d‖ ≤ 4 * Real.pi * Real.sqrt D * ‖v‖ := by
    intro m hm
    cases m with
    | zero =>
      rw [layerScale_zero]
      have hP : (fun t : ℝ => extH 0 f (x + t • v)) = fun t => extP f (x + t • v) := by
        ext t; exact extH_zero f (x + t • v)
      rw [hP]
      rcases extP_hasDerivAt_line_norm_le hf x v with ⟨d, hd, hdn⟩
      refine ⟨d, hd, hdn.trans ?_⟩
      have hd_le_D : distLattice n x ≤ D := by
        have hk0 : k = 0 := by omega
        subst hk0
        simpa [layerRight] using hd_hi
      have hsq_le : Real.sqrt (distLattice n x) ≤ Real.sqrt D := Real.sqrt_le_sqrt hd_le_D
      gcongr
    | succ j =>
      have hσ_pos : 0 < layerScale (j + 1) := by simp [layerScale]
      have hrat : distLattice n x / layerScale (j + 1) ≤ 2 * D := by
        rw [div_le_iff₀ hσ_pos]
        simp only [layerScale_succ]
        have hpow : (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ j := by
          rcases hm with h | h
          · rw [← h, pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
          · have hkj : j = k := by omega
            subst hkj; linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
        calc distLattice n x ≤ (2 : ℝ) ^ k * D := hd_hi
          _ ≤ (2 * (2 : ℝ) ^ j) * D := by gcongr
          _ = 2 * D * (2 : ℝ) ^ j := by ring
      exact hbound_σ _ hσ_pos hrat
  exact ⟨hscale_bound k (Or.inl rfl), hscale_bound (k + 1) (Or.inr rfl)⟩

private lemma gluedExt_layer_step_le {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n))
    (hn : 1 ≤ n) (x v : Eucl n) (k : ℕ)
    (hd_hi : distLattice n x ≤ layerRight ((n : ℝ) ^ (1 / 3 : ℝ)) k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s ≤ δ →
      let D : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
      let y : Eucl n := x + s • v
      ‖(extH (layerScale k) f y +
          ramp (layerLeft D k) (layerRight D k) (distLattice n y) •
            (extH (layerScale (k + 1)) f y - extH (layerScale k) f y)) -
       (extH (layerScale k) f x +
          ramp (layerLeft D k) (layerRight D k) (distLattice n x) •
            (extH (layerScale (k + 1)) f x - extH (layerScale k) f x))‖ ≤
        ((4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) * ‖v‖ + ε) * s := by
  set D : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  have hab : layerLeft D k < layerRight D k := layerLeft_lt_right hD_pos k
  rcases extH_layer_deriv_le hf hn x v k hd_hi with ⟨⟨d₁, hd₁, hd₁n⟩, ⟨d₂, hd₂, hd₂n⟩⟩
  set H₁ := extH (layerScale k) f
  set H₂ := extH (layerScale (k + 1)) f
  set w := fun z : Eucl n => ramp (layerLeft D k) (layerRight D k) (distLattice n z)
  have hHdiff_norm : (layerRight D k - layerLeft D k)⁻¹ * ‖H₂ x - H₁ x‖ ≤
      2 * Real.sqrt 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hδ_eq : layerScale (k + 1) - layerScale k = if k = 0 then 1 else (2 : ℝ) ^ (k - 1) := by
      cases k with
      | zero => simp [layerScale]
      | succ j =>
        cases j with
        | zero => simp [layerScale]; norm_num
        | succ m =>
          simp only [layerScale, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [pow_succ]; ring
    have hδ_ge1 : 1 ≤ layerScale (k + 1) - layerScale k := by
      rw [hδ_eq]
      split_ifs
      · exact le_rfl
      · exact one_le_pow₀ (by norm_num)
    have hdiff := extH_sub_le hf (layerScale (k + 1)) (layerScale k)
      (by rwa [abs_of_nonneg (by linarith)]) x
    rw [abs_of_nonneg (by linarith)] at hdiff
    have hgap : (layerRight D k - layerLeft D k)⁻¹ * (layerScale (k + 1) - layerScale k) ≤ 2 / D := by
      rw [hδ_eq]
      cases k with
      | zero =>
        simp only [layerRight, layerLeft, pow_zero, one_mul, ↓reduceIte]
        have : D - D / 2 = D / 2 := by ring
        rw [this]; field_simp [hD_pos.ne']; exact le_rfl
      | succ j =>
        simp only [layerRight, layerLeft, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hgap_eq : (2 : ℝ) ^ (j + 1) * D - (2 : ℝ) ^ j * D = (2 : ℝ) ^ j * D := by
          rw [pow_succ]; ring
        rw [hgap_eq]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        field_simp [hD_pos.ne', hpow_pos.ne']
        norm_num
    have h2n : Real.sqrt (2 * (n : ℝ)) / D = Real.sqrt 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
      norm_num
    calc (layerRight D k - layerLeft D k)⁻¹ * ‖H₂ x - H₁ x‖
        ≤ (layerRight D k - layerLeft D k)⁻¹ * (Real.sqrt (2 * (n : ℝ)) * (layerScale (k + 1) - layerScale k)) := by
          gcongr
      _ = ((layerRight D k - layerLeft D k)⁻¹ * (layerScale (k + 1) - layerScale k)) * Real.sqrt (2 * (n : ℝ)) := by
          ring
      _ ≤ (2 / D) * Real.sqrt (2 * (n : ℝ)) := by gcongr
      _ = 2 * (Real.sqrt (2 * (n : ℝ)) / D) := by ring
      _ = 2 * Real.sqrt 2 * (n : ℝ) ^ (1 / 6 : ℝ) := by rw [h2n]; ring
  have hsqrtD_eq : Real.sqrt D = (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  -- Use differentiability of H₁, H₂ along x + s • v at s = 0
  have hε3 : 0 < ε / 3 := by linarith
  have ho₁ : ∀ᶠ s : ℝ in nhds 0, ‖H₁ (x + s • v) - H₁ x - s • d₁‖ ≤ (ε / 3) * |s| := by
    have := Asymptotics.isLittleO_iff.mp hd₁.isLittleO hε3
    filter_upwards [this] with s hs
    simpa [Real.norm_eq_abs, zero_smul, add_zero, sub_eq_add_neg, add_assoc] using hs
  have ho₂ : ∀ᶠ s : ℝ in nhds 0, ‖H₂ (x + s • v) - H₂ x - s • d₂‖ ≤ (ε / 3) * |s| := by
    have := Asymptotics.isLittleO_iff.mp hd₂.isLittleO hε3
    filter_upwards [this] with s hs
    simpa [Real.norm_eq_abs, zero_smul, add_zero, sub_eq_add_neg, add_assoc] using hs
  have hcont_H : ∀ᶠ s : ℝ in nhds 0,
      (layerRight D k - layerLeft D k)⁻¹ * ‖(H₂ (x + s • v) - H₁ (x + s • v)) - (H₂ x - H₁ x)‖ * ‖v‖ ≤ ε / 3 := by
    have hcont : Continuous (fun s : ℝ =>
        (layerRight D k - layerLeft D k)⁻¹ * ‖(H₂ (x + s • v) - H₁ (x + s • v)) - (H₂ x - H₁ x)‖ * ‖v‖) := by
      have hlin : Continuous (fun s : ℝ => x + s • v) := continuous_const.add (continuous_id.smul continuous_const)
      exact (continuous_const.mul ((((extH_continuous hf _).comp hlin).sub ((extH_continuous hf _).comp hlin)).sub
        continuous_const).norm).mul continuous_const
    have h0 : (layerRight D k - layerLeft D k)⁻¹ * ‖(H₂ (x + (0 : ℝ) • v) - H₁ (x + (0 : ℝ) • v)) - (H₂ x - H₁ x)‖ * ‖v‖ < ε / 3 := by
      simp [hε3]
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with s hs
    exact hs.le
  rcases Metric.eventually_nhds_iff.mp (ho₁.and (ho₂.and hcont_H)) with ⟨δ, hδ, hspec⟩
  refine ⟨δ / 2, by linarith, fun s hs0 hsδ => ?_⟩
  have hmem : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith
  rcases hspec hmem with ⟨hs₁, hs₂, hsH⟩
  rw [abs_of_pos hs0] at hs₁ hs₂
  set y := x + s • v
  have hdecomp :
      (H₁ y + w y • (H₂ y - H₁ y)) - (H₁ x + w x • (H₂ x - H₁ x)) =
      (1 - w x) • (H₁ y - H₁ x) + w x • (H₂ y - H₂ x) +
        (w y - w x) • ((H₂ y - H₁ y) - (H₂ x - H₁ x)) +
        (w y - w x) • (H₂ x - H₁ x) := by
    simp only [sub_smul, smul_sub, one_smul]; abel
  have hwx0 : 0 ≤ w x := ramp_nonneg _ _ _
  have hwx1 : w x ≤ 1 := ramp_le_one _ _ _
  have hwd : |w y - w x| ≤ (layerRight D k - layerLeft D k)⁻¹ * (‖v‖ * s) := by
    calc |w y - w x|
        ≤ (layerRight D k - layerLeft D k)⁻¹ * |distLattice n y - distLattice n x| :=
          ramp_lipschitz hab _ _
      _ ≤ (layerRight D k - layerLeft D k)⁻¹ * ‖y - x‖ := by
          gcongr
          have := (distLattice_lipschitz n).dist_le_mul y x
          simpa [dist_eq_norm] using this
      _ = (layerRight D k - layerLeft D k)⁻¹ * (‖v‖ * s) := by
          have : ‖y - x‖ = ‖v‖ * s := by
            simp [y, norm_smul, Real.norm_of_nonneg hs0.le, mul_comm]
          rw [this]
  have h1_bound : ‖H₁ y - H₁ x‖ ≤ (4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s := by
    calc ‖H₁ y - H₁ x‖ = ‖(H₁ y - H₁ x - s • d₁) + s • d₁‖ := by congr 1; abel
      _ ≤ ‖H₁ y - H₁ x - s • d₁‖ + ‖s • d₁‖ := norm_add_le _ _
      _ ≤ (ε / 3) * s + s * (4 * Real.pi * Real.sqrt D * ‖v‖) := by
          rw [norm_smul, Real.norm_of_nonneg hs0.le]; gcongr
      _ = (4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s := by ring
  have h2_bound : ‖H₂ y - H₂ x‖ ≤ (4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s := by
    calc ‖H₂ y - H₂ x‖ = ‖(H₂ y - H₂ x - s • d₂) + s • d₂‖ := by congr 1; abel
      _ ≤ ‖H₂ y - H₂ x - s • d₂‖ + ‖s • d₂‖ := norm_add_le _ _
      _ ≤ (ε / 3) * s + s * (4 * Real.pi * Real.sqrt D * ‖v‖) := by
          rw [norm_smul, Real.norm_of_nonneg hs0.le]; gcongr
      _ = (4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s := by ring
  change ‖(H₁ y + w y • (H₂ y - H₁ y)) - (H₁ x + w x • (H₂ x - H₁ x))‖ ≤ _
  rw [hdecomp]
  calc ‖(1 - w x) • (H₁ y - H₁ x) + w x • (H₂ y - H₂ x) +
          (w y - w x) • ((H₂ y - H₁ y) - (H₂ x - H₁ x)) +
          (w y - w x) • (H₂ x - H₁ x)‖
      ≤ ‖(1 - w x) • (H₁ y - H₁ x)‖ + ‖w x • (H₂ y - H₂ x)‖ +
          ‖(w y - w x) • ((H₂ y - H₁ y) - (H₂ x - H₁ x))‖ +
          ‖(w y - w x) • (H₂ x - H₁ x)‖ := by
        have h1 := norm_add_le
          ((1 - w x) • (H₁ y - H₁ x) + w x • (H₂ y - H₂ x) +
            (w y - w x) • ((H₂ y - H₁ y) - (H₂ x - H₁ x)))
          ((w y - w x) • (H₂ x - H₁ x))
        have h2 := norm_add_le
          ((1 - w x) • (H₁ y - H₁ x) + w x • (H₂ y - H₂ x))
          ((w y - w x) • ((H₂ y - H₁ y) - (H₂ x - H₁ x)))
        have h3 := norm_add_le ((1 - w x) • (H₁ y - H₁ x)) (w x • (H₂ y - H₂ x))
        linarith
    _ = (1 - w x) * ‖H₁ y - H₁ x‖ + w x * ‖H₂ y - H₂ x‖ +
          |w y - w x| * ‖(H₂ y - H₁ y) - (H₂ x - H₁ x)‖ +
          |w y - w x| * ‖H₂ x - H₁ x‖ := by
        simp [norm_smul, abs_of_nonneg hwx0, abs_of_nonneg (sub_nonneg.mpr hwx1)]
    _ ≤ (1 - w x) * ((4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s) +
          w x * ((4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s) +
          ((layerRight D k - layerLeft D k)⁻¹ * (‖v‖ * s)) * ‖(H₂ y - H₁ y) - (H₂ x - H₁ x)‖ +
          ((layerRight D k - layerLeft D k)⁻¹ * (‖v‖ * s)) * ‖H₂ x - H₁ x‖ := by
        gcongr
    _ = (4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s +
          ((layerRight D k - layerLeft D k)⁻¹ * ‖(H₂ y - H₁ y) - (H₂ x - H₁ x)‖ * ‖v‖) * s +
          ((layerRight D k - layerLeft D k)⁻¹ * ‖H₂ x - H₁ x‖) * (‖v‖ * s) := by ring
    _ ≤ (4 * Real.pi * Real.sqrt D * ‖v‖ + ε / 3) * s + (ε / 3) * s +
          (2 * Real.sqrt 2 * (n : ℝ) ^ (1 / 6 : ℝ)) * (‖v‖ * s) := by gcongr
    _ ≤ ((4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) * ‖v‖ + ε) * s := by
          rw [hsqrtD_eq]; nlinarith

/-- Global Lipschitz bound for `gluedExt n f`:
`Lip(gluedExt n f) ≤ (4π + 2√2) n^{1/6}` for every `n ≥ 1`. -/
theorem gluedExt_lipschitz {n : ℕ} (hn : 1 ≤ n) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Eucl n → Y} (hf : LipschitzOnWith 1 f (intLattice n)) :
    LipschitzWith ⟨(4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ), by positivity⟩
      (gluedExt n f) := by
  refine LipschitzWith.of_dist_le_mul fun y x => ?_
  rw [dist_eq_norm, dist_eq_norm]
  set v : Eucl n := y - x
  set L : ℝ := (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) * ‖v‖
  let g : ℝ → Y := fun t => gluedExt n f (x + t • v)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((gluedExt_continuous hf).comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hright : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ ε > 0,
      ∃ δ > 0, ∀ s, t < s → s ≤ t + δ → s ≤ 1 → ‖g s - g t‖ ≤ (L + ε) * (s - t) := by
    intro t _ ε hε
    set xt : Eucl n := x + t • v
    set D : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    set dt : ℝ := distLattice n xt
    have hD_pos : 0 < D := Real.rpow_pos_of_pos (by positivity) _
    have h_step : ∀ s : ℝ, g s - g t = gluedExt n f (xt + (s - t) • v) - gluedExt n f xt := by
      intro s; simp [g, xt, add_assoc, ← add_smul]
    -- Choose δ small enough that ALL layers sharing dt give the step bound
    have hP_step : dt ≤ D / 2 → ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ δ →
        ‖extH 0 f (xt + h • v) - extH 0 f xt‖ ≤ (L + ε) * h := by
      intro hdt
      have hP_eq : ∀ z, extH 0 f z = extP f z := extH_zero f
      simp_rw [hP_eq]
      rcases extP_hasDerivAt_line_norm_le hf xt v with ⟨d, hd, hdn⟩
      have ho := Asymptotics.isLittleO_iff.mp hd.isLittleO hε
      rcases Metric.eventually_nhds_iff.mp ho with ⟨δ, hδ, hspec⟩
      refine ⟨δ / 2, by linarith, fun h hh0 hhδ => ?_⟩
      have hs := hspec (by rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith)
      simp only [Real.norm_eq_abs, zero_smul, add_zero, sub_zero, abs_of_pos hh0] at hs
      have hdn' : ‖d‖ ≤ L := by
        have h1 : Real.sqrt dt ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
          have h2 : dt ≤ D := by linarith
          calc Real.sqrt dt ≤ Real.sqrt D := Real.sqrt_le_sqrt h2
            _ = (n : ℝ) ^ (1 / 6 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have h3 : 4 * Real.pi * Real.sqrt dt ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) := by
          nlinarith [Real.pi_pos, Real.sqrt_nonneg 2, Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 6 : ℝ)]
        exact hdn.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg v))
      calc ‖extP f (xt + h • v) - extP f xt‖
          = ‖(extP f (xt + h • v) - extP f xt - h • d) + h • d‖ := by congr 1; abel
        _ ≤ ‖extP f (xt + h • v) - extP f xt - h • d‖ + ‖h • d‖ := norm_add_le _ _
        _ ≤ ε * h + h * L := by rw [norm_smul, Real.norm_of_nonneg hh0.le]; gcongr
        _ = (L + ε) * h := by ring
    -- Build a finite min δ over all layers k < n containing dt
    -- First, get δ_0 for layer 0 if dt ≤ D/2 (and a separation margin if dt < D/2)
    have hlayer_all : ∀ k ∈ Finset.range n,
        ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ δ →
          distLattice n xt ≤ layerRight D k →
          let y := xt + h • v
          ‖(extH (layerScale k) f y + ramp (layerLeft D k) (layerRight D k) (distLattice n y) •
              (extH (layerScale (k + 1)) f y - extH (layerScale k) f y)) -
           (extH (layerScale k) f xt + ramp (layerLeft D k) (layerRight D k) (distLattice n xt) •
              (extH (layerScale (k + 1)) f xt - extH (layerScale k) f xt))‖ ≤ (L + ε) * h := by
      intro k _
      by_cases hhi : distLattice n xt ≤ layerRight D k
      · rcases gluedExt_layer_step_le hf hn xt v k hhi hε with ⟨δ, hδ, hstep⟩
        exact ⟨δ, hδ, fun h hh0 hhδ _ => hstep h hh0 hhδ⟩
      · exact ⟨1, one_pos, fun _ _ _ h => absurd h hhi⟩
    -- Take δ as min of layer δ's, plus separation from non-incident layer endpoints
    choose δk hδk_pos hδk_spec using hlayer_all
    let δ_layer : ℝ := if hne : (Finset.range n).Nonempty then
      (Finset.range n).inf' hne (fun k => if hk : k ∈ Finset.range n then δk k hk else 1) else 1
    have hδ_layer_pos : 0 < δ_layer := by
      simp only [δ_layer]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro k hk; simp only [hk, ↓reduceDIte]; exact hδk_pos k hk
      · exact one_pos
    -- Separation margin from all layer endpoints ≠ dt
    let pts : Finset ℝ := insert (D / 2) ((Finset.range n).image (layerRight D))
    let farPts : Finset ℝ := pts.filter (fun p => p ≠ dt)
    let δ_sep : ℝ := if hne : farPts.Nonempty then
      farPts.inf' hne (fun p => |p - dt| / (max ‖v‖ 1)) else 1
    have hδ_sep_pos : 0 < δ_sep := by
      simp only [δ_sep]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro p hp
        have hne_p : p ≠ dt := (Finset.mem_filter.mp hp).2
        exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_p)) (by positivity)
      · exact one_pos
    let δ_P : ℝ := if h : dt ≤ D / 2 then (hP_step h).choose else 1
    have hδ_P_pos : 0 < δ_P := by
      dsimp only [δ_P]; split_ifs with h
      · exact (hP_step h).choose_spec.1
      · exact one_pos
    let δ : ℝ := min δ_layer (min (δ_sep / 2) δ_P)
    have hδ_pos : 0 < δ := lt_min hδ_layer_pos (lt_min (by linarith) hδ_P_pos)
    refine ⟨δ, hδ_pos, fun s hts hsδ _ => ?_⟩
    set h := s - t
    have hh0 : 0 < h := sub_pos.mpr hts
    have hh_layer : h ≤ δ_layer := (by linarith : h ≤ δ).trans (min_le_left _ _)
    have hh_sep : h ≤ δ_sep / 2 := (by linarith : h ≤ δ).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh_P : h ≤ δ_P := (by linarith : h ≤ δ).trans ((min_le_right _ _).trans (min_le_right _ _))
    set yh := xt + h • v
    -- Use gluedExt_eq_in_layer at yh!
    have hsep_check : ∀ p ∈ pts, p ≠ dt →
        (p < dt → p < distLattice n yh) ∧ (dt < p → distLattice n yh < p) := by
      intro p hp hne_p
      have hmem : p ∈ farPts := Finset.mem_filter.mpr ⟨hp, hne_p⟩
      have hle_sep : δ_sep ≤ |p - dt| / max ‖v‖ 1 := by
        simp only [δ_sep, show farPts.Nonempty from ⟨p, hmem⟩, ↓reduceDIte]
        exact Finset.inf'_le _ hmem
      have hd_lip : |distLattice n yh - dt| ≤ ‖v‖ * h := by
        have := (distLattice_lipschitz n).dist_le_mul yh xt
        simpa [dist_eq_norm, yh, norm_smul, Real.norm_of_nonneg hh0.le, mul_comm] using this
      have hlt_abs : |distLattice n yh - dt| < |p - dt| := by
        calc |distLattice n yh - dt|
            ≤ ‖v‖ * h := hd_lip
          _ ≤ max ‖v‖ 1 * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh0.le
          _ ≤ max ‖v‖ 1 * (δ_sep / 2) := by gcongr
          _ ≤ max ‖v‖ 1 * ((|p - dt| / max ‖v‖ 1) / 2) := by gcongr
          _ = |p - dt| / 2 := by field_simp [show (max ‖v‖ 1 : ℝ) ≠ 0 by positivity]
          _ < |p - dt| := by linarith [abs_pos.mpr (sub_ne_zero.mpr hne_p)]
      constructor
      · intro hlt
        have habs := abs_lt.mp hlt_abs
        rw [abs_of_neg (by linarith)] at habs
        linarith
      · intro hgt
        have habs := abs_lt.mp hlt_abs
        rw [abs_of_pos (by linarith)] at habs
        linarith
    rw [h_step s]
    rcases gluedExt_eq_in_layer f yh hn with ⟨hy0, hy_eq⟩ | ⟨k, hk, hy_lo, hy_hi, hy_eq⟩
    · -- yh is in layer 0 (d(yh) ≤ D/2), so dt ≤ D/2 too!
      have hdt0 : dt ≤ D / 2 := by
        by_contra hgt; push Not at hgt
        have hmem_pts : D / 2 ∈ pts := Finset.mem_insert_self _ _
        have := (hsep_check (D / 2) hmem_pts hgt.ne).1 hgt
        linarith
      have hxt_eq : gluedExt n f xt = extH 0 f xt := by
        rcases gluedExt_eq_in_layer f xt hn with ⟨_, heq⟩ | ⟨k, _, hlo, _, heq⟩
        · exact heq
        · have hdt_eq : dt = D / 2 := by
            have : D / 2 ≤ layerLeft D k := by
              cases k with
              | zero => simp [layerLeft]
              | succ j =>
                simp only [layerLeft, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                have : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
                nlinarith
            linarith
          have hk0 : k = 0 := by
            by_contra hk_ne
            cases k with
            | zero => exact hk_ne rfl
            | succ j =>
              simp only [layerLeft, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hlo
              have : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              nlinarith
          subst hk0
          rw [heq, ramp_eq_zero_of_le (layerLeft_lt_right hD_pos 0) (by simpa [layerLeft] using (show dt ≤ D / 2 from hdt0)), zero_smul, add_zero, layerScale_zero]
      rw [hy_eq, hxt_eq]
      have hPeq : δ_P = (hP_step hdt0).choose := by simp [δ_P, show dt ≤ D / 2 from hdt0]
      exact (hP_step hdt0).choose_spec.2 h hh0 (hh_P.trans_eq hPeq)
    · -- yh is in layer k (layerLeft D k ≤ d(yh) ≤ layerRight D k), so xt is ALSO in layer k!
      have hxt_hi : dt ≤ layerRight D k := by
        by_contra hgt; push Not at hgt
        have hmem_pts : layerRight D k ∈ pts :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))
        have := (hsep_check (layerRight D k) hmem_pts hgt.ne).1 hgt
        linarith
      have hxt_lo : layerLeft D k ≤ dt := by
        by_contra hlt; push Not at hlt
        have hmem_pts : layerLeft D k ∈ pts := by
          cases k with
          | zero => simp [layerLeft]; exact Finset.mem_insert_self _ _
          | succ j =>
            rw [← layerRight_eq_left_succ]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
        have := (hsep_check (layerLeft D k) hmem_pts hlt.ne').2 hlt
        linarith
      have hxt_eq : gluedExt n f xt =
          extH (layerScale k) f xt +
            ramp (layerLeft D k) (layerRight D k) dt •
              (extH (layerScale (k + 1)) f xt - extH (layerScale k) f xt) := by
        rcases gluedExt_eq_in_layer f xt hn with ⟨hdt0, heq⟩ | ⟨k', _, hlo', hhi', heq⟩
        · have hk0 : k = 0 := by
            by_contra hk_ne
            cases k with
            | zero => exact hk_ne rfl
            | succ j =>
              simp only [layerLeft, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hxt_lo
              have : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              nlinarith
          subst hk0
          rw [heq, ramp_eq_zero_of_le (layerLeft_lt_right hD_pos 0) (by simpa [layerLeft] using (show dt ≤ D / 2 from hdt0)), zero_smul, add_zero, layerScale_zero]
        · by_cases hkeq : k' = k
          · subst hkeq; exact heq
          · -- xt is at the shared endpoint between k and k'
            rcases lt_or_gt_of_ne hkeq with hlt | hgt
            · have hdt_eq : dt = layerLeft D k := by
                have hle : layerRight D k' ≤ layerLeft D k := by
                  rw [layerRight_eq_left_succ]
                  have hmono : ∀ a b, a ≤ b → layerLeft D a ≤ layerLeft D b := by
                    intro a b hab; induction hab with
                    | refl => exact le_rfl
                    | step _ ih => exact ih.trans (by rw [← layerRight_eq_left_succ]; exact (layerLeft_lt_right hD_pos _).le)
                  exact hmono (k' + 1) k (by omega)
                linarith
              have hdt_eq' : dt = layerRight D k' := by
                have hle : layerRight D k' ≤ layerLeft D k := by
                  rw [layerRight_eq_left_succ]
                  have hmono : ∀ a b, a ≤ b → layerLeft D a ≤ layerLeft D b := by
                    intro a b hab; induction hab with
                    | refl => exact le_rfl
                    | step _ ih => exact ih.trans (by rw [← layerRight_eq_left_succ]; exact (layerLeft_lt_right hD_pos _).le)
                  exact hmono (k' + 1) k (by omega)
                linarith
              have hk_succ : k = k' + 1 := by
                by_contra hne
                have hlt' : k' + 1 < k := by omega
                have : layerRight D k' < layerLeft D k := by
                  rw [layerRight_eq_left_succ]
                  have hstrict : ∀ a b, a < b → layerLeft D a < layerLeft D b := by
                    intro a b hab; induction hab with
                    | refl => rw [← layerRight_eq_left_succ]; exact layerLeft_lt_right hD_pos _
                    | step _ ih => exact ih.trans (by rw [← layerRight_eq_left_succ]; exact layerLeft_lt_right hD_pos _)
                  exact hstrict (k' + 1) k hlt'
                linarith
              subst hk_succ
              rw [heq]; change extH (layerScale k') f xt + ramp (layerLeft D k') (layerRight D k') dt • _ = _
              rw [hdt_eq', ramp_eq_one_of_ge (layerLeft_lt_right hD_pos k') le_rfl, one_smul,
                ramp_eq_zero_of_le (layerLeft_lt_right hD_pos (k' + 1)) (by rw [layerRight_eq_left_succ]),
                zero_smul, add_zero]
              abel
            · have hdt_eq : dt = layerRight D k := by
                have hle : layerRight D k ≤ layerLeft D k' := by
                  rw [layerRight_eq_left_succ]
                  have hmono : ∀ a b, a ≤ b → layerLeft D a ≤ layerLeft D b := by
                    intro a b hab; induction hab with
                    | refl => exact le_rfl
                    | step _ ih => exact ih.trans (by rw [← layerRight_eq_left_succ]; exact (layerLeft_lt_right hD_pos _).le)
                  exact hmono (k + 1) k' (by omega)
                linarith
              have hdt_eq' : dt = layerLeft D k' := by
                have hle : layerRight D k ≤ layerLeft D k' := by
                  rw [layerRight_eq_left_succ]
                  have hmono : ∀ a b, a ≤ b → layerLeft D a ≤ layerLeft D b := by
                    intro a b hab; induction hab with
                    | refl => exact le_rfl
                    | step _ ih => exact ih.trans (by rw [← layerRight_eq_left_succ]; exact (layerLeft_lt_right hD_pos _).le)
                  exact hmono (k + 1) k' (by omega)
                linarith
              have hk_succ : k' = k + 1 := by
                by_contra hne
                have hlt' : k + 1 < k' := by omega
                have : layerRight D k < layerLeft D k' := by
                  rw [layerRight_eq_left_succ]
                  have hstrict : ∀ a b, a < b → layerLeft D a < layerLeft D b := by
                    intro a b hab; induction hab with
                    | refl => rw [← layerRight_eq_left_succ]; exact layerLeft_lt_right hD_pos _
                    | step _ ih => exact ih.trans (by rw [← layerRight_eq_left_succ]; exact layerLeft_lt_right hD_pos _)
                  exact hstrict (k + 1) k' hlt'
                linarith
              subst hk_succ
              rw [heq]; change extH (layerScale (k + 1)) f xt + ramp (layerLeft D (k + 1)) (layerRight D (k + 1)) dt • _ = _
              rw [hdt_eq', ramp_eq_zero_of_le (layerLeft_lt_right hD_pos (k + 1)) le_rfl, zero_smul, add_zero,
                ← layerRight_eq_left_succ, ramp_eq_one_of_ge (layerLeft_lt_right hD_pos k) le_rfl, one_smul]
              abel
      rw [hy_eq, hxt_eq]
      have hhk : h ≤ δk k (Finset.mem_range.mpr hk) := by
        refine hh_layer.trans ?_
        simp only [δ_layer, show (Finset.range n).Nonempty from ⟨k, Finset.mem_range.mpr hk⟩, ↓reduceDIte]
        exact (Finset.inf'_le (f := fun j => if hj : j ∈ Finset.range n then δk j hj else 1)
          (Finset.mem_range.mpr hk)).trans_eq (by simp [Finset.mem_range.mpr hk])
      exact hδk_spec k (Finset.mem_range.mpr hk) h hh0 hhk hxt_hi
  have hbound := norm_sub_le_of_right_lip hg_cont (by positivity) hright
  change ‖gluedExt n f y - gluedExt n f x‖ ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) * ‖y - x‖
  simpa [g, v, L] using hbound

/-- Upper bound of Theorem 1:
`E_n(ℤ^n) ≤ (4π + 2√2) n^{1/6}` for every integer `n ≥ 1`. -/
theorem En_intLattice_le.{u} {n : ℕ} (hn : 1 ≤ n) :
    En.{u} n (intLattice n) ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) := by
  refine csInf_le ⟨1, fun _ h => by rcases h with ⟨hL, _⟩; exact hL⟩ ?_
  have hL_ge1 : 1 ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : 1 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have h2 : 1 ≤ 4 * Real.pi + 2 * Real.sqrt 2 := by linarith [Real.two_le_pi, Real.sqrt_nonneg 2]
    nlinarith
  refine ⟨hL_ge1, fun Y _ _ _ f hf => ?_⟩
  exact ⟨gluedExt n f, fun x hx => gluedExt_eq_self_of_mem_intLattice f hx, gluedExt_lipschitz hn hf⟩

end EuclideanLattice
end ModuleDyadicGlue

/-! ==== Module 13/18: EuclideanLattice/LowerBoundAux.lean ==== -/
section ModuleLowerBoundAux
open Real

namespace EuclideanLattice

/-! ### 1. The function `ψ(r) = sign(r) √|r|` -/

def psi (r : ℝ) : ℝ := if 0 ≤ r then Real.sqrt r else -Real.sqrt (-r)

lemma psi_neg (r : ℝ) : psi (-r) = -psi r := by
  unfold psi
  by_cases h0 : r = 0
  · simp [h0]
  · by_cases hpos : 0 < r
    · have h1 : ¬(0 ≤ -r) := by linarith
      simp [h1, hpos.le]
    · have hneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
      have h1 : 0 ≤ -r := by linarith
      have h2 : ¬(0 ≤ r) := by linarith
      simp [h1, h2]

lemma psi_mul_sign (s r : ℝ) (hs : s = 1 ∨ s = -1) : psi (s * r) = s * psi r := by
  rcases hs with rfl | rfl
  · simp
  · simp [psi_neg]

lemma abs_psi_sub_le (r s : ℝ) : |psi r - psi s| ≤ Real.sqrt (2 * |r - s|) := by
  have hsq_same : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
    intro a b ha hb
    have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
      rw [sq_abs]
      wlog hab : b ≤ a generalizing a b
      · have h := this b a hb ha (le_of_not_ge hab)
        rwa [show (Real.sqrt b - Real.sqrt a) ^ 2 = (Real.sqrt a - Real.sqrt b) ^ 2 by ring,
          abs_sub_comm] at h
      have hle : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hab
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      have : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
        have h1 : 0 ≤ Real.sqrt a - Real.sqrt b := sub_nonneg.mpr hle
        nlinarith [Real.sqrt_nonneg b]
      calc (Real.sqrt a - Real.sqrt b) ^ 2
          ≤ (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := this
        _ = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
        _ = a - b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact Real.le_sqrt_of_sq_le hsq
  unfold psi
  by_cases hr : 0 ≤ r <;> by_cases hs : 0 ≤ s
  · simp only [hr, hs, ↓reduceIte]
    refine (hsq_same r s hr hs).trans (Real.sqrt_le_sqrt ?_)
    linarith [abs_nonneg (r - s)]
  · simp only [hr, hs, ↓reduceIte, sub_neg_eq_add]
    have hnn : 0 ≤ Real.sqrt r + Real.sqrt (-s) := by positivity
    rw [abs_of_nonneg hnn]
    apply Real.le_sqrt_of_sq_le
    rw [abs_of_nonneg (by linarith : 0 ≤ r - s)]
    have h1 := Real.sq_sqrt hr
    have h2 := Real.sq_sqrt (by linarith : 0 ≤ -s)
    nlinarith [sq_nonneg (Real.sqrt r - Real.sqrt (-s))]
  · simp only [hr, hs, ↓reduceIte]
    rw [show -Real.sqrt (-r) - Real.sqrt s = -(Real.sqrt (-r) + Real.sqrt s) by ring, abs_neg]
    have hnn : 0 ≤ Real.sqrt (-r) + Real.sqrt s := by positivity
    rw [abs_of_nonneg hnn]
    apply Real.le_sqrt_of_sq_le
    rw [abs_of_nonpos (by linarith : r - s ≤ 0)]
    have h1 := Real.sq_sqrt (by linarith : 0 ≤ -r)
    have h2 := Real.sq_sqrt hs
    nlinarith [sq_nonneg (Real.sqrt (-r) - Real.sqrt s)]
  · simp only [hr, hs, ↓reduceIte, sub_neg_eq_add]
    rw [show -Real.sqrt (-r) + Real.sqrt (-s) = Real.sqrt (-s) - Real.sqrt (-r) by ring]
    refine (hsq_same (-s) (-r) (by linarith) (by linarith)).trans (Real.sqrt_le_sqrt ?_)
    have : |-s - -r| = |r - s| := by rw [show -s - -r = r - s by ring]
    linarith [abs_nonneg (r - s)]

lemma mul_psi_eq_abs_rpow_three_halves (r : ℝ) : r * psi r = |r| ^ (3 / 2 : ℝ) := by
  unfold psi
  by_cases hr : 0 ≤ r
  · simp only [hr, ↓reduceIte, abs_of_nonneg hr]
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one r]
    rw [← Real.rpow_add_of_nonneg hr (by norm_num) (by norm_num)]
    norm_num
  · simp only [hr, ↓reduceIte, mul_neg]
    have hn : 0 ≤ -r := by linarith
    rw [abs_of_neg (lt_of_not_ge hr), show -(r * Real.sqrt (-r)) = (-r) * Real.sqrt (-r) by ring,
      Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (-r)]
    rw [← Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num)]
    norm_num

/-! ### 2. Sign cube averages, `S_k`, `μ_k`, and `u_ε` -/

def sgnBool (b : Bool) : ℝ := if b then 1 else -1

lemma sgnBool_eq_one_or_neg_one (b : Bool) : sgnBool b = 1 ∨ sgnBool b = -1 := by
  cases b <;> simp [sgnBool]

lemma sgnBool_sq (b : Bool) : (sgnBool b) ^ 2 = 1 := by
  cases b <;> simp [sgnBool]

lemma sgnBool_mul_self (b : Bool) : sgnBool b * sgnBool b = 1 := by
  cases b <;> simp [sgnBool]

lemma sgnBool_sum_eq_zero : ∑ b : Bool, sgnBool b = 0 := by
  simp [sgnBool]

/-- Uniform average over `ε : Fin n → Bool`. -/
def signExpect (n : ℕ) (h : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, h ε

lemma signExpect_const (n : ℕ) (c : ℝ) : signExpect n (fun _ => c) = c := by
  unfold signExpect
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma signExpect_add (n : ℕ) (h₁ h₂ : (Fin n → Bool) → ℝ) :
    signExpect n (fun ε => h₁ ε + h₂ ε) = signExpect n h₁ + signExpect n h₂ := by
  unfold signExpect; rw [Finset.sum_add_distrib, mul_add]

lemma signExpect_mul_const (n : ℕ) (h : (Fin n → Bool) → ℝ) (c : ℝ) :
    signExpect n (fun ε => c * h ε) = c * signExpect n h := by
  unfold signExpect; rw [← Finset.mul_sum]; ring

lemma signExpect_sum {ι : Type*} (s : Finset ι) (n : ℕ) (h : ι → (Fin n → Bool) → ℝ) :
    signExpect n (fun ε => ∑ i ∈ s, h i ε) = ∑ i ∈ s, signExpect n (h i) := by
  unfold signExpect; rw [Finset.sum_comm, Finset.mul_sum]

lemma signExpect_comp_equiv (n : ℕ) (e : (Fin n → Bool) ≃ (Fin n → Bool))
    (h : (Fin n → Bool) → ℝ) :
    signExpect n (fun ε => h (e ε)) = signExpect n h := by
  unfold signExpect; rw [Equiv.sum_comp e]

lemma signExpect_nonneg {n : ℕ} {h : (Fin n → Bool) → ℝ} (hh : ∀ ε, 0 ≤ h ε) :
    0 ≤ signExpect n h :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => hh ε)

lemma signExpect_le_signExpect {n : ℕ} {h₁ h₂ : (Fin n → Bool) → ℝ}
    (h : ∀ ε, h₁ ε ≤ h₂ ε) :
    signExpect n h₁ ≤ signExpect n h₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h ε) (by positivity)

def Sk {n : ℕ} (J : Finset (Fin n)) (ε : Fin n → Bool) : ℝ :=
  ∑ i ∈ J, sgnBool (ε i)

def muSet {n : ℕ} (J : Finset (Fin n)) : ℝ :=
  signExpect n (fun ε => |Sk J ε| ^ (3 / 2 : ℝ))

def uEps {n : ℕ} (J : Finset (Fin n)) (ε : Fin n → Bool) (v : Eucl n) : ℝ :=
  psi (∑ i ∈ J, sgnBool (ε i) * v i)

lemma uEps_lipschitz_on_signCube {n : ℕ} (J : Finset (Fin n)) (ε : Fin n → Bool) :
    LipschitzOnWith 1 (uEps J ε) (signCube n) := by
  refine LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have h1 : |uEps J ε v - uEps J ε w| ≤
      Real.sqrt (2 * |∑ i ∈ J, sgnBool (ε i) * v i - ∑ i ∈ J, sgnBool (ε i) * w i|) :=
    abs_psi_sub_le _ _
  refine h1.trans (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩)
  rw [← Finset.sum_sub_distrib, EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ i : Fin n, |v i - w i| = 0 ∨ |v i - w i| = 2 := by
    intro i
    rcases hv i with hvi | hvi <;> rcases hw i with hwi | hwi
    · left; simp [hvi, hwi]
    · right; rw [hvi, hwi]; norm_num
    · right; rw [hvi, hwi]; norm_num
    · left; simp [hvi, hwi]
  calc 2 * |∑ i ∈ J, (sgnBool (ε i) * v i - sgnBool (ε i) * w i)|
      ≤ 2 * ∑ i ∈ J, |sgnBool (ε i) * v i - sgnBool (ε i) * w i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ J, 2 * |v i - w i| := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [← mul_sub, abs_mul, show |sgnBool (ε i)| = 1 by cases ε i <;> simp [sgnBool], one_mul]
    _ = ∑ i ∈ J, (v i - w i) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _
        rcases hcoord i with h0 | h2
        · have : v i - w i = 0 := abs_eq_zero.mp h0
          simp [this]
        · rw [h2, ← sq_abs, h2]; norm_num
    _ ≤ ∑ i : Fin n, (v i - w i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ∑ i : Fin n, ‖(v - w) i‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro i _
        simp [Real.norm_eq_abs]

/-- Exact averaging identity: for `v ∈ signCube n` and `i ∈ J`,
`E_ε [sgnBool (ε i) * uEps J ε v] = (muSet J / J.card) * v i`. -/
theorem signExpect_sgn_mul_uEps_eq {n : ℕ} (J : Finset (Fin n))
    {v : Eucl n} (hv : v ∈ signCube n) {i : Fin n} (hi : i ∈ J) :
    signExpect n (fun ε => sgnBool (ε i) * uEps J ε v) = (muSet J / (J.card : ℝ)) * v i := by
  -- Change of variables: flip ε j whenever v j = -1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε j => if v j = 1 then ε j else !ε j
      invFun := fun ε j => if v j = 1 then ε j else !ε j
      left_inv := fun ε => by ext j; by_cases h : v j = 1 <;> simp [h]
      right_inv := fun ε => by ext j; by_cases h : v j = 1 <;> simp [h] }
  have hmul_v : ∀ (ε : Fin n → Bool) (j : Fin n), sgnBool (e ε j) * v j = sgnBool (ε j) := by
    intro ε j
    rcases hv j with hj | hj <;> cases hε : ε j <;> (simp [e, sgnBool, hj, hε]; try norm_num)
  have hsgn_e : ∀ (ε : Fin n → Bool) (j : Fin n), sgnBool (e ε j) = sgnBool (ε j) * v j := by
    intro ε j
    rcases hv j with hj | hj <;> cases hε : ε j <;> (simp [e, sgnBool, hj, hε]; try norm_num)
  have hcov : signExpect n (fun ε => sgnBool (ε i) * uEps J ε v) =
      v i * signExpect n (fun ε => sgnBool (ε i) * psi (Sk J ε)) := by
    rw [← signExpect_comp_equiv n e, ← signExpect_mul_const]
    congr 1; ext ε
    unfold uEps Sk
    rw [hsgn_e ε i]
    have hsum : ∑ j ∈ J, sgnBool (e ε j) * v j = ∑ j ∈ J, sgnBool (ε j) :=
      Finset.sum_congr rfl fun j _ => hmul_v ε j
    rw [hsum]; ring
  rw [hcov]
  -- By exchangeability over j ∈ J, every term signExpect (sgn (ε j) * psi (Sk J ε)) is equal!
  have hexch : ∀ j ∈ J,
      signExpect n (fun ε => sgnBool (ε j) * psi (Sk J ε)) =
        signExpect n (fun ε => sgnBool (ε i) * psi (Sk J ε)) := by
    intro j hj
    let sw := Equiv.swap i j
    let esw : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun ε l => ε (sw l)
        invFun := fun ε l => ε (sw l)
        left_inv := fun ε => by ext l; simp [sw]
        right_inv := fun ε => by ext l; simp [sw] }
    rw [← signExpect_comp_equiv n esw]
    congr 1; ext ε
    have h1 : esw ε j = ε i := by simp [esw, sw]
    have h2 : Sk J (esw ε) = Sk J ε := by
      unfold Sk
      apply Finset.sum_bij (fun l _ => sw l)
      · intro l hl
        by_cases hli : l = i
        · subst hli; simpa [sw] using hj
        · by_cases hlj : l = j
          · subst hlj; simpa [sw] using hi
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne hli hlj] using hl
      · intro l1 _ l2 _ h; exact sw.injective h
      · intro l hl
        refine ⟨sw l, ?_, by simp [sw]⟩
        by_cases hli : l = i
        · subst hli; simpa [sw] using hj
        · by_cases hlj : l = j
          · subst hlj; simpa [sw] using hi
          · simpa [sw, Equiv.swap_apply_of_ne_of_ne hli hlj] using hl
      · intro l _; rfl
    rw [h1, h2]
  have hsum_eq : (J.card : ℝ) * signExpect n (fun ε => sgnBool (ε i) * psi (Sk J ε)) = muSet J := by
    calc (J.card : ℝ) * signExpect n (fun ε => sgnBool (ε i) * psi (Sk J ε))
        = ∑ j ∈ J, signExpect n (fun ε => sgnBool (ε j) * psi (Sk J ε)) := by
          rw [Finset.sum_congr rfl fun j hj => hexch j hj]; simp
      _ = signExpect n (fun ε => Sk J ε * psi (Sk J ε)) := by
          rw [← signExpect_sum]; congr 1; ext ε; simp [Sk, Finset.sum_mul]
      _ = muSet J := by
          unfold muSet; congr 1; ext ε; exact mul_psi_eq_abs_rpow_three_halves _
  have hcard_ne : (J.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  rw [show signExpect n (fun ε => sgnBool (ε i) * psi (Sk J ε)) = muSet J / (J.card : ℝ) by
    field_simp [hcard_ne]; linarith]
  ring

/-! ### 3. Moment bounds and `μ_k ≥ 3^{-1/4} k^{3/4}` -/

private lemma signExpect_sgn_mul_sgn {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    signExpect n (fun ε => sgnBool (ε i) * sgnBool (ε j)) = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε l => if l = i then !ε l else ε l
      invFun := fun ε l => if l = i then !ε l else ε l
      left_inv := fun ε => by ext l; by_cases h : l = i <;> simp [h]
      right_inv := fun ε => by ext l; by_cases h : l = i <;> simp [h] }
  have hneg : signExpect n (fun ε => sgnBool (ε i) * sgnBool (ε j)) =
      -signExpect n (fun ε => sgnBool (ε i) * sgnBool (ε j)) := by
    conv_lhs => rw [← signExpect_comp_equiv n flip]
    unfold signExpect
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro ε _
    dsimp only
    cases hε : ε i <;> cases hεj : ε j <;> simp [flip, sgnBool, hne.symm, hε, hεj]
  linarith

lemma signExpect_Sk_sq {n : ℕ} (J : Finset (Fin n)) :
    signExpect n (fun ε => (Sk J ε) ^ 2) = (J.card : ℝ) := by
  have hexp : ∀ ε, (Sk J ε) ^ 2 = ∑ i ∈ J, ∑ j ∈ J, sgnBool (ε i) * sgnBool (ε j) := by
    intro ε; unfold Sk; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  simp_rw [hexp, signExpect_sum]
  have : ∀ i ∈ J, ∑ j ∈ J, signExpect n (fun ε => sgnBool (ε i) * sgnBool (ε j)) = 1 := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp_rw [sgnBool_mul_self]; exact signExpect_const n 1
    · intro j _ hji; exact signExpect_sgn_mul_sgn hji.symm
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl this]; simp

lemma signExpect_Sk_pow_four_le {n : ℕ} (J : Finset (Fin n)) :
    signExpect n (fun ε => (Sk J ε) ^ 4) ≤ 3 * (J.card : ℝ) ^ 2 := by
  -- Induction on J via Finset.induction_on: E[(S + σ)^4] = E[S^4] + 6 E[S^2] + 1
  induction J using Finset.induction_on with
  | empty => simp [Sk, signExpect_const]
  | @insert a s ha ih =>
    have hind : ∀ (h : (Fin n → Bool) → ℝ), (∀ ε ε', (∀ i ∈ s, ε i = ε' i) → h ε = h ε') →
        signExpect n (fun ε => sgnBool (ε a) * h ε) = 0 := by
      intro h hdep
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun ε l => if l = a then !ε l else ε l
          invFun := fun ε l => if l = a then !ε l else ε l
          left_inv := fun ε => by ext l; by_cases h' : l = a <;> simp [h']
          right_inv := fun ε => by ext l; by_cases h' : l = a <;> simp [h'] }
      have heq : signExpect n (fun ε => sgnBool (ε a) * h ε) =
          -signExpect n (fun ε => sgnBool (ε a) * h ε) := by
        conv_lhs => rw [← signExpect_comp_equiv n flip]
        unfold signExpect
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; apply Finset.sum_congr rfl; intro ε _
        have hheq : h (flip ε) = h ε := hdep _ _ fun i hi => by
          have : i ≠ a := fun h' => ha (h' ▸ hi)
          simp [flip, this]
        dsimp only; rw [hheq]
        cases hε : ε a <;> simp [flip, sgnBool, hε]
      linarith
    have hdep_Sk : ∀ ε ε', (∀ i ∈ s, ε i = ε' i) → Sk s ε = Sk s ε' := fun ε ε' h =>
      Finset.sum_congr rfl fun i hi => by rw [h i hi]
    have hstep : signExpect n (fun ε => (Sk (insert a s) ε) ^ 4) =
        signExpect n (fun ε => (Sk s ε) ^ 4) + 6 * signExpect n (fun ε => (Sk s ε) ^ 2) + 1 := by
      have hexp : ∀ ε, (Sk (insert a s) ε) ^ 4 =
          (Sk s ε) ^ 4 + 4 * (sgnBool (ε a) * (Sk s ε) ^ 3) +
          6 * (Sk s ε) ^ 2 + 4 * (sgnBool (ε a) * Sk s ε) + 1 := by
        intro ε
        have hsplit : Sk (insert a s) ε = sgnBool (ε a) + Sk s ε := by
          simp [Sk, Finset.sum_insert ha]
        rw [hsplit]
        have hs2 : (sgnBool (ε a)) ^ 2 = 1 := sgnBool_sq (ε a)
        have hs4 : (sgnBool (ε a)) ^ 4 = 1 := by
          calc (sgnBool (ε a)) ^ 4 = ((sgnBool (ε a)) ^ 2) ^ 2 := by ring
            _ = 1 := by rw [hs2]; norm_num
        have hs3 : (sgnBool (ε a)) ^ 3 = sgnBool (ε a) := by
          calc (sgnBool (ε a)) ^ 3 = (sgnBool (ε a)) ^ 2 * sgnBool (ε a) := by ring
            _ = sgnBool (ε a) := by rw [hs2, one_mul]
        rcases sgnBool_eq_one_or_neg_one (ε a) with h | h <;> rw [h] <;> ring
      simp_rw [hexp, signExpect_add, signExpect_mul_const, signExpect_const]
      rw [hind (fun ε => (Sk s ε) ^ 3) (fun ε ε' h => by rw [hdep_Sk ε ε' h]),
          hind (Sk s) hdep_Sk]
      ring
    rw [hstep, signExpect_Sk_sq, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    nlinarith [ih]

/-- Hölder lower bound on `μ_k`: `μ_k ≥ 3^{-1/4} * k^{3/4}` for any `J : Finset (Fin n)`. -/
theorem muSet_ge {n : ℕ} (J : Finset (Fin n)) :
    (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (J.card : ℝ) ^ (3 / 4 : ℝ) ≤ muSet J := by
  by_cases hJ : J.card = 0
  · rw [hJ]; simp [muSet, signExpect_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  have hk_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
  -- Use Young's inequality: for any t > 0, x^2 ≤ (4/5) t * |x|^{3/2} + (1/5) t^{-4} * x^4
  have hyoung : ∀ (t : ℝ) (ht : 0 < t) (x : ℝ),
      x ^ 2 ≤ (4 / 5 : ℝ) * t * |x| ^ (3 / 2 : ℝ) + (1 / 5 : ℝ) * t ^ (-4 : ℝ) * x ^ 4 := by
    intro t ht x
    set a : ℝ := t * |x| ^ (3 / 2 : ℝ)
    set b : ℝ := t ^ (-4 : ℝ) * x ^ 4
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have hab : a ^ (4 / 5 : ℝ) * b ^ (1 / 5 : ℝ) = x ^ 2 := by
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg (abs_nonneg _) _),
          Real.mul_rpow (Real.rpow_nonneg ht.le _) (by positivity)]
      have ht_cancel : t ^ (4 / 5 : ℝ) * (t ^ (-4 : ℝ)) ^ (1 / 5 : ℝ) = 1 := by
        rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]; norm_num
      have hx_eq : (|x| ^ (3 / 2 : ℝ)) ^ (4 / 5 : ℝ) * (x ^ 4) ^ (1 / 5 : ℝ) = x ^ 2 := by
        have hx4 : x ^ 4 = |x| ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc x ^ 4 = (x ^ 2) ^ 2 := by ring
            _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |x| ^ 4 := by ring
        rw [hx4, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
            ← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num)]
        have : (3 / 2 : ℝ) * (4 / 5) + 4 * (1 / 5) = 2 := by norm_num
        rw [this, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      calc t ^ (4 / 5 : ℝ) * (|x| ^ (3 / 2 : ℝ)) ^ (4 / 5 : ℝ) *
            ((t ^ (-4 : ℝ)) ^ (1 / 5 : ℝ) * (x ^ 4) ^ (1 / 5 : ℝ))
          = (t ^ (4 / 5 : ℝ) * (t ^ (-4 : ℝ)) ^ (1 / 5 : ℝ)) *
            ((|x| ^ (3 / 2 : ℝ)) ^ (4 / 5 : ℝ) * (x ^ 4) ^ (1 / 5 : ℝ)) := by ring
        _ = x ^ 2 := by rw [ht_cancel, one_mul, hx_eq]
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 5) ha hb (by norm_num)
    linarith
  have hmu_pos : 0 < muSet J := by
    have h1 := signExpect_Sk_sq J
    have h2 : 0 < signExpect n (fun ε => (Sk J ε) ^ 2) := by linarith
    by_contra hle; push Not at hle
    have h0 : muSet J = 0 := le_antisymm hle (signExpect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    have hall : ∀ ε, |Sk J ε| ^ (3 / 2 : ℝ) = 0 := by
      intro ε
      have hsum0 : ∑ ε' : Fin n → Bool, |Sk J ε'| ^ (3 / 2 : ℝ) = 0 := by
        unfold muSet signExpect at h0
        have : ((2 : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
        exact (mul_eq_zero.mp h0).resolve_left this
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)).mp hsum0 ε (Finset.mem_univ _)
    have hall0 : ∀ ε, (Sk J ε) ^ 2 = 0 := by
      intro ε
      have h := hall ε
      have : |Sk J ε| = 0 := by
        by_contra hne
        have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) (3 / 2 : ℝ)
        linarith
      simp [abs_eq_zero.mp this]
    simp_rw [hall0] at h2
    simp [signExpect_const] at h2
  -- Optimize at t = (3 * k^2 / muSet J)^{1/5}
  set k : ℝ := (J.card : ℝ)
  set μ : ℝ := muSet J
  set t : ℝ := (3 * k ^ 2 / μ) ^ (1 / 5 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have havg : k ≤ (4 / 5 : ℝ) * t * μ + (1 / 5 : ℝ) * t ^ (-4 : ℝ) * (3 * k ^ 2) := by
    calc k = signExpect n (fun ε => (Sk J ε) ^ 2) := (signExpect_Sk_sq J).symm
      _ ≤ signExpect n (fun ε => (4 / 5 : ℝ) * t * |Sk J ε| ^ (3 / 2 : ℝ) +
            (1 / 5 : ℝ) * t ^ (-4 : ℝ) * (Sk J ε) ^ 4) :=
          signExpect_le_signExpect fun ε => hyoung t ht_pos (Sk J ε)
      _ = (4 / 5 : ℝ) * t * μ +
            (1 / 5 : ℝ) * t ^ (-4 : ℝ) * signExpect n (fun ε => (Sk J ε) ^ 4) := by
          rw [signExpect_add, signExpect_mul_const, signExpect_mul_const]; rfl
      _ ≤ (4 / 5 : ℝ) * t * μ + (1 / 5 : ℝ) * t ^ (-4 : ℝ) * (3 * k ^ 2) := by
          gcongr; exact signExpect_Sk_pow_four_le J
  have htm : t ^ (-4 : ℝ) * (3 * k ^ 2) = t * μ := by
    have ht5 : t ^ (5 : ℝ) = 3 * k ^ 2 / μ := by
      dsimp only [t]; rw [← Real.rpow_mul (by positivity)]; norm_num
    have hmul : t ^ (-4 : ℝ) * t ^ (5 : ℝ) = t := by
      rw [← Real.rpow_add ht_pos]; norm_num
    calc t ^ (-4 : ℝ) * (3 * k ^ 2)
        = t ^ (-4 : ℝ) * (t ^ (5 : ℝ) * μ) := by rw [ht5, div_mul_cancel₀ _ hmu_pos.ne']
      _ = (t ^ (-4 : ℝ) * t ^ (5 : ℝ)) * μ := by ring
      _ = t * μ := by rw [hmul]
  have hk_le : k ≤ t * μ := by linarith
  have hpow : k ^ (5 : ℝ) ≤ (3 * k ^ 2) * μ ^ (4 : ℝ) := by
    have h1 : k ^ (5 : ℝ) ≤ (t * μ) ^ (5 : ℝ) :=
      Real.rpow_le_rpow hk_pos.le hk_le (by norm_num)
    have h2 : (t * μ) ^ (5 : ℝ) = (3 * k ^ 2) * μ ^ (4 : ℝ) := by
      rw [Real.mul_rpow ht_pos.le hmu_pos.le]
      have ht5 : t ^ (5 : ℝ) = 3 * k ^ 2 / μ := by
        dsimp only [t]; rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [ht5, div_mul_eq_mul_div, show μ ^ (5 : ℝ) = μ ^ (4 : ℝ) * μ by
        conv_rhs => arg 2; rw [← Real.rpow_one μ]
        rw [← Real.rpow_add hmu_pos]; norm_num]
      field_simp [hmu_pos.ne']
    linarith
  have hmu4 : (3 : ℝ)⁻¹ * k ^ (3 : ℝ) ≤ μ ^ (4 : ℝ) := by
    have hk5 : k ^ (5 : ℝ) = k ^ (2 : ℝ) * k ^ (3 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hk2 : k ^ (2 : ℝ) = k ^ 2 := by norm_cast
    rw [hk5, hk2] at hpow
    have hk2_pos : 0 < k ^ 2 := by positivity
    have h3 : k ^ (3 : ℝ) ≤ 3 * μ ^ (4 : ℝ) := by nlinarith
    linarith
  calc (3 : ℝ) ^ (-(1 / 4 : ℝ)) * k ^ (3 / 4 : ℝ)
      = ((3 : ℝ)⁻¹ * k ^ (3 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hk_pos.le _),
              ← Real.rpow_mul hk_pos.le,
              show ((3 : ℝ)⁻¹) = (3 : ℝ) ^ (-1 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]
          norm_num
    _ ≤ (μ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hmu4 (by norm_num)
    _ = μ := by rw [← Real.rpow_mul hmu_pos.le]; norm_num

/-! ### 4. Numerical inequality `(6 : ℝ)^{1/4} + √2 < 3` -/

lemma six_rpow_quarter_add_sqrt_two_lt_three :
    (6 : ℝ) ^ (1 / 4 : ℝ) + Real.sqrt 2 < 3 := by
  have h6 : (6 : ℝ) ^ (1 / 4 : ℝ) < 1.57 := by
    have h1 : ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) < (1.57 : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hge; push Not at hge
    have h2 : (1.57 : ℝ) ^ (4 : ℝ) ≤ ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hge (by norm_num)
    linarith
  have h2 : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end EuclideanLattice
end ModuleLowerBoundAux

/-! ==== Module 14/18: EuclideanLattice/LowerBound.lean ==== -/
section ModuleLowerBound

open MeasureTheory Filter Topology Real

namespace EuclideanLattice

/-! ### 1. The finite-dimensional Lipschitz-free predual `Lip0Q n` and its dual -/

abbrev SignPt (n : ℕ) := {v : Eucl n // v ∈ signCube n}

def signCubeOne (n : ℕ) : SignPt n :=
  ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), fun _ => Or.inr rfl⟩

noncomputable instance (n : ℕ) : Fintype (SignPt n) := by
  let e : SignPt n ≃ (Fin n → Bool) :=
    { toFun := fun p i => decide (p.1 i = 1)
      invFun := fun b => ⟨WithLp.toLp 2 (fun i => if b i then 1 else -1), fun i => by
        by_cases h : b i <;> simp [h]⟩
      left_inv := fun p => by
        apply Subtype.ext; ext i
        rcases p.2 i with h | h <;> (simp [h]; try norm_num)
      right_inv := fun b => by
        ext i; by_cases h : b i <;> (simp [h]; try norm_num) }
  exact Fintype.ofEquiv (Fin n → Bool) e.symm

@[ext]
structure Lip0Q (n : ℕ) where
  fn : SignPt n → ℝ
  fn_zero : fn (signCubeOne n) = 0

namespace Lip0Q

instance (n : ℕ) : Zero (Lip0Q n) := ⟨⟨fun _ => 0, rfl⟩⟩
instance (n : ℕ) : Add (Lip0Q n) := ⟨fun u v => ⟨fun p => u.fn p + v.fn p, by simp [u.fn_zero, v.fn_zero]⟩⟩
instance (n : ℕ) : Neg (Lip0Q n) := ⟨fun u => ⟨fun p => -u.fn p, by simp [u.fn_zero]⟩⟩
instance (n : ℕ) : Sub (Lip0Q n) := ⟨fun u v => ⟨fun p => u.fn p - v.fn p, by simp [u.fn_zero, v.fn_zero]⟩⟩
instance (n : ℕ) : SMul ℝ (Lip0Q n) := ⟨fun c u => ⟨fun p => c * u.fn p, by simp [u.fn_zero]⟩⟩

@[simp] lemma zero_fn {n : ℕ} (p : SignPt n) : (0 : Lip0Q n).fn p = 0 := rfl
@[simp] lemma add_fn {n : ℕ} (u v : Lip0Q n) (p : SignPt n) : (u + v).fn p = u.fn p + v.fn p := rfl
@[simp] lemma neg_fn {n : ℕ} (u : Lip0Q n) (p : SignPt n) : (-u).fn p = -u.fn p := rfl
@[simp] lemma sub_fn {n : ℕ} (u v : Lip0Q n) (p : SignPt n) : (u - v).fn p = u.fn p - v.fn p := rfl
@[simp] lemma smul_fn {n : ℕ} (c : ℝ) (u : Lip0Q n) (p : SignPt n) : (c • u).fn p = c * u.fn p := rfl

instance (n : ℕ) : AddCommGroup (Lip0Q n) where
  add_assoc a b c := by ext p; simp [add_assoc]
  zero_add a := by ext p; simp
  add_zero a := by ext p; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext p; simp
  add_comm a b := by ext p; simp [add_comm]
  sub_eq_add_neg a b := by ext p; simp [sub_eq_add_neg]

instance (n : ℕ) : Module ℝ (Lip0Q n) where
  one_smul a := by ext p; simp
  mul_smul c d a := by ext p; simp [mul_assoc]
  smul_zero c := by ext p; simp
  smul_add c a b := by ext p; simp [mul_add]
  add_smul c d a := by ext p; simp [add_mul]
  zero_smul a := by ext p; simp

@[simp] lemma sum_fn {ι : Type*} {n : ℕ} (s : Finset ι) (u : ι → Lip0Q n) (p : SignPt n) :
    (∑ i ∈ s, u i).fn p = ∑ i ∈ s, (u i).fn p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

def lipRatio {n : ℕ} (u : Lip0Q n) (pq : SignPt n × SignPt n) : ℝ :=
  if pq.1 = pq.2 then 0 else |u.fn pq.1 - u.fn pq.2| / dist pq.1.1 pq.2.1

lemma lipRatio_nonneg {n : ℕ} (u : Lip0Q n) (pq : SignPt n × SignPt n) : 0 ≤ lipRatio u pq := by
  unfold lipRatio; split_ifs; exact le_rfl; positivity

def lipNorm {n : ℕ} (u : Lip0Q n) : ℝ :=
  (Finset.univ : Finset (SignPt n × SignPt n)).sup'
    ⟨(signCubeOne n, signCubeOne n), Finset.mem_univ _⟩ (lipRatio u)

lemma lipNorm_nonneg {n : ℕ} (u : Lip0Q n) : 0 ≤ lipNorm u :=
  (lipRatio_nonneg u (signCubeOne n, signCubeOne n)).trans
    (Finset.le_sup' (lipRatio u) (Finset.mem_univ _))

lemma lipRatio_le_lipNorm {n : ℕ} (u : Lip0Q n) (p q : SignPt n) :
    lipRatio u (p, q) ≤ lipNorm u :=
  Finset.le_sup' (lipRatio u) (Finset.mem_univ (p, q))

lemma abs_sub_le_lipNorm_mul_dist {n : ℕ} (u : Lip0Q n) (p q : SignPt n) :
    |u.fn p - u.fn q| ≤ lipNorm u * dist p.1 q.1 := by
  by_cases hpq : p = q
  · subst hpq; simp
  · have hdist : 0 < dist p.1 q.1 := dist_pos.mpr (fun h => hpq (Subtype.ext h))
    have hle := lipRatio_le_lipNorm u p q
    simp only [lipRatio, hpq, ↓reduceIte] at hle
    exact (div_le_iff₀ hdist).mp hle

lemma lipNorm_le_iff {n : ℕ} (u : Lip0Q n) {c : ℝ} (hc : 0 ≤ c) :
    lipNorm u ≤ c ↔ ∀ p q : SignPt n, |u.fn p - u.fn q| ≤ c * dist p.1 q.1 := by
  constructor
  · intro h p q
    exact (abs_sub_le_lipNorm_mul_dist u p q).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  · intro h
    unfold lipNorm
    refine Finset.sup'_le _ _ fun pq _ => ?_
    unfold lipRatio
    split_ifs with hpq
    · exact hc
    · have hdist : 0 < dist pq.1.1 pq.2.1 := dist_pos.mpr (fun heq => hpq (Subtype.ext heq))
      exact (div_le_iff₀ hdist).mpr (h pq.1 pq.2)

instance (n : ℕ) : Norm (Lip0Q n) := ⟨lipNorm⟩

lemma norm_def {n : ℕ} (u : Lip0Q n) : ‖u‖ = lipNorm u := rfl

theorem core (n : ℕ) : NormedSpace.Core ℝ (Lip0Q n) where
  norm_nonneg := lipNorm_nonneg
  norm_eq_zero_iff := fun u => by
    constructor
    · intro h0
      ext p
      have h := abs_sub_le_lipNorm_mul_dist u p (signCubeOne n)
      rw [show lipNorm u = 0 from h0, zero_mul, u.fn_zero, sub_zero] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    · intro h0; subst h0
      exact le_antisymm ((lipNorm_le_iff 0 le_rfl).mpr fun p q => by simp) (lipNorm_nonneg _)
  norm_smul := fun c u => by
    refine le_antisymm ?_ ?_
    · exact (lipNorm_le_iff (c • u) (mul_nonneg (abs_nonneg c) (lipNorm_nonneg u))).mpr fun p q => by
        have hu := abs_sub_le_lipNorm_mul_dist u p q
        simp only [smul_fn, ← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hu (abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc; simp [norm_def, lipNorm_nonneg]
      · have h1 := (lipNorm_le_iff (c⁻¹ • (c • u)) (mul_nonneg (abs_nonneg c⁻¹) (lipNorm_nonneg (c • u)))).mpr fun p q => by
          have hu := abs_sub_le_lipNorm_mul_dist (c • u) p q
          simp only [smul_fn, ← mul_sub, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa [← mul_sub, abs_mul] using hu) (abs_nonneg c⁻¹)
        rw [inv_smul_smul₀ hc, abs_inv] at h1
        have hpos : 0 < |c| := abs_pos.mpr hc
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        simpa [norm_def, ← mul_assoc, mul_inv_cancel₀ hpos.ne'] using this
  norm_triangle := fun u v =>
    (lipNorm_le_iff (u + v) (add_nonneg (lipNorm_nonneg u) (lipNorm_nonneg v))).mpr fun p q => by
      have hu := abs_sub_le_lipNorm_mul_dist u p q
      have hv := abs_sub_le_lipNorm_mul_dist v p q
      have htri : |(u.fn p + v.fn p) - (u.fn q + v.fn q)| ≤ |u.fn p - u.fn q| + |v.fn p - v.fn q| := by
        rw [show (u.fn p + v.fn p) - (u.fn q + v.fn q) = (u.fn p - u.fn q) + (v.fn p - v.fn q) by ring]
        exact abs_add_le _ _
      exact htri.trans (by linarith)

noncomputable instance (n : ℕ) : NormedAddCommGroup (Lip0Q n) :=
  NormedAddCommGroup.ofCore (core n)

noncomputable instance (n : ℕ) : NormedSpace ℝ (Lip0Q n) :=
  NormedSpace.ofCore (core n)

/-- Helper to construct an element of `Lip0Q n` from a function `u : Eucl n → ℝ`. -/
def ofFun {n : ℕ} (u : Eucl n → ℝ) : Lip0Q n :=
  ⟨fun p => u p.1 - u (signCubeOne n).1, by simp⟩

lemma norm_ofFun_le_of_lip {n : ℕ} {u : Eucl n → ℝ} {c : NNReal}
    (hu : LipschitzOnWith c u (signCube n)) :
    ‖ofFun u‖ ≤ (c : ℝ) := by
  refine (lipNorm_le_iff (ofFun u) c.coe_nonneg).mpr fun p q => ?_
  have h := hu.dist_le_mul p.1 p.2 q.1 q.2
  simpa [ofFun, Real.dist_eq] using h

end Lip0Q

/-! ### 2. Isometric evaluation map `δ : signCube n → DualLip0Q.{u} n` -/

/-- The Banach space `ULift.{u} (StrongDual ℝ (Lip0Q n))`. -/
abbrev DualLip0Q.{u} (n : ℕ) := ULift.{u} (StrongDual ℝ (Lip0Q n))

noncomputable instance instNormedAddCommGroupULift {α : Type*} [NormedAddCommGroup α] :
    NormedAddCommGroup (ULift.{u} α) :=
  NormedAddCommGroup.induced (ULift.{u} α) α
    ({ toFun := ULift.down
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : ULift.{u} α →+ α)
    ULift.down_injective

noncomputable instance instNormedSpaceULift {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] :
    NormedSpace ℝ (ULift.{u} α) where
  norm_smul_le c x := norm_smul_le c x.down

instance instCompleteSpaceULift {α : Type*} [NormedAddCommGroup α] [CompleteSpace α] :
    CompleteSpace (ULift.{u} α) :=
  completeSpace_iff_isComplete_univ.mpr <| by
    have he : IsUniformEmbedding (ULift.down : ULift.{u} α → α) :=
      (show Isometry (ULift.down : ULift.{u} α → α) from fun _ _ => rfl).isUniformEmbedding
    refine (he.isComplete_iff).mp ?_
    rw [Set.image_univ, Set.range_eq_univ.mpr fun y => ⟨ULift.up y, rfl⟩]
    exact isComplete_univ

def deltaEvalCLM {n : ℕ} (p : SignPt n) : StrongDual ℝ (Lip0Q n) :=
  LinearMap.mkContinuous
    ({ toFun := fun u : Lip0Q n => u.fn p
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Lip0Q n →ₗ[ℝ] ℝ)
    (dist p.1 (signCubeOne n).1)
    (fun u => by
      have h := Lip0Q.abs_sub_le_lipNorm_mul_dist u p (signCubeOne n)
      rw [u.fn_zero, sub_zero] at h
      simpa [Real.norm_eq_abs, Lip0Q.norm_def, mul_comm] using h)

noncomputable def deltaEval.{u} (n : ℕ) (x : Eucl n) : DualLip0Q.{u} n := by
  classical
  exact if hx : x ∈ signCube n then ULift.up (deltaEvalCLM ⟨x, hx⟩) else 0

lemma deltaEval_of_mem.{u} {n : ℕ} {x : Eucl n} (hx : x ∈ signCube n) :
    deltaEval.{u} n x = ULift.up (deltaEvalCLM ⟨x, hx⟩) := by
  classical
  simp [deltaEval, hx]

lemma deltaEval_lipschitz_on_signCube.{u} (n : ℕ) :
    LipschitzOnWith 1 (deltaEval.{u} n) (signCube n) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, NNReal.coe_one, one_mul, deltaEval_of_mem hx, deltaEval_of_mem hy]
  change ‖deltaEvalCLM ⟨x, hx⟩ - deltaEvalCLM ⟨y, hy⟩‖ ≤ dist x y
  refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun u => ?_
  have h := Lip0Q.abs_sub_le_lipNorm_mul_dist u ⟨x, hx⟩ ⟨y, hy⟩
  simpa [deltaEvalCLM, Real.norm_eq_abs, Lip0Q.norm_def, mul_comm] using h

lemma deltaEval_isometry.{u} (n : ℕ) {x y : Eucl n} (hx : x ∈ signCube n) (hy : y ∈ signCube n) :
    ‖deltaEval.{u} n x - deltaEval.{u} n y‖ = dist x y := by
  refine le_antisymm ?_ ?_
  · have h := (deltaEval_lipschitz_on_signCube.{u} n).dist_le_mul x hx y hy
    simpa [dist_eq_norm] using h
  · let uw : Lip0Q n := Lip0Q.ofFun (fun z => dist z y)
    have huw_norm : ‖uw‖ ≤ 1 := by
      refine (Lip0Q.lipNorm_le_iff uw zero_le_one).mpr fun p q => ?_
      rw [one_mul]
      simpa [uw, Lip0Q.ofFun, abs_sub_comm] using abs_dist_sub_le p.1 q.1 y
    have hval : (deltaEvalCLM ⟨x, hx⟩ - deltaEvalCLM ⟨y, hy⟩) uw = dist x y := by
      simp [deltaEvalCLM, uw, Lip0Q.ofFun]
    have hbound := (deltaEvalCLM ⟨x, hx⟩ - deltaEvalCLM ⟨y, hy⟩).le_opNorm uw
    rw [hval, Real.norm_of_nonneg dist_nonneg] at hbound
    have hmul : ‖deltaEvalCLM ⟨x, hx⟩ - deltaEvalCLM ⟨y, hy⟩‖ * ‖uw‖ ≤
        ‖deltaEvalCLM ⟨x, hx⟩ - deltaEvalCLM ⟨y, hy⟩‖ * 1 :=
      mul_le_mul_of_nonneg_left huw_norm (norm_nonneg _)
    rw [deltaEval_of_mem hx, deltaEval_of_mem hy]
    change dist x y ≤ ‖deltaEvalCLM ⟨x, hx⟩ - deltaEvalCLM ⟨y, hy⟩‖
    linarith

/-! ### 3. Extension operator `extOp` -/

/-- Linear operator `T u x = u(1) + ⟨F x, u - u(1)⟩`. -/
def extOp {n : ℕ} (F : Eucl n → DualLip0Q.{u} n) (u : Eucl n → ℝ) (x : Eucl n) : ℝ :=
  u (signCubeOne n).1 + (F x).down (Lip0Q.ofFun u)

lemma extOp_eq_self {n : ℕ} {F : Eucl n → DualLip0Q.{u} n}
    (hF_ext : ∀ x ∈ signCube n, F x = deltaEval.{u} n x)
    (u : Eucl n → ℝ) {v : Eucl n} (hv : v ∈ signCube n) :
    extOp F u v = u v := by
  simp [extOp, hF_ext v hv, deltaEval_of_mem hv, deltaEvalCLM, Lip0Q.ofFun]

lemma extOp_lipschitz {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F)
    {u : Eucl n → ℝ} {c : NNReal} (hu : LipschitzOnWith c u (signCube n)) :
    LipschitzWith ⟨L * (c : ℝ), mul_nonneg hL c.coe_nonneg⟩ (extOp F u) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm]
  have heq : extOp F u x - extOp F u y = ((F x).down - (F y).down) (Lip0Q.ofFun u) := by
    simp [extOp]
  rw [heq]
  have h1 := ((F x).down - (F y).down).le_opNorm (Lip0Q.ofFun u)
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖(F x).down - (F y).down‖ ≤ L * ‖x - y‖ := by
    have := hF_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this
  have h3 := Lip0Q.norm_ofFun_le_of_lip hu
  calc |((F x).down - (F y).down) (Lip0Q.ofFun u)|
      ≤ ‖(F x).down - (F y).down‖ * ‖Lip0Q.ofFun u‖ := h1
    _ ≤ (L * ‖x - y‖) * (c : ℝ) := by gcongr
    _ = L * (c : ℝ) * ‖x - y‖ := by ring

lemma extOp_signExpect_sgn_mul_uEps {n : ℕ} (F : Eucl n → DualLip0Q.{u} n)
    (J : Finset (Fin n)) {i : Fin n} (hi : i ∈ J) (x : Eucl n) :
    signExpect n (fun ε => sgnBool (ε i) * extOp F (uEps J ε) x) =
      (muSet J / (J.card : ℝ)) * extOp F (fun v => v i) x := by
  unfold extOp signExpect
  have hlin_fn : Lip0Q.ofFun (fun v => ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * uEps J ε v) =
      ((2 : ℝ) ^ n)⁻¹ • ∑ ε : Fin n → Bool, sgnBool (ε i) • Lip0Q.ofFun (uEps J ε) := by
    ext p
    simp [Lip0Q.ofFun, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
  have hagree : Lip0Q.ofFun (fun v => ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * uEps J ε v) =
      (muSet J / (J.card : ℝ)) • Lip0Q.ofFun (fun v => v i) := by
    ext p
    simp only [Lip0Q.ofFun, Lip0Q.smul_fn]
    have h1 := signExpect_sgn_mul_uEps_eq J p.2 hi
    have h2 := signExpect_sgn_mul_uEps_eq J (signCubeOne n).2 hi
    unfold signExpect at h1 h2
    rw [h1, h2]; ring
  have hconst : ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * uEps J ε (signCubeOne n).1 =
      (muSet J / (J.card : ℝ)) * (signCubeOne n).1 i :=
    signExpect_sgn_mul_uEps_eq J (signCubeOne n).2 hi
  have hmap : ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * (F x).down (Lip0Q.ofFun (uEps J ε)) =
      (muSet J / (J.card : ℝ)) * (F x).down (Lip0Q.ofFun (fun v => v i)) := by
    have h := congr_arg (F x).down (hlin_fn.symm.trans hagree)
    simp only [map_smul, map_sum, smul_eq_mul] at h
    exact h
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) *
          (uEps J ε (signCubeOne n).1 + (F x).down (Lip0Q.ofFun (uEps J ε)))
      = ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * uEps J ε (signCubeOne n).1 +
          ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * (F x).down (Lip0Q.ofFun (uEps J ε)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
    _ = (muSet J / (J.card : ℝ)) * ((signCubeOne n).1 i + (F x).down (Lip0Q.ofFun (fun v => v i))) := by
        rw [hconst, hmap, mul_add]

end EuclideanLattice
end ModuleLowerBound

/-! ==== Module 15/18: EuclideanLattice/LowerBoundMain.lean ==== -/
section ModuleLowerBoundMain

open MeasureTheory Filter Topology Real

namespace EuclideanLattice

/-! ### 1. Gaussian-smoothed coordinate functions and divergence bound -/

def basisVec {n : ℕ} (i : Fin n) : Eucl n := EuclideanSpace.single i (1 : ℝ)

lemma basisVec_norm {n : ℕ} (i : Fin n) : ‖basisVec i‖ = 1 := by
  simp [basisVec]

lemma inner_basisVec {n : ℕ} (w : Eucl n) (i : Fin n) : inner ℝ w (basisVec i) = w i := by
  simp [basisVec, EuclideanSpace.inner_single_right]

def gCoord {n : ℕ} (F : Eucl n → DualLip0Q.{u} n) (i : Fin n) (x : Eucl n) : ℝ :=
  extOp F (fun v => v i) x

def gSmooth {n : ℕ} (F : Eucl n → DualLip0Q.{u} n) (σ : ℝ) (i : Fin n) (x : Eucl n) : ℝ :=
  gaussSmooth σ (gCoord F i) x

def gSmoothDeriv {n : ℕ} (F : Eucl n → DualLip0Q.{u} n) (σ : ℝ) (i : Fin n) (x : Eucl n) : ℝ :=
  σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) * gCoord F i (x + σ • w)

lemma coord_lipschitz_on_signCube {n : ℕ} (i : Fin n) :
    LipschitzOnWith 1 (fun v : Eucl n => v i) (signCube n) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

lemma linComb_lipschitz_on_signCube {n : ℕ} (a : Eucl n) (ha : ‖a‖ = 1) :
    LipschitzOnWith 1 (fun v : Eucl n => inner ℝ a v) (signCube n) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, ← inner_sub_right]
  have := abs_real_inner_le_norm a (x - y)
  simpa [ha] using this

lemma gCoord_lipschitz {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) (i : Fin n) :
    LipschitzWith ⟨L, hL⟩ (gCoord F i) := by
  have h := extOp_lipschitz hL hF_lip (coord_lipschitz_on_signCube i)
  have hK : (⟨L * (1 : NNReal), mul_nonneg hL (NNReal.coe_nonneg 1)⟩ : NNReal) = ⟨L, hL⟩ := by
    ext; simp
  exact hK ▸ h

lemma gSmooth_hasDerivAt_coord {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) {σ : ℝ} (hσ : 0 < σ) (i : Fin n) (x : Eucl n) :
    HasDerivAt (fun t : ℝ => gSmooth F σ i (x + t • basisVec i)) (gSmoothDeriv F σ i x) 0 := by
  have h := hasDerivAt_gaussSmooth_line_simple (gCoord_lipschitz hL hF_lip i) hσ x (basisVec_norm i)
  have heq : gSmoothDeriv F σ i x =
      σ⁻¹ • ∫ w : Eucl n, (inner ℝ w (basisVec i) * gaussPDF n w) • gCoord F i (x + σ • w) := by
    simp [gSmoothDeriv, inner_basisVec, smul_eq_mul]
  rw [heq]; exact h

lemma gSmooth_hasDerivAt_line {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) {σ : ℝ} (hσ : 0 < σ) (i : Fin n) (x : Eucl n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gSmooth F σ i (x + s • basisVec i))
      (gSmoothDeriv F σ i (x + t • basisVec i)) t := by
  have h0 := gSmooth_hasDerivAt_coord hL hF_lip hσ i (x + t • basisVec i)
  have hlin : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hshift := HasDerivAt.comp (h := fun s : ℝ => s - t) t
    (by simpa [sub_self] using h0) hlin
  simpa [Function.comp_def, add_assoc, ← add_smul] using hshift

lemma gSmoothDeriv_abs_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) {σ : ℝ} (hσ : 0 < σ) (i : Fin n) (x : Eucl n) :
    |gSmoothDeriv F σ i x| ≤ L := by
  have hd := gSmooth_hasDerivAt_coord hL hF_lip hσ i x
  have hlip : LipschitzWith ⟨L, hL⟩ (gSmooth F σ i) :=
    gaussSmooth_lipschitz (gCoord_lipschitz hL hF_lip i) σ
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • (gSmooth F σ i (x + t • basisVec i) - gSmooth F σ i x))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (gSmoothDeriv F σ i x)) := by
    simpa [hasDerivAt_iff_tendsto_slope, slope_def_module] using hd.tendsto_slope_zero
  refine le_of_tendsto (hlim.norm) (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
  have h := hlip.dist_le_mul (x + t • basisVec i) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, basisVec_norm, mul_one,
    Real.norm_eq_abs] at h
  have hpos : 0 < |t| := abs_pos.mpr ht_ne
  have h' : |gSmooth F σ i (x + t • basisVec i) - gSmooth F σ i x| ≤ L * |t| := h
  calc |t|⁻¹ * |gSmooth F σ i (x + t • basisVec i) - gSmooth F σ i x|
      ≤ |t|⁻¹ * (L * |t|) := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hpos.le)
    _ = L := by field_simp [hpos.ne']

lemma gSmoothDeriv_continuous {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) {σ : ℝ} (hσ : 0 < σ) (i : Fin n) :
    Continuous (gSmoothDeriv F σ i) := by
  have hlip := gCoord_lipschitz hL hF_lip i
  have hcont_int : Continuous (fun x : Eucl n =>
      ∫ w : Eucl n, (w i * gaussPDF n w) * gCoord F i (x + σ • w)) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let bound : Eucl n → ℝ := fun w =>
      (‖w‖ * gaussPDF n w) * (|gCoord F i x₀| + L * (1 + σ * ‖w‖))
    have hbound_int : Integrable bound volume := by
      have h1 := integrable_norm_pow_exp_neg_div_four n 1
      have h2 := integrable_norm_pow_exp_neg_div_four n 2
      have hdom := ((h1.const_mul (|gCoord F i x₀| + L)).add (h2.const_mul (L * σ))).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ n)
      refine hdom.mono' ?_ ?_
      · exact ((continuous_norm.mul (gaussPDF_continuous n)).mul
          (continuous_const.add (continuous_const.mul (continuous_const.add
            (continuous_const.mul continuous_norm))))).aestronglyMeasurable
      · filter_upwards with w
        have hg_nn : 0 ≤ gaussPDF n w := (gaussPDF_pos n w).le
        dsimp only [bound, Pi.add_apply]
        rw [Real.norm_of_nonneg (by positivity), gaussPDF_eq_exp]
        have hexp : Real.exp (-‖w‖ ^ 2 / 2) ≤ Real.exp (-‖w‖ ^ 2 / 4) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖])
        have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ n := by positivity
        calc ‖w‖ * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖w‖ ^ 2 / 2)) *
              (|gCoord F i x₀| + L * (1 + σ * ‖w‖))
            ≤ ‖w‖ * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖w‖ ^ 2 / 4)) *
              (|gCoord F i x₀| + L * (1 + σ * ‖w‖)) := by gcongr
          _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ n *
              ((|gCoord F i x₀| + L) * (‖w‖ ^ 1 * Real.exp (-‖w‖ ^ 2 / 4)) +
               (L * σ) * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / 4))) := by ring
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.of_forall fun x => ?_
      have hc1 : Continuous (fun w : Eucl n => w i) :=
        (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
      have hc2 : Continuous (fun w : Eucl n => gaussPDF n w) := gaussPDF_continuous n
      have hc3 : Continuous (fun w : Eucl n => gCoord F i (x + σ • w)) :=
        hlip.continuous.comp (continuous_const.add (continuous_id.const_smul σ))
      exact ((hc1.mul hc2).mul hc3).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      filter_upwards with w
      have hg_nn : 0 ≤ gaussPDF n w := (gaussPDF_pos n w).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hg_nn]
      have hwi : |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
      have hgx : |gCoord F i (x + σ • w)| ≤ |gCoord F i x₀| + L * (1 + σ * ‖w‖) := by
        have hd := hlip.dist_le_mul (x + σ • w) x₀
        rw [Real.dist_eq, dist_eq_norm] at hd
        have hnorm : ‖x + σ • w - x₀‖ ≤ 1 + σ * ‖w‖ := by
          calc ‖x + σ • w - x₀‖ = ‖(x - x₀) + σ • w‖ := by congr 1; abel
            _ ≤ ‖x - x₀‖ + ‖σ • w‖ := norm_add_le _ _
            _ ≤ 1 + σ * ‖w‖ := by
                rw [norm_smul, Real.norm_of_nonneg hσ.le]
                linarith [show ‖x - x₀‖ < 1 by simpa [Metric.mem_ball, dist_eq_norm] using hx]
        have habs := abs_sub_abs_le_abs_sub (gCoord F i (x + σ • w)) (gCoord F i x₀)
        calc |gCoord F i (x + σ • w)|
            ≤ |gCoord F i x₀| + |gCoord F i (x + σ • w) - gCoord F i x₀| := by linarith
          _ ≤ |gCoord F i x₀| + L * ‖x + σ • w - x₀‖ := by
              have hd' : |gCoord F i (x + σ • w) - gCoord F i x₀| ≤ L * ‖x + σ • w - x₀‖ := hd
              linarith
          _ ≤ |gCoord F i x₀| + L * (1 + σ * ‖w‖) := by gcongr
      dsimp only [bound]
      gcongr
    · filter_upwards with w
      exact (continuous_const.mul (hlip.continuous.comp
        (continuous_id.add continuous_const))).continuousAt
  exact continuous_const.mul hcont_int

/-- Pointwise divergence bound on the smoothed extension `g^{(σ)}`:
`|(1/k) ∑ i ∈ J, ∂_i g_i^{(σ)}(x)| ≤ L * √k / μ_k`. -/
theorem gSmooth_div_bound {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) {σ : ℝ} (hσ : 0 < σ)
    (J : Finset (Fin n)) (hJ : 1 ≤ J.card) (x : Eucl n) :
    |(J.card : ℝ)⁻¹ * ∑ i ∈ J, gSmoothDeriv F σ i x| ≤
      L * Real.sqrt (J.card : ℝ) / muSet J := by
  have hk_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr (by omega)
  have hmu_pos : 0 < muSet J := by
    have hge := muSet_ge J
    have : 0 < (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (J.card : ℝ) ^ (3 / 4 : ℝ) := by positivity
    linarith
  -- Identity: (muSet J / k) * ∑ i ∈ J, ∂_i g_i^{(σ)}(x) = E_ε [D_{v_ε} (gaussSmooth σ (T u_ε))(x)]
  have hsm_eq : ∀ i ∈ J,
      signExpect n (fun ε => sgnBool (ε i) * gaussSmooth σ (extOp F (uEps J ε)) x) =
        (muSet J / (J.card : ℝ)) * gSmooth F σ i x := by
    intro i hi
    unfold signExpect gSmooth gCoord gaussSmooth
    have hint : ∀ ε : Fin n → Bool,
        Integrable (fun w : Eucl n => gaussPDF n w • extOp F (uEps J ε) (x + σ • w)) volume :=
      fun ε => integrable_gaussPDF_smul_of_lip
        (extOp_lipschitz hL hF_lip (uEps_lipschitz_on_signCube J ε)) σ x
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
            sgnBool (ε i) * ∫ w : Eucl n, gaussPDF n w • extOp F (uEps J ε) (x + σ • w)
        = ∫ w : Eucl n, ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
            sgnBool (ε i) * (gaussPDF n w • extOp F (uEps J ε) (x + σ • w)) := by
          rw [integral_const_mul, integral_finsetSum _ fun ε _ => (hint ε).const_mul _]
          simp_rw [integral_const_mul]
      _ = ∫ w : Eucl n, gaussPDF n w •
            ((muSet J / (J.card : ℝ)) * extOp F (fun v => v i) (x + σ • w)) := by
          congr 1; ext w
          have hpt := extOp_signExpect_sgn_mul_uEps F J hi (x + σ • w)
          unfold signExpect at hpt
          simp only [smul_eq_mul]
          calc ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
                  sgnBool (ε i) * (gaussPDF n w * extOp F (uEps J ε) (x + σ • w))
              = gaussPDF n w * (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
                  sgnBool (ε i) * extOp F (uEps J ε) (x + σ • w)) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro ε _; ring
            _ = gaussPDF n w * ((muSet J / (J.card : ℝ)) * extOp F (fun v => v i) (x + σ • w)) := by
                rw [hpt]
      _ = (muSet J / (J.card : ℝ)) * ∫ w : Eucl n,
            gaussPDF n w • extOp F (fun v => v i) (x + σ • w) := by
          rw [← integral_const_mul]; congr 1; ext w; simp only [smul_eq_mul]; ring
  -- Rewrite the LHS as E_ε [D_{v_ε} (T u_ε)^{(σ)}(x)] via derivative linearity at 0
  let vEps : (Fin n → Bool) → Eucl n := fun ε => WithLp.toLp 2 (fun i => if i ∈ J then sgnBool (ε i) else 0)
  have hvEps_norm : ∀ ε, ‖vEps ε‖ = Real.sqrt (J.card : ℝ) := by
    intro ε
    have hsq : ‖vEps ε‖ ^ 2 = (J.card : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(vEps ε) i‖ ^ 2
          = ∑ i ∈ J, (sgnBool (ε i)) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · apply Finset.sum_congr rfl; intro i hi; simp [vEps, hi, Real.norm_eq_abs]
            · intro i _ hi; simp [vEps, hi]
        _ = (J.card : ℝ) := by simp [sgnBool_sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  -- Bound each directional derivative directly using the reflection-free formula
  have hderiv_id : (muSet J / (J.card : ℝ)) * ∑ i ∈ J, gSmoothDeriv F σ i x =
      signExpect n (fun ε =>
        σ⁻¹ * ∫ w : Eucl n, (inner ℝ w (vEps ε) * gaussPDF n w) *
          extOp F (uEps J ε) (x + σ • w)) := by
    have hLHS : (muSet J / (J.card : ℝ)) * ∑ i ∈ J, gSmoothDeriv F σ i x =
        ∑ i ∈ J, signExpect n (fun ε =>
          sgnBool (ε i) * (σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
      have hint_w : ∀ ε : Fin n → Bool,
          Integrable (fun w : Eucl n => (w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)) volume := by
        intro ε
        have h := integrable_inner_gaussPDF_smul_of_lip
          (extOp_lipschitz hL hF_lip (uEps_lipschitz_on_signCube J ε)) σ x (basisVec i)
        simpa [inner_basisVec, smul_eq_mul] using h
      unfold signExpect gSmoothDeriv
      calc (muSet J / (J.card : ℝ)) * (σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) * gCoord F i (x + σ • w))
          = σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) *
              ((muSet J / (J.card : ℝ)) * gCoord F i (x + σ • w)) := by
            rw [mul_left_comm, ← integral_const_mul]
            congr 1; apply integral_congr_ae; filter_upwards with w; ring
        _ = σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) *
              (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * extOp F (uEps J ε) (x + σ • w)) := by
            congr 1; congr 1; ext w
            rw [show ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * extOp F (uEps J ε) (x + σ • w) =
              signExpect n (fun ε => sgnBool (ε i) * extOp F (uEps J ε) (x + σ • w)) from rfl]
            rw [extOp_signExpect_sgn_mul_uEps F J hi (x + σ • w)]; rfl
        _ = ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
              sgnBool (ε i) * (σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)) := by
            have hrew : (fun w : Eucl n => (w i * gaussPDF n w) *
                (((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool, sgnBool (ε i) * extOp F (uEps J ε) (x + σ • w))) =
                fun w => ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
                  sgnBool (ε i) * ((w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)) := by
              ext w
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro ε _; ring
            rw [hrew, integral_const_mul, integral_finsetSum _ fun ε _ => (hint_w ε).const_mul _]
            simp_rw [integral_const_mul]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ε _; ring
    rw [hLHS, ← signExpect_sum]
    congr 1; ext ε
    have hint_w : ∀ i ∈ J,
        Integrable (fun w : Eucl n => (w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)) volume := by
      intro i _
      have h := integrable_inner_gaussPDF_smul_of_lip
        (extOp_lipschitz hL hF_lip (uEps_lipschitz_on_signCube J ε)) σ x (basisVec i)
      simpa [inner_basisVec, smul_eq_mul] using h
    calc ∑ i ∈ J, sgnBool (ε i) * (σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w))
        = σ⁻¹ * ∑ i ∈ J, ∫ w : Eucl n, (sgnBool (ε i) * w i * gaussPDF n w) *
            extOp F (uEps J ε) (x + σ • w) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          calc sgnBool (ε i) * (σ⁻¹ * ∫ w : Eucl n, (w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w))
              = σ⁻¹ * (sgnBool (ε i) * ∫ w : Eucl n, (w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)) := by ring
            _ = σ⁻¹ * ∫ w : Eucl n, sgnBool (ε i) * ((w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)) := by
                rw [integral_const_mul]
            _ = σ⁻¹ * ∫ w : Eucl n, (sgnBool (ε i) * w i * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w) := by
                congr 2; ext w; ring
      _ = σ⁻¹ * ∫ w : Eucl n, (inner ℝ w (vEps ε) * gaussPDF n w) *
            extOp F (uEps J ε) (x + σ • w) := by
          rw [← integral_finsetSum J fun i hi => by
            have := (hint_w i hi).const_mul (sgnBool (ε i))
            convert this using 1; ext w; ring]
          congr 1; congr 1; ext w
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ J)]
          · apply Finset.sum_congr rfl; intro i hi; simp [vEps, hi]
          · intro i _ hi; simp [vEps, hi]
  -- Bound each term by L * √k using the Lipschitz property of gaussSmooth σ (extOp F (uEps J ε))
  have hterm_le : ∀ ε : Fin n → Bool,
      |σ⁻¹ * ∫ w : Eucl n, (inner ℝ w (vEps ε) * gaussPDF n w) *
          extOp F (uEps J ε) (x + σ • w)| ≤ L * Real.sqrt (J.card : ℝ) := by
    intro ε
    have hnorm_pos : 0 < ‖vEps ε‖ := by rw [hvEps_norm]; exact Real.sqrt_pos.mpr hk_pos
    let u : Eucl n := ‖vEps ε‖⁻¹ • vEps ε
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    have hlip_u := extOp_lipschitz hL hF_lip (uEps_lipschitz_on_signCube J ε)
    have hlip_u' : LipschitzWith ⟨L, hL⟩ (extOp F (uEps J ε)) := by
      convert hlip_u using 1; simp
    have hd := hasDerivAt_gaussSmooth_line_simple hlip_u' hσ x hu_norm
    have hglip : LipschitzWith ⟨L, hL⟩ (gaussSmooth σ (extOp F (uEps J ε))) :=
      gaussSmooth_lipschitz hlip_u' σ
    have hlim : Tendsto (fun t : ℝ => t⁻¹ * (gaussSmooth σ (extOp F (uEps J ε)) (x + t • u) -
        gaussSmooth σ (extOp F (uEps J ε)) x))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (σ⁻¹ * ∫ w : Eucl n, (inner ℝ w u * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w))) := by
      simpa [hasDerivAt_iff_tendsto_slope, slope_def_module, smul_eq_mul] using hd.tendsto_slope_zero
    have hbound_u : |σ⁻¹ * ∫ w : Eucl n, (inner ℝ w u * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)| ≤ L := by
      refine le_of_tendsto hlim.norm (eventually_nhdsWithin_of_forall fun t ht => ?_)
      have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      simp only [Real.norm_eq_abs, abs_mul, abs_inv]
      have h := hglip.dist_le_mul (x + t • u) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs] at h
      have hpos : 0 < |t| := abs_pos.mpr ht_ne
      have h' : |gaussSmooth σ (extOp F (uEps J ε)) (x + t • u) - gaussSmooth σ (extOp F (uEps J ε)) x| ≤ L * |t| := h
      calc |t|⁻¹ * |gaussSmooth σ (extOp F (uEps J ε)) (x + t • u) - gaussSmooth σ (extOp F (uEps J ε)) x|
          ≤ |t|⁻¹ * (L * |t|) := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hpos.le)
        _ = L := by field_simp [hpos.ne']
    have hscale : σ⁻¹ * ∫ w : Eucl n, (inner ℝ w (vEps ε) * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w) =
        ‖vEps ε‖ * (σ⁻¹ * ∫ w : Eucl n, (inner ℝ w u * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)) := by
      rw [← mul_assoc, mul_comm ‖vEps ε‖ σ⁻¹, mul_assoc]
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      simp only [u, inner_smul_right]
      have hne : ‖vEps ε‖ ≠ 0 := hnorm_pos.ne'
      field_simp [hne]
    rw [hscale, abs_mul, abs_of_nonneg hnorm_pos.le, hvEps_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right hbound_u (Real.sqrt_nonneg _)
  -- Conclude!
  have hmain : |(muSet J / (J.card : ℝ)) * ∑ i ∈ J, gSmoothDeriv F σ i x| ≤ L * Real.sqrt (J.card : ℝ) := by
    rw [hderiv_id]
    unfold signExpect
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
    calc ((2 : ℝ) ^ n)⁻¹ * |∑ ε : Fin n → Bool,
            σ⁻¹ * ∫ w : Eucl n, (inner ℝ w (vEps ε) * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)|
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ ε : Fin n → Bool,
            |σ⁻¹ * ∫ w : Eucl n, (inner ℝ w (vEps ε) * gaussPDF n w) * extOp F (uEps J ε) (x + σ • w)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _ε : Fin n → Bool, (L * Real.sqrt (J.card : ℝ)) := by
          gcongr; exact hterm_le _
      _ = L * Real.sqrt (J.card : ℝ) := signExpect_const n _
  rw [abs_mul, abs_of_pos (div_pos hmu_pos hk_pos)] at hmain
  rw [abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
  rw [le_div_iff₀ hmu_pos]
  calc (J.card : ℝ)⁻¹ * |∑ i ∈ J, gSmoothDeriv F σ i x| * muSet J
      = muSet J / (J.card : ℝ) * |∑ i ∈ J, gSmoothDeriv F σ i x| := by ring
    _ ≤ L * Real.sqrt (J.card : ℝ) := hmain

/-! ### 2. `gSmooth` as a vector map `Eucl n → Eucl n` is `L`-Lipschitz -/

lemma gSmoothVec_lipschitz {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) (σ : ℝ) (x y : Eucl n) :
    Real.sqrt (∑ i : Fin n, (gSmooth F σ i x - gSmooth F σ i y) ^ 2) ≤ L * ‖x - y‖ := by
  let d : Eucl n := WithLp.toLp 2 (fun i => gSmooth F σ i x - gSmooth F σ i y)
  have hd_norm : ‖d‖ = Real.sqrt (∑ i : Fin n, (gSmooth F σ i x - gSmooth F σ i y) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg d), EuclideanSpace.norm_sq_eq]
    simp [d, Real.norm_eq_abs]
  rw [← hd_norm]
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; positivity
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  let a : Eucl n := ‖d‖⁻¹ • d
  have ha : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hlin_eq : ∀ z : Eucl n,
      extOp F (fun v => inner ℝ a v) z = ∑ i : Fin n, a i * gCoord F i z := by
    intro z
    unfold extOp gCoord
    have hsum_fn : ∀ (s : Finset (Fin n)) (g : Fin n → Lip0Q n) (p : SignPt n),
        (∑ i ∈ s, g i).fn p = ∑ i ∈ s, (g i).fn p := by
      intro s g p
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        change (g j).fn p + (∑ i ∈ s, g i).fn p = (g j).fn p + ∑ i ∈ s, (g i).fn p
        rw [ih]
    have hof : Lip0Q.ofFun (fun v => inner ℝ a v) = ∑ i : Fin n, a i • Lip0Q.ofFun (fun v => v i) := by
      ext p
      rw [hsum_fn]
      simp only [Lip0Q.ofFun, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      change p.val i * a i - (signCubeOne n).val i * a i = a i * (p.val i - (signCubeOne n).val i)
      ring
    rw [hof, map_sum]
    simp only [map_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    unfold extOp; ring
  have hsm_eq : ∀ z : Eucl n,
      gaussSmooth σ (extOp F (fun v => inner ℝ a v)) z = ∑ i : Fin n, a i * gSmooth F σ i z := by
    intro z
    unfold gaussSmooth gSmooth
    have hint : ∀ i : Fin n,
        Integrable (fun w : Eucl n => gaussPDF n w • gCoord F i (z + σ • w)) volume :=
      fun i => integrable_gaussPDF_smul_of_lip (gCoord_lipschitz hL hF_lip i) σ z
    calc ∫ w : Eucl n, gaussPDF n w • extOp F (fun v => inner ℝ a v) (z + σ • w)
        = ∫ w : Eucl n, ∑ i : Fin n, a i * (gaussPDF n w • gCoord F i (z + σ • w)) := by
          congr 1; ext w; rw [hlin_eq]
          simp only [smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i : Fin n, a i * ∫ w : Eucl n, gaussPDF n w • gCoord F i (z + σ • w) := by
          rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
          simp_rw [integral_const_mul]
  have hlip_a : LipschitzWith ⟨L, hL⟩ (gaussSmooth σ (extOp F (fun v => inner ℝ a v))) := by
    have h1 := extOp_lipschitz hL hF_lip (linComb_lipschitz_on_signCube a ha)
    have h1' : LipschitzWith ⟨L, hL⟩ (extOp F (fun v => inner ℝ a v)) := by convert h1 using 1; simp
    exact gaussSmooth_lipschitz h1' σ
  have hval : gaussSmooth σ (extOp F (fun v => inner ℝ a v)) x -
      gaussSmooth σ (extOp F (fun v => inner ℝ a v)) y = ‖d‖ := by
    rw [hsm_eq, hsm_eq, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n, (a i * gSmooth F σ i x - a i * gSmooth F σ i y)
        = ∑ i : Fin n, (‖d‖⁻¹ * (d i) ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; simp [a, d]; ring
      _ = ‖d‖⁻¹ * ∑ i : Fin n, (d i) ^ 2 := by rw [← Finset.mul_sum]
      _ = ‖d‖⁻¹ * ‖d‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
      _ = ‖d‖ := by field_simp [hpos.ne']
  have hbound := hlip_a.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, hval, abs_of_nonneg hpos.le] at hbound
  exact hbound

end EuclideanLattice
end ModuleLowerBoundMain

/-! ==== Module 16/18: EuclideanLattice/Flux.lean ==== -/
section ModuleFlux

open MeasureTheory Filter Topology Real

namespace EuclideanLattice

/-! ### 1. Uniform probability measure on `[-1, 1]^n` and single-coordinate Fubini -/

def pmOne1D : Measure ℝ := (2 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

instance isProbabilityMeasure_pmOne1D : IsProbabilityMeasure pmOne1D := by
  constructor
  simp [pmOne1D, Real.volume_Icc]
  norm_num [show (1 : ℝ) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def pmOneMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => pmOne1D

instance isProbabilityMeasure_pmOneMeasure (n : ℕ) : IsProbabilityMeasure (pmOneMeasure n) := by
  unfold pmOneMeasure
  infer_instance

def setCoord {n : ℕ} (y : Eucl n) (j : Fin n) (t : ℝ) : Eucl n :=
  WithLp.toLp 2 (Function.update y.ofLp j t)

def mixPt {n : ℕ} (I : Finset (Fin n)) (ω : Fin n → ℝ) (y : Eucl n) : Eucl n :=
  WithLp.toLp 2 (fun i => if i ∈ I then ω i else y i)

def sgnVec {n : ℕ} (ε : Fin n → Bool) : Eucl n :=
  WithLp.toLp 2 (fun i => sgnBool (ε i))

lemma sgnVec_mem_signCube {n : ℕ} (ε : Fin n → Bool) : sgnVec ε ∈ signCube n := by
  intro i
  change sgnBool (ε i) = -1 ∨ sgnBool (ε i) = 1
  cases ε i <;> simp [sgnBool]

lemma mixPt_update_eq_add_smul {n : ℕ} {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I)
    (ω : Fin n → ℝ) (y : Eucl n) (t : ℝ) :
    mixPt (insert j I) (Function.update ω j t) y =
      mixPt I ω (setCoord y j 0) + t • basisVec j := by
  ext i
  simp only [mixPt, setCoord, basisVec, WithLp.ofLp_toLp]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [hij, Finset.mem_insert]

lemma mixPt_setCoord_eq {n : ℕ} {I : Finset (Fin n)} {j : Fin n} (hj : j ∉ I)
    (ω : Fin n → ℝ) (y : Eucl n) (t : ℝ) :
    mixPt I ω (setCoord y j 0) + t • basisVec j = mixPt I ω (setCoord y j t) := by
  ext i
  simp only [mixPt, setCoord, basisVec, WithLp.ofLp_toLp]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [hij]

lemma integral_pmOne1D_eq_interval {g : ℝ → ℝ} :
    ∫ t, g t ∂pmOne1D = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, g t := by
  unfold pmOne1D
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact MeasureTheory.integral_Icc_eq_integral_Ioc (f := g) (μ := volume)

/-- Single-coordinate Fubini identity for `pmOneMeasure n`:
for any continuous `g : (Fin n → ℝ) → ℝ` and coordinate `j : Fin n`,
averaging `g` over `[-1,1]^n` equals averaging first over the `j`-th coordinate. -/
lemma ae_mem_Icc_pmOne1D : ∀ᵐ t ∂pmOne1D, t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff, pmOne1D]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
  have hempty : {a : ℝ | a ∉ Set.Icc (-1 : ℝ) 1} ∩ Set.Icc (-1 : ℝ) 1 = ∅ :=
    Set.compl_inter_self _
  rw [hempty, measure_empty, mul_zero]

lemma ae_mem_cube_pmOneMeasure (n : ℕ) :
    ∀ᵐ ω ∂(pmOneMeasure n), ω ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 := by
  have hall : ∀ k : Fin n, ∀ᵐ ω ∂(pmOneMeasure n), ω k ∈ Set.Icc (-1 : ℝ) 1 := fun k =>
    (measurePreserving_eval (fun _ : Fin n => pmOne1D) k).quasiMeasurePreserving.ae ae_mem_Icc_pmOne1D
  filter_upwards [ae_all_iff.mpr hall] with ω hω k _
  exact hω k

lemma integral_pmOne_update {n : ℕ} (j : Fin n) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    ∫ ω, g ω ∂(pmOneMeasure n) =
      ∫ ω, ((2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, g (Function.update ω j t)) ∂(pmOneMeasure n) := by
  let μ₁ : Measure ({i : Fin n // i = j} → ℝ) :=
    @Measure.pi {i : Fin n // i = j} (fun _ => ℝ) (Subtype.fintype (fun i => i = j)) _ (fun _ => pmOne1D)
  let μ₂ : Measure ({i : Fin n // ¬ i = j} → ℝ) := Measure.pi fun _ => pmOne1D
  let e : (Fin n → ℝ) ≃ᵐ ({i : Fin n // i = j} → ℝ) × ({i : Fin n // ¬ i = j} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun i => i = j)
  have hmp : MeasurePreserving e (pmOneMeasure n) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => pmOne1D) (fun i => i = j)
  let eSub : ({i : Fin n // i = j} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.funUnique {i : Fin n // i = j} ℝ
  have hmp_sub : MeasurePreserving eSub μ₁ pmOne1D := by
    have hfin : (Subtype.fintype (fun i : Fin n => i = j)) = Fintype.ofSubsingleton ⟨j, rfl⟩ :=
      Subsingleton.elim _ _
    change MeasurePreserving eSub
      (@Measure.pi {i : Fin n // i = j} (fun _ => ℝ) (Subtype.fintype (fun i => i = j)) _ (fun _ => pmOne1D))
      pmOne1D
    rw [hfin]
    exact measurePreserving_funUnique pmOne1D {i : Fin n // i = j}
  let eFull : (Fin n → ℝ) ≃ᵐ ℝ × ({i : Fin n // ¬ i = j} → ℝ) :=
    e.trans (eSub.prodCongr (MeasurableEquiv.refl _))
  have hmp_full : MeasurePreserving eFull (pmOneMeasure n) (pmOne1D.prod μ₂) :=
    (hmp_sub.prod (MeasurePreserving.id μ₂)).comp hmp
  let h : ℝ × ({i : Fin n // ¬ i = j} → ℝ) → ℝ := fun p => g (eFull.symm p)
  have h_eq : ∀ ω : Fin n → ℝ, g ω = h (eFull ω) := by intro ω; simp [h]
  have h_upd : ∀ (ω : Fin n → ℝ) (t : ℝ), g (Function.update ω j t) = h (t, (e ω).2) := by
    intro ω t
    dsimp only [h]
    congr 1; ext i
    by_cases hi : i = j
    · subst hi
      simp [eFull, e, eSub, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
        MeasurableEquiv.funUnique]; rfl
    · simp [eFull, e, eSub, hi, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
        MeasurableEquiv.piEquivPiSubtypeProd_apply]
      rfl
  have h_cont : Continuous h := by
    dsimp only [h]
    refine hg.comp (continuous_pi fun i => ?_)
    by_cases hi : i = j
    · have : (fun p : ℝ × ({i : Fin n // ¬ i = j} → ℝ) => eFull.symm p i) = Prod.fst := by
        ext p; subst hi
        simp [eFull, e, eSub, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
          MeasurableEquiv.funUnique]; rfl
      rw [this]; exact continuous_fst
    · have : (fun p : ℝ × ({i : Fin n // ¬ i = j} → ℝ) => eFull.symm p i) =
          fun p => p.2 ⟨i, hi⟩ := by
        ext p; simp [eFull, e, eSub, hi, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        rfl
      rw [this]
      exact (continuous_apply (⟨i, hi⟩ : {k : Fin n // ¬ k = j})).comp continuous_snd
  have h_int : Integrable h (pmOne1D.prod μ₂) := by
    have hcomp : IsCompact ((Set.Icc (-1 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : {i : Fin n // ¬ i = j} => Set.Icc (-1 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hbdd := hcomp.exists_bound_of_continuousOn h_cont.continuousOn
    obtain ⟨C, hC⟩ := hbdd
    refine Integrable.of_bound h_cont.aestronglyMeasurable C ?_
    have h_ae2 : ∀ᵐ r ∂μ₂, r ∈ Set.pi Set.univ fun _ : {i : Fin n // ¬ i = j} => Set.Icc (-1 : ℝ) 1 := by
      have hall : ∀ k : {i : Fin n // ¬ i = j}, ∀ᵐ r ∂μ₂, r k ∈ Set.Icc (-1 : ℝ) 1 := fun k =>
        (measurePreserving_eval (fun _ : {i : Fin n // ¬ i = j} => pmOne1D) k).quasiMeasurePreserving.ae
          ae_mem_Icc_pmOne1D
      filter_upwards [ae_all_iff.mpr hall] with r hr k _; exact hr k
    have h_ae_prod : ∀ᵐ p ∂(pmOne1D.prod μ₂),
        p ∈ (Set.Icc (-1 : ℝ) 1) ×ˢ
          (Set.pi Set.univ fun _ : {i : Fin n // ¬ i = j} => Set.Icc (-1 : ℝ) 1) := by
      have h1 : ∀ᵐ p : ℝ × ({i : Fin n // ¬ i = j} → ℝ) ∂(pmOne1D.prod μ₂),
          p.1 ∈ Set.Icc (-1 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_pmOne1D
      have h2 : ∀ᵐ p : ℝ × ({i : Fin n // ¬ i = j} → ℝ) ∂(pmOne1D.prod μ₂),
          p.2 ∈ Set.pi Set.univ fun _ : {i : Fin n // ¬ i = j} => Set.Icc (-1 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae h_ae2
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    filter_upwards [h_ae_prod] with p hp; exact hC p hp
  have hLHS : ∫ ω, g ω ∂(pmOneMeasure n) = ∫ r, (∫ t, h (t, r) ∂pmOne1D) ∂μ₂ := by
    calc ∫ ω, g ω ∂(pmOneMeasure n)
        = ∫ ω, h (eFull ω) ∂(pmOneMeasure n) := by congr 1; ext ω; exact h_eq ω
      _ = ∫ p, h p ∂(pmOne1D.prod μ₂) := hmp_full.integral_comp eFull.measurableEmbedding h
      _ = ∫ r, (∫ t, h (t, r) ∂pmOne1D) ∂μ₂ := integral_prod_symm h h_int
  have hRHS : ∫ ω, ((2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, g (Function.update ω j t)) ∂(pmOneMeasure n) =
      ∫ r, (∫ t, h (t, r) ∂pmOne1D) ∂μ₂ := by
    let F : ℝ × ({i : Fin n // ¬ i = j} → ℝ) → ℝ := fun p => ∫ t, h (t, p.2) ∂pmOne1D
    calc ∫ ω, ((2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, g (Function.update ω j t)) ∂(pmOneMeasure n)
        = ∫ ω, F (eFull ω) ∂(pmOneMeasure n) := by
          congr 1; ext ω
          rw [← integral_pmOne1D_eq_interval]
          simp only [F, eFull, MeasurableEquiv.trans_apply, h_upd]
          rfl
      _ = ∫ p, F p ∂(pmOne1D.prod μ₂) := hmp_full.integral_comp eFull.measurableEmbedding F
      _ = ∫ r, (∫ _t, (∫ s, h (s, r) ∂pmOne1D) ∂pmOne1D) ∂μ₂ := by
          refine integral_prod_symm F ?_
          exact h_int.integral_prod_right.comp_snd (μ := pmOne1D)
      _ = ∫ r, (∫ s, h (s, r) ∂pmOne1D) ∂μ₂ := by
          simp [integral_const]
  rw [hLHS, hRHS]

/-! ### 2. Flux identity on `[-1, 1]^n` -/

lemma integral_pmOne_deriv_eq_boundary {n : ℕ} {f f' : Eucl n → ℝ}
    (hf : Continuous f) (hf' : Continuous f') (j : Fin n)
    (hd : ∀ x : Eucl n, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => f (x + s • basisVec j)) (f' (x + t • basisVec j)) t)
    (I : Finset (Fin n)) (hj : j ∉ I) (y : Eucl n) :
    ∫ ω, f' (mixPt (insert j I) ω y) ∂(pmOneMeasure n) =
      (2 : ℝ)⁻¹ * (∫ ω, f (mixPt I ω (setCoord y j 1)) ∂(pmOneMeasure n) -
                   ∫ ω, f (mixPt I ω (setCoord y j (-1))) ∂(pmOneMeasure n)) := by
  have hcont_mix : ∀ (S : Finset (Fin n)) (z : Eucl n), Continuous (fun ω : Fin n → ℝ => mixPt S ω z) := by
    intro S z
    rw [show (fun ω => mixPt S ω z) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      (fun ω i => if i ∈ S then ω i else z i) from rfl]
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; exact continuous_apply i
    · simp only [hi, ↓reduceIte]; exact continuous_const
  have hg_cont : Continuous (fun ω : Fin n → ℝ => f' (mixPt (insert j I) ω y)) :=
    hf'.comp (hcont_mix (insert j I) y)
  rw [integral_pmOne_update j hg_cont]
  have hftc : ∀ ω : Fin n → ℝ,
      ∫ t in (-1 : ℝ)..1, f' (mixPt (insert j I) (Function.update ω j t) y) =
        f (mixPt I ω (setCoord y j 1)) - f (mixPt I ω (setCoord y j (-1))) := by
    intro ω
    have heq : (fun t => f' (mixPt (insert j I) (Function.update ω j t) y)) =
        fun t => f' (mixPt I ω (setCoord y j 0) + t • basisVec j) := by
      ext t; rw [mixPt_update_eq_add_smul hj]
    rw [heq]
    have hcont_t : Continuous (fun t : ℝ => f' (mixPt I ω (setCoord y j 0) + t • basisVec j)) :=
      hf'.comp (continuous_const.add (continuous_id.smul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd (mixPt I ω (setCoord y j 0)) t)
      (hcont_t.intervalIntegrable _ _)]
    rw [mixPt_setCoord_eq hj, mixPt_setCoord_eq hj]
  simp_rw [hftc]
  have hint_pmOne : ∀ (z : Eucl n), Integrable (fun ω : Fin n → ℝ => f (mixPt I ω z)) (pmOneMeasure n) := by
    intro z
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hc : Continuous (fun ω : Fin n → ℝ => f (mixPt I ω z)) := hf.comp (hcont_mix I z)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_cube_pmOneMeasure n] with ω hω
    exact hC ω hω
  rw [integral_const_mul, integral_sub (hint_pmOne _) (hint_pmOne _)]

/-- Discrete sign-flip identity for boundary integrals. -/
lemma signExpect_boundary_eq_sgn_mul {n : ℕ} (j : Fin n) (φ : Eucl n → ℝ) :
    signExpect n (fun ε => (2 : ℝ)⁻¹ * (φ (setCoord (sgnVec ε) j 1) - φ (setCoord (sgnVec ε) j (-1)))) =
      signExpect n (fun ε => sgnBool (ε j) * φ (sgnVec ε)) := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε => Function.update ε j (!ε j)
      invFun := fun ε => Function.update ε j (!ε j)
      left_inv := fun ε => by ext i; by_cases h : i = j <;> simp [h]
      right_inv := fun ε => by ext i; by_cases h : i = j <;> simp [h] }
  have h1 : ∀ ε : Fin n → Bool,
      sgnVec (Function.update ε j true) = setCoord (sgnVec ε) j 1 := by
    intro ε; ext i; by_cases h : i = j <;> simp [sgnVec, setCoord, sgnBool, h]
  have h0 : ∀ ε : Fin n → Bool,
      sgnVec (Function.update ε j false) = setCoord (sgnVec ε) j (-1) := by
    intro ε; ext i; by_cases h : i = j <;> simp [sgnVec, setCoord, sgnBool, h]
  have hset_set : ∀ (z : Eucl n) (a b : ℝ), setCoord (setCoord z j a) j b = setCoord z j b := by
    intro z a b; ext i; by_cases h : i = j <;> simp [setCoord, h]
  have hsum_eq :
      ∑ ε : Fin n → Bool, sgnBool (ε j) * φ (sgnVec ε) =
      ∑ ε : Fin n → Bool, (2 : ℝ)⁻¹ * (φ (setCoord (sgnVec ε) j 1) - φ (setCoord (sgnVec ε) j (-1))) := by
    have hflip : ∑ ε : Fin n → Bool, sgnBool (ε j) * φ (sgnVec ε) =
        ∑ ε : Fin n → Bool, sgnBool ((flip ε) j) * φ (sgnVec (flip ε)) :=
      (Equiv.sum_comp flip _).symm
    have havg : 2 * ∑ ε : Fin n → Bool, sgnBool (ε j) * φ (sgnVec ε) =
        ∑ ε : Fin n → Bool, (sgnBool (ε j) * φ (sgnVec ε) + sgnBool ((flip ε) j) * φ (sgnVec (flip ε))) := by
      rw [two_mul, Finset.sum_add_distrib, ← hflip]
    have hterm : ∀ ε : Fin n → Bool,
        sgnBool (ε j) * φ (sgnVec ε) + sgnBool ((flip ε) j) * φ (sgnVec (flip ε)) =
        φ (setCoord (sgnVec ε) j 1) - φ (setCoord (sgnVec ε) j (-1)) := by
      intro ε
      cases hε : ε j
      · have h_self : sgnVec ε = setCoord (sgnVec ε) j (-1) := by
          ext i; by_cases h : i = j
          · subst h; simp only [sgnVec, setCoord, sgnBool, hε, WithLp.ofLp_toLp, Function.update_self, Bool.false_eq_true, ↓reduceIte]
          · simp only [sgnVec, setCoord, WithLp.ofLp_toLp, Function.update_of_ne h]
        have h_fl : sgnVec (flip ε) = setCoord (sgnVec ε) j 1 := by
          ext i; by_cases h : i = j
          · subst h; simp only [flip, Equiv.coe_fn_mk, sgnVec, setCoord, sgnBool, hε, Bool.not_false, WithLp.ofLp_toLp, Function.update_self, ↓reduceIte]
          · simp only [flip, Equiv.coe_fn_mk, sgnVec, setCoord, WithLp.ofLp_toLp, Function.update_of_ne h]
        rw [h_self, h_fl, hset_set, hset_set]
        have h1' : sgnBool (flip ε j) = 1 := by simp [flip, hε, sgnBool]
        rw [h1', show sgnBool false = -1 from rfl]; ring
      · have h_self : sgnVec ε = setCoord (sgnVec ε) j 1 := by
          ext i; by_cases h : i = j
          · subst h; simp only [sgnVec, setCoord, sgnBool, hε, WithLp.ofLp_toLp, Function.update_self, ↓reduceIte]
          · simp only [sgnVec, setCoord, WithLp.ofLp_toLp, Function.update_of_ne h]
        have h_fl : sgnVec (flip ε) = setCoord (sgnVec ε) j (-1) := by
          ext i; by_cases h : i = j
          · subst h; simp only [flip, Equiv.coe_fn_mk, sgnVec, setCoord, sgnBool, hε, Bool.not_true, WithLp.ofLp_toLp, Function.update_self, Bool.false_eq_true, ↓reduceIte]
          · simp only [flip, Equiv.coe_fn_mk, sgnVec, setCoord, WithLp.ofLp_toLp, Function.update_of_ne h]
        rw [h_self, h_fl, hset_set, hset_set]
        have h1' : sgnBool (flip ε j) = -1 := by simp [flip, hε, sgnBool]
        rw [h1', show sgnBool true = 1 from rfl]; ring
    simp_rw [hterm] at havg
    rw [← Finset.mul_sum]
    linarith
  unfold signExpect
  rw [hsum_eq]

end EuclideanLattice
end ModuleFlux

/-! ==== Module 17/18: EuclideanLattice/LowerBoundFinal.lean ==== -/
section ModuleLowerBoundFinal

open MeasureTheory Filter Topology Real

namespace EuclideanLattice

/-! ### 1. Exact flux identity across all `k`-element subsets `J` -/

lemma sum_subsets_flux_identity {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) {σ : ℝ} (hσ : 0 < σ)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      signExpect n (fun ε => ∫ ω, (k : ℝ)⁻¹ * ∑ i ∈ J,
        gSmoothDeriv F σ i (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n)) =
    ∑ I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
      signExpect n (fun ε => ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
        sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) *
        ((n - k + 1 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k + 1 : ℝ) := by
    have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
    linarith
  have hcont_g : ∀ i : Fin n, Continuous (gSmooth F σ i) :=
    fun i => (gaussSmooth_lipschitz (gCoord_lipschitz hL hF_lip i) σ).continuous
  have hcont_gd : ∀ i : Fin n, Continuous (gSmoothDeriv F σ i) :=
    fun i => gSmoothDeriv_continuous hL hF_lip hσ i
  have hcont_mix : ∀ (S : Finset (Fin n)) (z : Eucl n), Continuous (fun ω : Fin n → ℝ => mixPt S ω z) := by
    intro S z
    rw [show (fun ω => mixPt S ω z) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      (fun ω i => if i ∈ S then ω i else z i) from rfl]
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; exact continuous_apply i
    · simp only [hi, ↓reduceIte]; exact continuous_const
  have hint_cube : ∀ {h : Eucl n → ℝ}, Continuous h → ∀ (S : Finset (Fin n)) (z : Eucl n),
      Integrable (fun ω : Fin n → ℝ => h (mixPt S ω z)) (pmOneMeasure n) := by
    intro h hh S z
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hc : Continuous (fun ω : Fin n → ℝ => h (mixPt S ω z)) := hh.comp (hcont_mix S z)
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_cube_pmOneMeasure n] with ω hω
    exact hC ω hω
  have hterm : ∀ (I : Finset (Fin n)) (j : Fin n), j ∉ I →
      signExpect n (fun ε => ∫ ω, gSmoothDeriv F σ j (mixPt (insert j I) ω (sgnVec ε)) ∂(pmOneMeasure n)) =
      signExpect n (fun ε => ∫ ω, sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
    intro I j hj
    have h1 : ∀ ε : Fin n → Bool,
        ∫ ω, gSmoothDeriv F σ j (mixPt (insert j I) ω (sgnVec ε)) ∂(pmOneMeasure n) =
        (2 : ℝ)⁻¹ * (∫ ω, gSmooth F σ j (mixPt I ω (setCoord (sgnVec ε) j 1)) ∂(pmOneMeasure n) -
                     ∫ ω, gSmooth F σ j (mixPt I ω (setCoord (sgnVec ε) j (-1))) ∂(pmOneMeasure n)) :=
      fun ε => integral_pmOne_deriv_eq_boundary (hcont_g j) (hcont_gd j) j
        (gSmooth_hasDerivAt_line hL hF_lip hσ j) I hj (sgnVec ε)
    simp_rw [h1]
    have hswap : signExpect n (fun ε =>
        (2 : ℝ)⁻¹ * (∫ ω, gSmooth F σ j (mixPt I ω (setCoord (sgnVec ε) j 1)) ∂(pmOneMeasure n) -
                     ∫ ω, gSmooth F σ j (mixPt I ω (setCoord (sgnVec ε) j (-1))) ∂(pmOneMeasure n))) =
        signExpect n (fun ε =>
          sgnBool (ε j) * ∫ ω, gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) :=
      signExpect_boundary_eq_sgn_mul j (fun y => ∫ ω, gSmooth F σ j (mixPt I ω y) ∂(pmOneMeasure n))
    rw [hswap]
    congr 1; ext ε
    rw [← integral_const_mul]
  have hLHS :
      ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        signExpect n (fun ε => ∫ ω, (k : ℝ)⁻¹ * ∑ i ∈ J,
          gSmoothDeriv F σ i (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n)) =
      (k : ℝ)⁻¹ * ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ j ∈ J, signExpect n (fun ε => ∫ ω,
          gSmoothDeriv F σ j (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro J _
    calc signExpect n (fun ε => ∫ ω, (k : ℝ)⁻¹ * ∑ i ∈ J,
            gSmoothDeriv F σ i (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n))
        = (k : ℝ)⁻¹ * signExpect n (fun ε => ∑ i ∈ J,
            ∫ ω, gSmoothDeriv F σ i (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
          unfold signExpect
          rw [mul_left_comm, Finset.mul_sum]
          rw [show (∑ i : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * ∫ ω, (k : ℝ)⁻¹ * ∑ i_1 ∈ J,
                gSmoothDeriv F σ i_1 (mixPt J ω (sgnVec i)) ∂(pmOneMeasure n)) =
              ((2 : ℝ) ^ n)⁻¹ * ∑ i : Fin n → Bool, ∫ ω, (k : ℝ)⁻¹ * ∑ i_1 ∈ J,
                gSmoothDeriv F σ i_1 (mixPt J ω (sgnVec i)) ∂(pmOneMeasure n) from
            (Finset.mul_sum _ _ _).symm]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ε _
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_cube (hcont_gd i) J (sgnVec ε)]
      _ = (k : ℝ)⁻¹ * ∑ j ∈ J, signExpect n (fun ε =>
            ∫ ω, gSmoothDeriv F σ j (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
          rw [signExpect_sum]
  have hRHS :
      ∑ I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
        signExpect n (fun ε => ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
          sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) *
          ((n - k + 1 : ℝ) / (k : ℝ)) =
      (k : ℝ)⁻¹ * ∑ I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
        ∑ j ∈ Iᶜ, signExpect n (fun ε => ∫ ω,
          sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro I _
    have hpull : signExpect n (fun ε => ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
          sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) =
        (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ, signExpect n (fun ε =>
          ∫ ω, sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
      rw [← signExpect_sum]
      unfold signExpect
      rw [mul_left_comm, Finset.mul_sum]
      rw [show (∑ i : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
            sgnBool (i j) * gSmooth F σ j (mixPt I ω (sgnVec i)) ∂(pmOneMeasure n)) =
          ((2 : ℝ) ^ n)⁻¹ * ∑ i : Fin n → Bool, ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
            sgnBool (i j) * gSmooth F σ j (mixPt I ω (sgnVec i)) ∂(pmOneMeasure n) from
        (Finset.mul_sum _ _ _).symm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ε _
      rw [integral_const_mul, integral_finsetSum _ fun j _ =>
        (hint_cube (hcont_g j) I (sgnVec ε)).const_mul (sgnBool (ε j))]
    rw [hpull]
    have hne : (n - k + 1 : ℝ) ≠ 0 := hnk_pos.ne'
    field_simp [hne, hk_pos.ne']
  rw [hLHS, hRHS]
  congr 1
  let S₁ := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).sigma fun J => J
  let S₂ := (Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n))).sigma fun I => Iᶜ
  calc ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ j ∈ J, signExpect n (fun ε => ∫ ω,
          gSmoothDeriv F σ j (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n))
      = ∑ p ∈ S₁, signExpect n (fun ε => ∫ ω,
          gSmoothDeriv F σ p.2 (mixPt p.1 ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
        rw [Finset.sum_sigma]
    _ = ∑ q ∈ S₂, signExpect n (fun ε => ∫ ω,
          gSmoothDeriv F σ q.2 (mixPt (insert q.2 q.1) ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
          rw [Finset.mem_powersetCard] at hp1
          refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
          · rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_erase_of_mem hp2, hp1.2]
          · simp [Finset.mem_compl]
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_sigma.mp hp₁ with ⟨_, hp12⟩
          rcases Finset.mem_sigma.mp hp₂ with ⟨_, hp22⟩
          have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
          have h1 : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst heq
          have hJ : p₁.1 = p₂.1 := by
            rw [← Finset.insert_erase hp12, ← Finset.insert_erase hp22, h1, h2]
          exact Sigma.ext hJ (heq_of_eq h2)
        · intro q hq
          rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
          rw [Finset.mem_powersetCard] at hq1
          rw [Finset.mem_compl] at hq2
          refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
          · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_insert_self _ _⟩
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_insert_of_notMem hq2, hq1.2]; omega
          · refine Sigma.ext ?_ (heq_of_eq rfl)
            exact Finset.erase_insert hq2
        · intro p hp
          rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
          rw [Finset.insert_erase hp2]
    _ = ∑ q ∈ S₂, signExpect n (fun ε => ∫ ω,
          sgnBool (ε q.2) * gSmooth F σ q.2 (mixPt q.1 ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
        apply Finset.sum_congr rfl; intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨_, hq2⟩
        rw [Finset.mem_compl] at hq2
        exact hterm q.1 q.2 hq2
    _ = ∑ I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
        ∑ j ∈ Iᶜ, signExpect n (fun ε => ∫ ω,
          sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) := by
        rw [Finset.sum_sigma]

/-! ### 2. Rounding + Cauchy–Schwarz bound on the flux term -/

def roundMixPt {n : ℕ} (I : Finset (Fin n)) (ω : Fin n → ℝ) (ε : Fin n → Bool) : Eucl n :=
  WithLp.toLp 2 (fun i => if i ∈ I then (if 0 ≤ ω i then (1 : ℝ) else -1) else sgnBool (ε i))

lemma roundMixPt_mem_signCube {n : ℕ} (I : Finset (Fin n)) (ω : Fin n → ℝ) (ε : Fin n → Bool) :
    roundMixPt I ω ε ∈ signCube n := by
  intro i
  change (if i ∈ I then (if 0 ≤ ω i then (1 : ℝ) else -1) else sgnBool (ε i)) = -1 ∨
         (if i ∈ I then (if 0 ≤ ω i then (1 : ℝ) else -1) else sgnBool (ε i)) = 1
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte]
    split_ifs <;> simp
  · simp only [hi, ↓reduceIte]
    cases ε i <;> simp [sgnBool]

lemma norm_mixPt_sub_roundMixPt_le {n : ℕ} (I : Finset (Fin n)) {ω : Fin n → ℝ}
    (hω : ω ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) (ε : Fin n → Bool) :
    ‖mixPt I ω (sgnVec ε) - roundMixPt I ω ε‖ ≤ Real.sqrt (I.card : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, ‖(mixPt I ω (sgnVec ε) - roundMixPt I ω ε) i‖ ^ 2
      = ∑ i ∈ I, (ω i - (if 0 ≤ ω i then (1 : ℝ) else -1)) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ I)]
        · apply Finset.sum_congr rfl; intro i hi
          simp [mixPt, roundMixPt, hi, Real.norm_eq_abs]
        · intro i _ hi
          simp [mixPt, roundMixPt, hi, sgnVec]
    _ ≤ ∑ _i ∈ I, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        have ⟨hlo, hhi⟩ := hω i (Set.mem_univ i)
        split_ifs with h0
        · nlinarith
        · nlinarith
    _ = (I.card : ℝ) := by simp

lemma flux_term_ge {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_eq : Set.EqOn F (deltaEval n) (signCube n))
    (hF_lip : LipschitzWith ⟨L, hL⟩ F) {σ : ℝ} (hσ : 0 < σ)
    (I : Finset (Fin n)) (hI : I.card < n)
    {ω : Fin n → ℝ} (hω : ω ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1)
    (ε : Fin n → Bool) :
    1 - L * (Real.sqrt (I.card : ℝ) / Real.sqrt (Iᶜ.card : ℝ) + σ * Real.sqrt (n : ℝ)) ≤
      (Iᶜ.card : ℝ)⁻¹ * ∑ j ∈ Iᶜ, sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) := by
  have hm_pos : (0 : ℝ) < (Iᶜ.card : ℝ) := by
    have : Iᶜ.card = n - I.card := by simp [Finset.card_compl]
    exact Nat.cast_pos.mpr (by omega)
  let X := mixPt I ω (sgnVec ε)
  let V := roundMixPt I ω ε
  have hV_mem : V ∈ signCube n := roundMixPt_mem_signCube I ω ε
  have hXV : ‖X - V‖ ≤ Real.sqrt (I.card : ℝ) := norm_mixPt_sub_roundMixPt_le I hω ε
  have hV_coord : ∀ j ∈ Iᶜ, V j = sgnBool (ε j) := by
    intro j hj
    rw [Finset.mem_compl] at hj
    simp [V, roundMixPt, hj]
  have hdiff1 : Real.sqrt (∑ j ∈ Iᶜ, (gSmooth F σ j X - gSmooth F σ j V) ^ 2) ≤
      L * Real.sqrt (I.card : ℝ) := by
    calc Real.sqrt (∑ j ∈ Iᶜ, (gSmooth F σ j X - gSmooth F σ j V) ^ 2)
        ≤ Real.sqrt (∑ j : Fin n, (gSmooth F σ j X - gSmooth F σ j V) ^ 2) := by
          apply Real.sqrt_le_sqrt
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ ≤ L * ‖X - V‖ := gSmoothVec_lipschitz hL hF_lip σ X V
      _ ≤ L * Real.sqrt (I.card : ℝ) := mul_le_mul_of_nonneg_left hXV hL
  have hdiff2_pt : ∀ j : Fin n, |gSmooth F σ j V - V j| ≤ L * σ * Real.sqrt (n : ℝ) := by
    intro j
    have hV_eq : gCoord F j V = V j :=
      extOp_eq_self hF_eq (fun v => v j) hV_mem
    have hsub := gaussSmooth_sub_self_le (gCoord_lipschitz hL hF_lip j) σ V
    rw [hV_eq] at hsub
    rw [Real.norm_eq_abs, abs_of_pos hσ] at hsub
    exact hsub
  have hcs1 : ∑ j ∈ Iᶜ, sgnBool (ε j) * (gSmooth F σ j V - gSmooth F σ j X) ≤
      Real.sqrt (Iᶜ.card : ℝ) * (L * Real.sqrt (I.card : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Iᶜ (fun j => sgnBool (ε j))
      (fun j => gSmooth F σ j V - gSmooth F σ j X)
    have hs1 : ∑ j ∈ Iᶜ, (sgnBool (ε j)) ^ 2 = (Iᶜ.card : ℝ) := by simp [sgnBool_sq]
    rw [hs1] at hcs
    have hle : ∑ j ∈ Iᶜ, sgnBool (ε j) * (gSmooth F σ j V - gSmooth F σ j X) ≤
        Real.sqrt (Iᶜ.card : ℝ) * Real.sqrt (∑ j ∈ Iᶜ, (gSmooth F σ j V - gSmooth F σ j X) ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have hsym : ∑ j ∈ Iᶜ, (gSmooth F σ j V - gSmooth F σ j X) ^ 2 =
        ∑ j ∈ Iᶜ, (gSmooth F σ j X - gSmooth F σ j V) ^ 2 := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsym] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hdiff1 (Real.sqrt_nonneg _))
  have hcs2 : ∑ j ∈ Iᶜ, sgnBool (ε j) * (V j - gSmooth F σ j V) ≤
      (Iᶜ.card : ℝ) * (L * σ * Real.sqrt (n : ℝ)) := by
    calc ∑ j ∈ Iᶜ, sgnBool (ε j) * (V j - gSmooth F σ j V)
        ≤ ∑ j ∈ Iᶜ, |sgnBool (ε j) * (V j - gSmooth F σ j V)| :=
          Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ _j ∈ Iᶜ, (L * σ * Real.sqrt (n : ℝ)) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul, show |sgnBool (ε j)| = 1 by cases ε j <;> simp [sgnBool], one_mul, abs_sub_comm]
          exact hdiff2_pt j
      _ = (Iᶜ.card : ℝ) * (L * σ * Real.sqrt (n : ℝ)) := by simp
  have htotal : (Iᶜ.card : ℝ) - ∑ j ∈ Iᶜ, sgnBool (ε j) * gSmooth F σ j X ≤
      Real.sqrt (Iᶜ.card : ℝ) * (L * Real.sqrt (I.card : ℝ)) +
      (Iᶜ.card : ℝ) * (L * σ * Real.sqrt (n : ℝ)) := by
    have hsplit : (Iᶜ.card : ℝ) - ∑ j ∈ Iᶜ, sgnBool (ε j) * gSmooth F σ j X =
        ∑ j ∈ Iᶜ, sgnBool (ε j) * (gSmooth F σ j V - gSmooth F σ j X) +
        ∑ j ∈ Iᶜ, sgnBool (ε j) * (V j - gSmooth F σ j V) := by
      rw [← Finset.sum_add_distrib]
      have h1 : (Iᶜ.card : ℝ) = ∑ j ∈ Iᶜ, sgnBool (ε j) * sgnBool (ε j) := by
        simp [← sq, sgnBool_sq]
      rw [h1, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j hj
      rw [hV_coord j hj]; ring
    rw [hsplit]
    linarith
  have hdiv : (Iᶜ.card : ℝ)⁻¹ * ((Iᶜ.card : ℝ) - ∑ j ∈ Iᶜ, sgnBool (ε j) * gSmooth F σ j X) ≤
      (Iᶜ.card : ℝ)⁻¹ * (Real.sqrt (Iᶜ.card : ℝ) * (L * Real.sqrt (I.card : ℝ)) +
        (Iᶜ.card : ℝ) * (L * σ * Real.sqrt (n : ℝ))) :=
    mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hm_pos.le)
  have hleft : (Iᶜ.card : ℝ)⁻¹ * ((Iᶜ.card : ℝ) - ∑ j ∈ Iᶜ, sgnBool (ε j) * gSmooth F σ j X) =
      1 - (Iᶜ.card : ℝ)⁻¹ * ∑ j ∈ Iᶜ, sgnBool (ε j) * gSmooth F σ j X := by
    field_simp [hm_pos.ne']
  have hright : (Iᶜ.card : ℝ)⁻¹ * (Real.sqrt (Iᶜ.card : ℝ) * (L * Real.sqrt (I.card : ℝ)) +
        (Iᶜ.card : ℝ) * (L * σ * Real.sqrt (n : ℝ))) =
      L * (Real.sqrt (I.card : ℝ) / Real.sqrt (Iᶜ.card : ℝ) + σ * Real.sqrt (n : ℝ)) := by
    have hsq : Real.sqrt (Iᶜ.card : ℝ) * Real.sqrt (Iᶜ.card : ℝ) = (Iᶜ.card : ℝ) :=
      Real.mul_self_sqrt hm_pos.le
    have hsq_ne : Real.sqrt (Iᶜ.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have h1 : (Iᶜ.card : ℝ)⁻¹ * (Real.sqrt (Iᶜ.card : ℝ) * (L * Real.sqrt (I.card : ℝ))) =
        L * (Real.sqrt (I.card : ℝ) / Real.sqrt (Iᶜ.card : ℝ)) := by
      calc (Iᶜ.card : ℝ)⁻¹ * (Real.sqrt (Iᶜ.card : ℝ) * (L * Real.sqrt (I.card : ℝ)))
          = (Real.sqrt (Iᶜ.card : ℝ) * Real.sqrt (Iᶜ.card : ℝ))⁻¹ *
              (Real.sqrt (Iᶜ.card : ℝ) * (L * Real.sqrt (I.card : ℝ))) := by rw [hsq]
        _ = L * (Real.sqrt (I.card : ℝ) / Real.sqrt (Iᶜ.card : ℝ)) := by field_simp [hsq_ne]
    have h2 : (Iᶜ.card : ℝ)⁻¹ * ((Iᶜ.card : ℝ) * (L * σ * Real.sqrt (n : ℝ))) =
        L * (σ * Real.sqrt (n : ℝ)) := by field_simp [hm_pos.ne']
    rw [mul_add, h1, h2, ← mul_add]
  rw [hleft, hright] at hdiv
  linarith

/-! ### 3. Main lower bound inequality and `lower_bound.{u}` -/

lemma lip_lower_bound_of_k {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {F : Eucl n → DualLip0Q.{u} n}
    (hF_eq : Set.EqOn F (deltaEval n) (signCube n))
    (hF_lip : LipschitzWith ⟨L, hL⟩ F)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    1 ≤ L * (Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) +
             Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ)) := by
  let A : ℝ := Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) +
               Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ)
  have hsigma : ∀ σ : ℝ, 0 < σ → 1 ≤ L * (A + σ * Real.sqrt (n : ℝ)) := by
    intro σ hσ
    have hflux := sum_subsets_flux_identity hL hF_lip hσ k hk1 hkn
    have hcard_ratio :
        ((Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n))).card : ℝ) *
          ((n - k + 1 : ℝ) / (k : ℝ)) =
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ) := by
      simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hchoose : Nat.choose n k * k = Nat.choose n (k - 1) * (n - k + 1) := by
        have h := Nat.choose_succ_right_eq n (k - 1)
        have hsub : k - 1 + 1 = k := by omega
        have hsub2 : n - (k - 1) = n - k + 1 := by omega
        rw [hsub, hsub2] at h
        exact h
      have hcast : (Nat.choose n k : ℝ) * (k : ℝ) = (Nat.choose n (k - 1) : ℝ) * (n - k + 1 : ℝ) := by
        exact_mod_cast hchoose
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      field_simp [hk_ne]
      linarith
    have hS_pos : (0 : ℝ) < (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hLHS_le :
        ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          signExpect n (fun ε => ∫ ω, (k : ℝ)⁻¹ * ∑ i ∈ J,
            gSmoothDeriv F σ i (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n)) ≤
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ) *
          (L * Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ))) := by
      refine (Finset.sum_le_sum (s := Finset.powersetCard k (Finset.univ : Finset (Fin n)))
        (g := fun _ => L * Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)))
        fun J hJ => ?_).trans (by simp [Finset.sum_const, nsmul_eq_mul])
      have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
      have hmu_ge : (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ) ≤ muSet J := by
        simpa [hJcard] using muSet_ge J
      have hpt_le : ∀ x : Eucl n,
          (k : ℝ)⁻¹ * ∑ i ∈ J, gSmoothDeriv F σ i x ≤
            L * Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) := by
        intro x
        have h1 := (le_abs_self _).trans (gSmooth_div_bound hL hF_lip hσ J (by omega) x)
        rw [hJcard] at h1
        refine h1.trans ?_
        have hpos : 0 < (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ) := by positivity
        exact div_le_div_of_nonneg_left (by positivity) hpos hmu_ge
      have hint_le : ∀ ε : Fin n → Bool,
          ∫ ω, (k : ℝ)⁻¹ * ∑ i ∈ J, gSmoothDeriv F σ i (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n) ≤
            L * Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) := by
        intro ε
        refine (integral_mono ?_ (integrable_const _) fun ω => hpt_le _).trans (by simp [integral_const])
        have hc : Continuous (fun ω : Fin n → ℝ =>
            (k : ℝ)⁻¹ * ∑ i ∈ J, gSmoothDeriv F σ i (mixPt J ω (sgnVec ε))) := by
          refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
          refine (gSmoothDeriv_continuous hL hF_lip hσ i).comp ?_
          rw [show (fun ω => mixPt J ω (sgnVec ε)) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
            (fun ω j => if j ∈ J then ω j else sgnVec ε j) from rfl]
          refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
          by_cases hj : j ∈ J
          · simp only [hj, ↓reduceIte]; exact continuous_apply j
          · simp only [hj, ↓reduceIte]; exact continuous_const
        have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
        refine Integrable.of_bound hc.aestronglyMeasurable C ?_
        filter_upwards [ae_mem_cube_pmOneMeasure n] with ω hω
        exact hC ω hω
      calc signExpect n (fun ε => ∫ ω, (k : ℝ)⁻¹ * ∑ i ∈ J,
              gSmoothDeriv F σ i (mixPt J ω (sgnVec ε)) ∂(pmOneMeasure n))
          ≤ signExpect n (fun _ => L * Real.sqrt (k : ℝ) /
              ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ))) := by
            unfold signExpect
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum fun ε _ => hint_le ε
        _ = L * Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) :=
            signExpect_const n _
    have hRHS_ge :
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ) *
          (1 - L * (Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) +
                    σ * Real.sqrt (n : ℝ))) ≤
        ∑ I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
          signExpect n (fun ε => ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
            sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) *
            ((n - k + 1 : ℝ) / (k : ℝ)) := by
      have hfac_nn : 0 ≤ (n - k + 1 : ℝ) / (k : ℝ) := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hnk_pos : (0 : ℝ) < (n - k + 1 : ℝ) := by
          have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn; linarith
        positivity
      rw [← hcard_ratio, mul_assoc]
      have hrew : ((Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n))).card : ℝ) *
          ((n - k + 1 : ℝ) / (k : ℝ) * (1 - L * (Real.sqrt ((k - 1 : ℕ) : ℝ) /
            Real.sqrt ((n - k + 1 : ℕ) : ℝ) + σ * Real.sqrt (n : ℝ)))) =
          ∑ _I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
            (1 - L * (Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) +
                      σ * Real.sqrt (n : ℝ))) * ((n - k + 1 : ℝ) / (k : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hrew]
      calc ∑ _I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
            (1 - L * (Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) +
                      σ * Real.sqrt (n : ℝ))) * ((n - k + 1 : ℝ) / (k : ℝ))
          ≤ ∑ I ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
            signExpect n (fun ε => ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
              sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n)) *
              ((n - k + 1 : ℝ) / (k : ℝ)) := by
            apply Finset.sum_le_sum; intro I hI
            apply mul_le_mul_of_nonneg_right _ hfac_nn
            have hIcard : I.card = k - 1 := (Finset.mem_powersetCard.mp hI).2
            have hIcompl : Iᶜ.card = n - k + 1 := by
              rw [Finset.card_compl, Fintype.card_fin, hIcard]; omega
            have hIlt : I.card < n := by omega
            have hint_ge : ∀ ε : Fin n → Bool,
                1 - L * (Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) +
                         σ * Real.sqrt (n : ℝ)) ≤
                ∫ ω, (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
                  sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε)) ∂(pmOneMeasure n) := by
              intro ε
              calc _ = ∫ _ω, (1 - L * (Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) +
                          σ * Real.sqrt (n : ℝ))) ∂(pmOneMeasure n) := by simp [integral_const]
                _ ≤ _ := by
                    refine integral_mono_ae (integrable_const _) ?_ ?_
                    · have hc : Continuous (fun ω : Fin n → ℝ =>
                          (n - k + 1 : ℝ)⁻¹ * ∑ j ∈ Iᶜ,
                            sgnBool (ε j) * gSmooth F σ j (mixPt I ω (sgnVec ε))) := by
                        refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
                        refine continuous_const.mul ((gaussSmooth_lipschitz
                          (gCoord_lipschitz hL hF_lip j) σ).continuous.comp ?_)
                        rw [show (fun ω => mixPt I ω (sgnVec ε)) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
                          (fun ω r => if r ∈ I then ω r else sgnVec ε r) from rfl]
                        refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun r => ?_)
                        by_cases hr : r ∈ I
                        · simp only [hr, ↓reduceIte]; exact continuous_apply r
                        · simp only [hr, ↓reduceIte]; exact continuous_const
                      have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
                        isCompact_univ_pi fun _ => isCompact_Icc
                      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
                      refine Integrable.of_bound hc.aestronglyMeasurable C ?_
                      filter_upwards [ae_mem_cube_pmOneMeasure n] with ω hω
                      exact hC ω hω
                    · filter_upwards [ae_mem_cube_pmOneMeasure n] with ω hω
                      have h := flux_term_ge hL hF_eq hF_lip hσ I hIlt hω ε
                      rw [hIcard, hIcompl] at h
                      have hcast : ((n - k + 1 : ℕ) : ℝ) = (n - k + 1 : ℝ) := by
                        push_cast; rw [Nat.cast_sub hkn]
                      simpa [hcast] using h
            calc _ = signExpect n (fun _ => 1 - L * (Real.sqrt ((k - 1 : ℕ) : ℝ) /
                      Real.sqrt ((n - k + 1 : ℕ) : ℝ) + σ * Real.sqrt (n : ℝ))) :=
                  (signExpect_const n _).symm
              _ ≤ _ := by
                  unfold signExpect
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact Finset.sum_le_sum fun ε _ => hint_ge ε
      _ = _ := by
          apply Finset.sum_congr rfl; intro _ _; rfl
    have hcomb := hRHS_ge.trans (hflux ▸ hLHS_le)
    have hcancel := le_of_mul_le_mul_left hcomb hS_pos
    dsimp only [A]
    have hmul_eq : L * (Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) +
        Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) + σ * Real.sqrt (n : ℝ)) =
        L * Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) +
        L * (Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) + σ * Real.sqrt (n : ℝ)) := by ring
    linarith
  have hlim : Tendsto (fun m : ℕ => L * (A + ((m : ℝ) + 1)⁻¹ * Real.sqrt (n : ℝ))) atTop (nhds (L * A)) := by
    have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (h0.mul_const (Real.sqrt (n : ℝ))).const_add A |>.const_mul L
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun m => hsigma ((m : ℝ) + 1)⁻¹ (by positivity))

lemma IsExtConst_signCube_of_intLattice.{u} {n : ℕ} {L : ℝ}
    (h : IsExtConst.{u} (intLattice n) L) : IsExtConst.{u} (signCube n) L := by
  obtain ⟨hL1, hExt⟩ := h
  refine ⟨hL1, fun Y _ _ _ f hf => ?_⟩
  let φ : Eucl n → Eucl n := fun x => (2 : ℝ)⁻¹ • (x + signCubeOne n)
  let ψ : Eucl n → Eucl n := fun y => (2 : ℝ) • y - signCubeOne n
  let r : Eucl n → Eucl n := fun y => WithLp.toLp 2 (fun i => max 0 (min 1 (y i)))
  have hr_mem : ∀ y ∈ intLattice n, ψ (r y) ∈ signCube n := by
    intro y hy i
    obtain ⟨k, hk⟩ := hy i
    change 2 * max 0 (min 1 (y i)) - 1 = -1 ∨ 2 * max 0 (min 1 (y i)) - 1 = 1
    rw [hk]
    by_cases h0 : (k : ℝ) ≤ 0
    · left; rw [min_eq_right (by linarith), max_eq_left h0]; ring
    · have h1 : (1 : ℝ) ≤ k := by
        have hkpos : (0 : ℤ) < k := by exact_mod_cast (lt_of_not_ge h0)
        exact_mod_cast hkpos
      right; rw [min_eq_left h1, max_eq_right (by norm_num)]; ring
  have hr_lip : ∀ y z : Eucl n, ‖r y - r z‖ ≤ ‖y - z‖ := by
    intro y z
    have hsq : ‖r y - r z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_le_sum; intro i _
      simp only [r, Real.norm_eq_abs, sq_abs]
      have hclamp : |max 0 (min 1 (y i)) - max 0 (min 1 (z i))| ≤ |y i - z i| := by
        have h1 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
          rw [abs_le]
          rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
            simp [ha, hb] <;>
            constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
        have h2 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
          rw [abs_le]
          rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
            simp [ha, hb] <;>
            constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
        exact (h2 _ _).trans (h1 _ _)
      have hsq' : (max 0 (min 1 (y i)) - max 0 (min 1 (z i))) ^ 2 ≤ (y i - z i) ^ 2 := by
        rw [← sq_abs (max 0 (min 1 (y i)) - max 0 (min 1 (z i))), ← sq_abs (y i - z i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hclamp 2
      simpa using hsq'
    nlinarith [norm_nonneg (r y - r z), norm_nonneg (y - z)]
  have hφ_mem : ∀ x ∈ signCube n, φ x ∈ intLattice n := by
    intro x hx i
    rcases hx i with h | h
    · exact ⟨0, by simp [φ, signCubeOne, h]⟩
    · exact ⟨1, by simp [φ, signCubeOne, h]; norm_num⟩
  have hφ_r_ψ : ∀ x ∈ signCube n, ψ (r (φ x)) = x := by
    intro x hx; ext i
    rcases hx i with h | h <;> (simp [φ, ψ, r, signCubeOne, h]; try norm_num)
  let g : Eucl n → Y := fun y => (2 : ℝ)⁻¹ • f (ψ (r y))
  have hg_lip : LipschitzOnWith 1 g (intLattice n) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsm : g y - g z = (2 : ℝ)⁻¹ • (f (ψ (r y)) - f (ψ (r z))) := by
      simp [g, smul_sub]
    rw [hsm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have hf_d := hf.dist_le_mul (ψ (r y)) (hr_mem y hy) (ψ (r z)) (hr_mem z hz)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hf_d
    have hψ_d : ‖ψ (r y) - ψ (r z)‖ = 2 * ‖r y - r z‖ := by
      have : ψ (r y) - ψ (r z) = (2 : ℝ) • (r y - r z) := by simp [ψ, smul_sub]
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hr_lip y z]
  obtain ⟨G, hG_eq, hG_lip⟩ := hExt Y g hg_lip
  refine ⟨fun x => (2 : ℝ) • G (φ x), ?_, ?_⟩
  · intro x hx
    simp only [hG_eq (hφ_mem x hx), g, hφ_r_ψ x hx, smul_smul]
    norm_num
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsm : (2 : ℝ) • G (φ x) - (2 : ℝ) • G (φ y) = (2 : ℝ) • (G (φ x) - G (φ y)) :=
      (smul_sub (2 : ℝ) _ _).symm
    rw [hsm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hGd := hG_lip.dist_le_mul (φ x) (φ y)
    rw [dist_eq_norm, dist_eq_norm] at hGd
    have hφ_d : ‖φ x - φ y‖ = (2 : ℝ)⁻¹ * ‖x - y‖ := by
      have : φ x - φ y = (2 : ℝ)⁻¹ • (x - y) := by simp [φ, smul_sub]
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    rw [hφ_d] at hGd
    have : 2 * (L * ((2 : ℝ)⁻¹ * ‖x - y‖)) = L * ‖x - y‖ := by ring
    linarith

lemma En_signCube_le_intLattice.{u} {n : ℕ} (hn : 1 ≤ n) :
    En.{u} n (signCube n) ≤ En.{u} n (intLattice n) := by
  unfold En
  refine le_csInf ?_ fun L hL => csInf_le ⟨1, fun _ h => by rcases h with ⟨hL1, _⟩; exact hL1⟩
    (IsExtConst_signCube_of_intLattice hL)
  refine ⟨(4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ), ?_, ?_⟩
  · have h1 : 1 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have h2 : 1 ≤ 4 * Real.pi + 2 * Real.sqrt 2 := by linarith [Real.two_le_pi, Real.sqrt_nonneg 2]
    nlinarith
  · intro Y _ _ _ f hf
    exact ⟨gluedExt n f, fun x hx => gluedExt_eq_self_of_mem_intLattice f hx, gluedExt_lipschitz hn hf⟩

/-- Lower bound on the Euclidean extension constant of the sign cube `{-1, 1}^n`:
`(1 / 3) * n^(1/6) ≤ E_n({-1, 1}^n)` for every `n ≥ 1`. -/
theorem lower_bound.{u} {n : ℕ} (hn : 1 ≤ n) :
    (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ En.{u} n (signCube n) := by
  unfold En
  refine le_csInf ?_ ?_
  · refine ⟨(4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ),
      IsExtConst_signCube_of_intLattice ?_⟩
    have hL_ge1 : 1 ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : 1 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have h2 : 1 ≤ 4 * Real.pi + 2 * Real.sqrt 2 := by linarith [Real.two_le_pi, Real.sqrt_nonneg 2]
      nlinarith
    exact ⟨hL_ge1, fun Y _ _ _ f hf =>
      ⟨gluedExt n f, fun x hx => gluedExt_eq_self_of_mem_intLattice f hx, gluedExt_lipschitz hn hf⟩⟩
  · intro L ⟨hL1, hExt⟩
    have hL_nn : 0 ≤ L := by linarith
    obtain ⟨F, hF_eq, hF_lip⟩ := hExt (DualLip0Q.{u} n) (deltaEval n) (deltaEval_lipschitz_on_signCube n)
    by_cases h8 : n < 8
    · have hlt : (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ 1 := by
        have hn_le : (n : ℝ) ≤ 8 := by exact_mod_cast h8.le
        have hr : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (8 : ℝ) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
        have h8_val : (8 : ℝ) ^ (1 / 6 : ℝ) = Real.sqrt 2 := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num,
            Real.sqrt_eq_rpow]
        rw [h8_val] at hr
        have hs2 : Real.sqrt 2 ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      exact hlt.trans hL1
    · push Not at h8
      let k : ℕ := Nat.floor ((n : ℝ) ^ (2 / 3 : ℝ))
      have hnr_ge : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8
      have h23_ge : (4 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        have h1 : (8 : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hnr_ge (by norm_num)
        have h2 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        linarith
      have hk_ge4 : 4 ≤ k := Nat.le_floor h23_ge
      have hk_le_n : k ≤ n := by
        have h1 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact Nat.floor_le_of_le h1
      have hk_le_r : (k : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hk_gt_r : (n : ℝ) ^ (2 / 3 : ℝ) - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 3 : ℝ))
        linarith
      have hlow := lip_lower_bound_of_k hL_nn hF_eq hF_lip k (by omega) hk_le_n
      have hpos_n : (0 : ℝ) < n := by linarith
      have hcoeff : Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) +
          Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) ≤
          3 * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
        have hpos_k : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hterm1 : Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) ≤
            (6 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
          have hkr_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (k : ℝ) := by linarith
          have heq1 : Real.sqrt (k : ℝ) / ((3 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) =
              (3 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg,
              ← Real.rpow_neg hpos_k.le]
            rw [show (k : ℝ) ^ (1 / 2 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ))) =
              (3 : ℝ) ^ (1 / 4 : ℝ) * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ))) by ring]
            rw [← Real.rpow_add hpos_k]; norm_num
          rw [heq1]
          have hpow : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
              (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hkr_ge (by norm_num : -(1 / 4 : ℝ) ≤ 0)
            rw [Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_mul hpos_n.le, show (2 / 3 : ℝ) * (-(1 / 4)) = -(1 / 6) by norm_num] at h1
            have h2 : (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
            rwa [h2] at h1
          calc (3 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ))
              ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = ((3 : ℝ) * 2) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
                rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
            _ = (6 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by norm_num
        have hterm2 : Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ) ≤
            Real.sqrt 2 * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
          have hnum : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
            have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            linarith
          have hden : (n : ℝ) / 2 ≤ ((n - k + 1 : ℕ) : ℝ) := by
            have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
              push_cast; rw [Nat.cast_sub hk_le_n]
            rw [hcast]
            have hk_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
              have h23_half : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) / 2 := by
                have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≥ 2 := by
                  have := Real.rpow_le_rpow (by norm_num) hnr_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
                  have h813 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
                    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
                    rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
                  linarith
                have hmul : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) := by
                  rw [← Real.rpow_add hpos_n]; norm_num
                nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) by positivity]
              linarith
            linarith
          calc Real.sqrt ((k - 1 : ℕ) : ℝ) / Real.sqrt ((n - k + 1 : ℕ) : ℝ)
              ≤ Real.sqrt ((n : ℝ) ^ (2 / 3 : ℝ)) / Real.sqrt ((n : ℝ) / 2) := by
                exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hnum)
                  (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hden)
            _ = Real.sqrt 2 * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
                rw [Real.sqrt_div (by positivity), div_div_eq_mul_div, mul_comm]
                rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_div_assoc]
                congr 1
                rw [← Real.rpow_mul hpos_n.le, show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num,
                  ← Real.rpow_sub hpos_n]
                norm_num
        have hsum_const := six_rpow_quarter_add_sqrt_two_lt_three
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) by positivity]
      have h1 : 1 ≤ L * (3 * (n : ℝ) ^ (-(1 / 6 : ℝ))) :=
        hlow.trans (mul_le_mul_of_nonneg_left hcoeff hL_nn)
      calc (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
          = 1 * ((1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
        _ ≤ (L * (3 * (n : ℝ) ^ (-(1 / 6 : ℝ)))) * ((1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = L * ((n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
        _ = L := by rw [← Real.rpow_add hpos_n]; norm_num

end EuclideanLattice
end ModuleLowerBoundFinal

/-! ==== Module 18/18: EuclideanLattice.lean ==== -/
section ModuleMain

namespace EuclideanLattice

/-- **Theorem 1 (general lattice box version).**
For every `n ≥ 1` and every product `B` of `n` consecutive integer intervals
(each containing at least two integers, possibly unbounded),
`(1 / 3) * n^(1/6) ≤ E_n(B) ≤ E_n(ℤ^n) ≤ (4π + 2√2) * n^(1/6)`. -/
theorem thm_main_box.{u} {n : ℕ} (hn : 1 ≤ n) {B : Set (Eucl n)} (hB : IsLatticeBox B) :
    (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ En.{u} n B ∧
    En.{u} n B ≤ En.{u} n (intLattice n) ∧
    En.{u} n (intLattice n) ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) := by
  have hup : En.{u} n (intLattice n) ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) :=
    En_intLattice_le.{u} hn
  have hne_int : {L : ℝ | IsExtConst.{u} (intLattice n) L}.Nonempty := by
    refine ⟨(4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ), ?_, ?_⟩
    · have h1 : 1 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have h2 : 1 ≤ 4 * Real.pi + 2 * Real.sqrt 2 := by linarith [Real.two_le_pi, Real.sqrt_nonneg 2]
      nlinarith
    · intro Y _ _ _ f hf
      exact ⟨gluedExt n f, fun x hx => gluedExt_eq_self_of_mem_intLattice f hx, gluedExt_lipschitz hn hf⟩
  have hmid : En.{u} n B ≤ En.{u} n (intLattice n) :=
    En_box_le_intLattice.{u} hB hne_int
  have hne_box : {L : ℝ | IsExtConst.{u} B L}.Nonempty :=
    let ⟨L, hL⟩ := hne_int; ⟨L, isExtConst_box_of_intLattice hB hL⟩
  have hlow : (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ En.{u} n B :=
    (lower_bound.{u} hn).trans (En_signCube_le_box.{u} hB hne_box)
  exact ⟨hlow, hmid, hup⟩

/-- **Theorem 1 (cube box `B_m = {0, ..., m}^n` version).**
For all integers `m, n ≥ 1`,
`(1 / 3) * n^(1/6) ≤ E_n(B_m) ≤ E_n(ℤ^n) ≤ (4π + 2√2) * n^(1/6)`. -/
theorem thm_main_unitCubeBox.{u} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ En.{u} n (unitCubeBox n m) ∧
    En.{u} n (unitCubeBox n m) ≤ En.{u} n (intLattice n) ∧
    En.{u} n (intLattice n) ≤ (4 * Real.pi + 2 * Real.sqrt 2) * (n : ℝ) ^ (1 / 6 : ℝ) :=
  thm_main_box.{u} hn (unitCubeBox_isLatticeBox hm)

#print axioms thm_main_box
#print axioms thm_main_unitCubeBox

end EuclideanLattice
end ModuleMain
