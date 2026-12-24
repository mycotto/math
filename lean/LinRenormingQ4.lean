import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# A uniformly asymptotically regular map without fixed points on Lin's renormed `ℓ₁` unit ball

Complete Lean 4 formalization of `24791222-lin-renorming-q4.tex` (Ma Yicen, December 3, 2026),
answering Question `Q₄` of Barroso and Ferreira:
* Section 1: Renormed space `ℓ₁` with weights `0 < γ₀ ≤ γ₁ ≤ ⋯ ↑ 1`, independent verification
  of the norm axioms (definiteness, homogeneity, triangle inequality), equivalence bounds
  `γ 0 * ‖x‖ ≤ ‖x‖_γ ≤ ‖x‖`, unit ball `B_γ`, and Lin's explicit weight `8^(m+1) / (1 + 8^(m+1))`.
* Section 2 (`thm_exact`): Simplex retraction followed by lazy right shift `A = (I + S) / 2`,
  fixed-point-freeness, `Lip_γ(T^n) ≤ 2 / γ 0`, exact displacement formula
  `sup_{x ∈ B_γ} ‖T^{n+1} x - T^n x‖_γ = 2^{-n} * choose n (n / 2)`, and Stirling asymptotic
  `~ √(2 / (π n))`.
* Section 3 (`thm_small`): Tail construction giving, for every `ε > 0`, a fixed-point-free,
  uniformly asymptotically regular self-map `T` of `B_γ` with `Lip_γ(T) ≤ 1 + ε` and
  `Lip_γ(T^n) ≤ 2 + ε` for every `n ≥ 1`.

Indexing note: 1-based paper coordinates `x₁, x₂, …` and weights `γ₁, γ₂, …` are represented
with 0-based `ℕ` indices `x 0, x 1, …` and `γ 0, γ 1, …`.
-/

noncomputable section

open Filter Topology BigOperators

namespace LinRenormingQ4

/-! ## Section 1: Setting, renorming formula, norm axioms, and equivalence bounds -/

/-- Real sequence space `ℓ₁(ℕ, ℝ)`. -/
abbrev l1 := lp (fun _ : ℕ => ℝ) 1

/-- Weight condition from Section 1: `0 < γ 0 ≤ γ 1 ≤ ⋯ ↑ 1`. -/
structure IsLinWeight (γ : ℕ → ℝ) : Prop where
  pos : ∀ m, 0 < γ m
  mono : Monotone γ
  tendsto_one : Tendsto γ atTop (nhds 1)

namespace IsLinWeight

lemma le_one {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (m : ℕ) : γ m ≤ 1 :=
  hγ.mono.ge_of_tendsto hγ.tendsto_one m

lemma nonneg {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (m : ℕ) : 0 ≤ γ m :=
  (hγ.pos m).le

end IsLinWeight

/-- Lin's explicit weight sequence `γ_m = 8^m / (1 + 8^m)` (with 1-based `m = k + 1`). -/
def linGamma (k : ℕ) : ℝ := (8 : ℝ) ^ (k + 1) / (1 + (8 : ℝ) ^ (k + 1))

theorem linGamma_isLinWeight : IsLinWeight linGamma where
  pos k := by
    unfold linGamma
    positivity
  mono a b hab := by
    unfold linGamma
    have hpow : (8 : ℝ) ^ (a + 1) ≤ (8 : ℝ) ^ (b + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have ha : 0 < 1 + (8 : ℝ) ^ (a + 1) := by positivity
    have hb : 0 < 1 + (8 : ℝ) ^ (b + 1) := by positivity
    rw [div_le_div_iff₀ ha hb]
    nlinarith
  tendsto_one := by
    have h8 : Tendsto (fun k : ℕ => ((8 : ℝ)⁻¹) ^ (k + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have heq : linGamma = (fun k : ℕ => 1 / (((8 : ℝ)⁻¹) ^ (k + 1) + 1)) := by
      funext k
      unfold linGamma
      have hp : (8 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      rw [inv_pow]
      field_simp [hp]
    rw [heq]
    have hden : Tendsto (fun k : ℕ => ((8 : ℝ)⁻¹) ^ (k + 1) + 1) atTop (nhds (0 + 1)) :=
      h8.add tendsto_const_nhds
    have hlim : Tendsto (fun k : ℕ => (1 : ℝ) / (((8 : ℝ)⁻¹) ^ (k + 1) + 1)) atTop (nhds (1 / (0 + 1))) :=
      tendsto_const_nhds.div hden (by norm_num)
    simpa using hlim

/-! ### Basic `ℓ₁` summability and norm formulas -/

lemma l1_summable_abs (x : l1) : Summable (fun j : ℕ => |x j|) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)] at h
  simpa [Real.norm_eq_abs] using h

lemma l1_norm_eq_tsum (x : l1) : ‖x‖ = ∑' j : ℕ, |x j| := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) x
  simpa [Real.norm_eq_abs] using h

lemma l1_norm_eq_tsum_of_nonneg {x : l1} (hx : ∀ j, 0 ≤ x j) : ‖x‖ = ∑' j : ℕ, x j := by
  rw [l1_norm_eq_tsum]
  congr 1; funext j
  exact abs_of_nonneg (hx j)

lemma l1_mk_memℓp {f : ℕ → ℝ} (hf : Summable (fun j => |f j|)) : Memℓp f 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simpa [Real.norm_eq_abs] using hf

def mkL1 (f : ℕ → ℝ) (hf : Summable (fun j => |f j|)) : l1 :=
  ⟨f, l1_mk_memℓp hf⟩

@[simp]
lemma mkL1_apply (f : ℕ → ℝ) (hf : Summable (fun j => |f j|)) (j : ℕ) :
    mkL1 f hf j = f j := rfl

lemma l1_add_nonneg_norm {x y : l1} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    ‖x + y‖ = ‖x‖ + ‖y‖ := by
  rw [l1_norm_eq_tsum_of_nonneg (fun j => add_nonneg (hx j) (hy j)),
      l1_norm_eq_tsum_of_nonneg hx, l1_norm_eq_tsum_of_nonneg hy]
  have hsx : Summable (fun j => x j) := by
    simpa [abs_of_nonneg (hx _)] using l1_summable_abs x
  have hsy : Summable (fun j => y j) := by
    simpa [abs_of_nonneg (hy _)] using l1_summable_abs y
  simpa [Pi.add_apply] using hsx.tsum_add hsy

/-- Standard unit vector `e_j` in `ℓ₁`. -/
def basis (j : ℕ) : l1 := lp.single 1 j (1 : ℝ)

@[simp]
lemma basis_apply (j k : ℕ) : basis j k = if k = j then 1 else 0 := by
  simp [basis, lp.single_apply, Pi.single_apply]

lemma basis_nonneg (j k : ℕ) : 0 ≤ basis j k := by
  rw [basis_apply]; split_ifs <;> norm_num

@[simp]
lemma basis_norm (j : ℕ) : ‖basis j‖ = 1 := by
  simp [basis, lp.norm_single]

/-- Right shift operator `S(x₀, x₁, …) = (0, x₀, x₁, …)`. -/
def shiftFun (x : l1) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | k + 1 => x k

lemma shiftFun_summable_abs (x : l1) : Summable (fun k : ℕ => |shiftFun x k|) := by
  rw [← summable_nat_add_iff 1]
  simpa [shiftFun] using l1_summable_abs x

def shift (x : l1) : l1 := mkL1 (shiftFun x) (shiftFun_summable_abs x)

@[simp]
lemma shift_zero_apply (x : l1) : shift x 0 = 0 := rfl

@[simp]
lemma shift_succ_apply (x : l1) (k : ℕ) : shift x (k + 1) = x k := rfl

lemma shift_add (x y : l1) : shift (x + y) = shift x + shift y := by
  ext k; cases k <;> simp

lemma shift_sub (x y : l1) : shift (x - y) = shift x - shift y := by
  ext k; cases k <;> simp

lemma shift_smul (c : ℝ) (x : l1) : shift (c • x) = c • shift x := by
  ext k; cases k <;> simp

lemma shift_zero : shift 0 = 0 := by
  ext k; cases k <;> simp

lemma shift_nonneg {x : l1} (hx : ∀ j, 0 ≤ x j) (k : ℕ) : 0 ≤ shift x k := by
  cases k with
  | zero => simp
  | succ k => exact hx k

@[simp]
lemma shift_norm (x : l1) : ‖shift x‖ = ‖x‖ := by
  rw [l1_norm_eq_tsum, l1_norm_eq_tsum]
  have hs := shiftFun_summable_abs x
  change ∑' j : ℕ, |shiftFun x j| = ∑' j : ℕ, |x j|
  rw [hs.tsum_eq_zero_add]
  simp [shiftFun]

lemma shift_basis (j : ℕ) : shift (basis j) = basis (j + 1) := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp

lemma shift_iter_basis (j m : ℕ) : shift^[j] (basis m) = basis (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, shift_basis, add_assoc]

lemma shift_iter_apply (j : ℕ) (x : l1) (k : ℕ) :
    shift^[j] x k = if j ≤ k then x (k - j) else 0 := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => simp
    | succ k =>
      simp only [shift_succ_apply, ih k, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

lemma shift_iter_add (j : ℕ) (x y : l1) : shift^[j] (x + y) = shift^[j] x + shift^[j] y := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, shift_add, ← Function.iterate_succ_apply' shift,
    ← Function.iterate_succ_apply' shift]

lemma shift_iter_smul (j : ℕ) (c : ℝ) (x : l1) : shift^[j] (c • x) = c • shift^[j] x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, shift_smul, ← Function.iterate_succ_apply' shift]

lemma shift_iter_norm (j : ℕ) (x : l1) : ‖shift^[j] x‖ = ‖x‖ := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', shift_norm, ih]

lemma shift_iter_nonneg (j : ℕ) {x : l1} (hx : ∀ k, 0 ≤ x k) (k : ℕ) : 0 ≤ shift^[j] x k := by
  rw [shift_iter_apply]; split_ifs <;> [exact hx _; exact le_rfl]

/-! ### Weighted tail sums and the renormed norm `‖x‖_γ` -/

/-- Tail `ℓ₁` sum `∑_{j ≥ m} |x_j|`. -/
def tailSum (x : l1) (m : ℕ) : ℝ := ∑' j : ℕ, |x (m + j)|

lemma tailSum_summable (x : l1) (m : ℕ) : Summable (fun j : ℕ => |x (m + j)|) :=
  (l1_summable_abs x).comp_injective (add_right_injective m)

lemma tailSum_nonneg (x : l1) (m : ℕ) : 0 ≤ tailSum x m :=
  tsum_nonneg (fun _ => abs_nonneg _)

lemma tailSum_zero_eq_norm (x : l1) : tailSum x 0 = ‖x‖ := by
  rw [tailSum, l1_norm_eq_tsum]; simp

lemma tailSum_le_norm (x : l1) (m : ℕ) : tailSum x m ≤ ‖x‖ := by
  rw [tailSum, l1_norm_eq_tsum]
  have hsum : Summable (fun j : ℕ => if m ≤ j then |x j| else 0) :=
    (l1_summable_abs x).of_nonneg_of_le (fun j => by split_ifs <;> positivity)
      (fun j => by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
  have heq : (∑' j : ℕ, |x (m + j)|) = ∑' j : ℕ, (if m ≤ j then |x j| else 0) := by
    have h3 : (∑' j : ℕ, (if m ≤ j then |x j| else 0)) =
        (∑ i ∈ Finset.range m, (if m ≤ i then |x i| else 0)) +
        ∑' j : ℕ, (if m ≤ j + m then |x (j + m)| else 0) :=
      (hsum.sum_add_tsum_nat_add m).symm
    rw [h3]
    have hz : ∑ i ∈ Finset.range m, (if m ≤ i then |x i| else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (not_le_of_gt (Finset.mem_range.mp hi))
    rw [hz, zero_add]
    congr 1; funext j
    simp [add_comm]
  rw [heq]
  exact hsum.tsum_le_tsum (fun j => by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
    (l1_summable_abs x)

lemma tailSum_zero (m : ℕ) : tailSum 0 m = 0 := by
  simp [tailSum]

lemma tailSum_smul (c : ℝ) (x : l1) (m : ℕ) : tailSum (c • x) m = |c| * tailSum x m := by
  unfold tailSum
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  rw [tsum_mul_left]

lemma tailSum_add_le (x y : l1) (m : ℕ) : tailSum (x + y) m ≤ tailSum x m + tailSum y m := by
  unfold tailSum
  have hx := tailSum_summable x m
  have hy := tailSum_summable y m
  have hxy := tailSum_summable (x + y) m
  rw [← hx.tsum_add hy]
  exact hxy.tsum_le_tsum (fun j => abs_add_le (x (m + j)) (y (m + j))) (hx.add hy)

lemma tailSum_neg (x : l1) (m : ℕ) : tailSum (-x) m = tailSum x m := by
  unfold tailSum
  congr 1; funext j
  simp [abs_neg]

lemma tailSum_eq_finset_sum_of_support (x : l1) (m K : ℕ)
    (hsupp : ∀ j, K ≤ j → x (m + j) = 0) :
    tailSum x m = ∑ j ∈ Finset.range K, |x (m + j)| := by
  unfold tailSum
  exact tsum_eq_sum fun j hj => by
    rw [hsupp j (by simpa [Finset.mem_range] using hj), abs_zero]

/-- Lin's renormed `ℓ₁` norm: `‖x‖_γ = sup_{m ≥ 0} γ_m * ∑_{j ≥ m} |x_j|`. -/
def gammaNorm (γ : ℕ → ℝ) (x : l1) : ℝ := ⨆ m : ℕ, γ m * tailSum x m

lemma gammaNorm_bddAbove {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) :
    BddAbove (Set.range (fun m : ℕ => γ m * tailSum x m)) := by
  refine ⟨‖x‖, ?_⟩
  rintro _ ⟨m, rfl⟩
  calc γ m * tailSum x m
      ≤ 1 * tailSum x m := mul_le_mul_of_nonneg_right (hγ.le_one m) (tailSum_nonneg x m)
    _ = tailSum x m := one_mul _
    _ ≤ ‖x‖ := tailSum_le_norm x m

lemma gamma_mul_tailSum_le_gammaNorm {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) (m : ℕ) :
    γ m * tailSum x m ≤ gammaNorm γ x :=
  le_ciSup (gammaNorm_bddAbove hγ x) m

/-! ### Independent verification of the norm axioms and equivalence bounds -/

/-- Equivalence lower bound: `γ 0 * ‖x‖ ≤ ‖x‖_γ`. -/
theorem gamma_zero_mul_norm_le_gammaNorm {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) :
    γ 0 * ‖x‖ ≤ gammaNorm γ x := by
  rw [← tailSum_zero_eq_norm]
  exact gamma_mul_tailSum_le_gammaNorm hγ x 0

/-- Equivalence upper bound: `‖x‖_γ ≤ ‖x‖`. -/
theorem gammaNorm_le_norm {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) :
    gammaNorm γ x ≤ ‖x‖ := by
  refine ciSup_le fun m => ?_
  calc γ m * tailSum x m
      ≤ 1 * tailSum x m := mul_le_mul_of_nonneg_right (hγ.le_one m) (tailSum_nonneg x m)
    _ = tailSum x m := one_mul _
    _ ≤ ‖x‖ := tailSum_le_norm x m

/-- Norm axiom 1a (nonnegativity): `0 ≤ ‖x‖_γ`. -/
theorem gammaNorm_nonneg {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) : 0 ≤ gammaNorm γ x :=
  le_trans (mul_nonneg (hγ.nonneg 0) (norm_nonneg x)) (gamma_zero_mul_norm_le_gammaNorm hγ x)

/-- Norm axiom 1b (zero vector): `‖0‖_γ = 0`. -/
theorem gammaNorm_zero {γ : ℕ → ℝ} (hγ : IsLinWeight γ) : gammaNorm γ 0 = 0 :=
  le_antisymm (by simpa using gammaNorm_le_norm hγ 0) (gammaNorm_nonneg hγ 0)

/-- Norm axiom 1c (definiteness / 正定性): `‖x‖_γ = 0 ↔ x = 0`. -/
theorem gammaNorm_eq_zero_iff {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) :
    gammaNorm γ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : γ 0 * ‖x‖ ≤ 0 := h ▸ gamma_zero_mul_norm_le_gammaNorm hγ x
    have hn : ‖x‖ ≤ 0 := by nlinarith [hγ.pos 0]
    exact norm_le_zero_iff.mp hn
  · rintro rfl
    exact gammaNorm_zero hγ

/-- Norm axiom 2 (positive homogeneity / 齐次性): `‖c • x‖_γ = |c| * ‖x‖_γ`. -/
theorem gammaNorm_smul {γ : ℕ → ℝ} (c : ℝ) (x : l1) :
    gammaNorm γ (c • x) = |c| * gammaNorm γ x := by
  unfold gammaNorm
  have heq : (fun m : ℕ => γ m * tailSum (c • x) m) =
      (fun m : ℕ => |c| * (γ m * tailSum x m)) := by
    funext m; rw [tailSum_smul]; ring
  rw [heq]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) (fun m => γ m * tailSum x m)).symm

/-- Norm axiom 3 (triangle inequality / 三角不等式): `‖x + y‖_γ ≤ ‖x‖_γ + ‖y‖_γ`. -/
theorem gammaNorm_add_le {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x y : l1) :
    gammaNorm γ (x + y) ≤ gammaNorm γ x + gammaNorm γ y := by
  refine ciSup_le fun m => ?_
  calc γ m * tailSum (x + y) m
      ≤ γ m * (tailSum x m + tailSum y m) :=
        mul_le_mul_of_nonneg_left (tailSum_add_le x y m) (hγ.nonneg m)
    _ = γ m * tailSum x m + γ m * tailSum y m := by ring
    _ ≤ gammaNorm γ x + gammaNorm γ y :=
        add_le_add (gamma_mul_tailSum_le_gammaNorm hγ x m)
          (gamma_mul_tailSum_le_gammaNorm hγ y m)

theorem gammaNorm_neg (γ : ℕ → ℝ) (x : l1) :
    gammaNorm γ (-x) = gammaNorm γ x := by
  unfold gammaNorm
  congr 1; funext m; rw [tailSum_neg]

theorem gammaNorm_sub_comm (γ : ℕ → ℝ) (x y : l1) :
    gammaNorm γ (x - y) = gammaNorm γ (y - x) := by
  rw [← gammaNorm_neg γ (y - x), neg_sub]

/-- Renormed unit ball `B_γ = {x ∈ ℓ₁ : ‖x‖_γ ≤ 1}`. -/
def unitBall (γ : ℕ → ℝ) : Set l1 := {x | gammaNorm γ x ≤ 1}

/-- Lipschitz constant bound `Lip_γ(f) ≤ L` on `B_γ` with respect to `‖·‖_γ`. -/
def IsGammaLipschitzOn (γ : ℕ → ℝ) (f : l1 → l1) (L : ℝ) : Prop :=
  ∀ x ∈ unitBall γ, ∀ y ∈ unitBall γ, gammaNorm γ (f x - f y) ≤ L * gammaNorm γ (x - y)

lemma norm_le_gammaNorm_div {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) :
    ‖x‖ ≤ gammaNorm γ x / γ 0 := by
  rw [le_div_iff₀ (hγ.pos 0)]
  linarith [gamma_zero_mul_norm_le_gammaNorm hγ x]

lemma tailSum_le_gammaNorm_div {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) (m : ℕ) :
    tailSum x m ≤ gammaNorm γ x / γ m := by
  rw [le_div_iff₀ (hγ.pos m)]
  linarith [gamma_mul_tailSum_le_gammaNorm hγ x m]

lemma basis_mem_unitBall {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (m : ℕ) :
    basis m ∈ unitBall γ := by
  change gammaNorm γ (basis m) ≤ 1
  calc gammaNorm γ (basis m) ≤ ‖basis m‖ := gammaNorm_le_norm hγ _
    _ = 1 := basis_norm m

/-! ## Section 2: The simplex construction and its exact rate (`thm:exact`) -/

/-- Coordinatewise absolute value on `ℓ₁`. -/
def absVec (x : l1) : l1 :=
  mkL1 (fun j => |x j|) (by simpa [abs_abs] using l1_summable_abs x)

@[simp]
lemma absVec_apply (x : l1) (j : ℕ) : absVec x j = |x j| := rfl

lemma absVec_nonneg (x : l1) (j : ℕ) : 0 ≤ absVec x j := abs_nonneg _

lemma absVec_norm (x : l1) : ‖absVec x‖ = ‖x‖ := by
  rw [l1_norm_eq_tsum, l1_norm_eq_tsum]
  congr 1; funext j; simp [abs_abs]

lemma absVec_eq_self_of_nonneg {x : l1} (hx : ∀ j, 0 ≤ x j) : absVec x = x := by
  ext j; exact abs_of_nonneg (hx j)

lemma absVec_lipschitz (x y : l1) : ‖absVec x - absVec y‖ ≤ ‖x - y‖ := by
  rw [l1_norm_eq_tsum, l1_norm_eq_tsum]
  exact (l1_summable_abs (absVec x - absVec y)).tsum_le_tsum
    (fun j => abs_abs_sub_abs_le_abs_sub (x j) (y j))
    (l1_summable_abs (x - y))

/-- The probability simplex `K = {u ∈ ℓ₁ : u ≥ 0, ‖u‖₁ = 1}`. -/
def simplex : Set l1 := {u | (∀ j, 0 ≤ u j) ∧ ‖u‖ = 1}

lemma simplex_subset_unitBall {γ : ℕ → ℝ} (hγ : IsLinWeight γ) :
    simplex ⊆ unitBall γ := by
  intro u hu
  change gammaNorm γ u ≤ 1
  calc gammaNorm γ u ≤ ‖u‖ := gammaNorm_le_norm hγ u
    _ = 1 := hu.2

/-- Retraction `R(x) = u / max{1, s} + (1 - s)_+ e₀` where `u = |x|`, `s = ‖u‖₁`. -/
def retractAt (m : ℕ) (x : l1) : l1 :=
  let u := absVec x
  let s := ‖u‖
  (max 1 s)⁻¹ • u + max 0 (1 - s) • basis m

/-- Simplex retraction `R = retractAt 0`. -/
abbrev retract (x : l1) : l1 := retractAt 0 x

lemma retractAt_nonneg (m : ℕ) (x : l1) (j : ℕ) : 0 ≤ retractAt m x j := by
  dsimp [retractAt]
  apply add_nonneg
  · exact mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 _))) (abs_nonneg _)
  · exact mul_nonneg (le_max_left 0 _) (basis_nonneg m j)

lemma retractAt_norm (m : ℕ) (x : l1) : ‖retractAt m x‖ = 1 := by
  dsimp [retractAt]
  set u := absVec x
  set s := ‖u‖
  have h1 : ∀ j, 0 ≤ ((max 1 s)⁻¹ • u) j := fun j =>
    mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 s))) (absVec_nonneg x j)
  have h2 : ∀ j, 0 ≤ (max 0 (1 - s) • basis m) j := fun j =>
    mul_nonneg (le_max_left 0 _) (basis_nonneg m j)
  rw [l1_add_nonneg_norm h1 h2, norm_smul, norm_smul, basis_norm, mul_one]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 s))),
      Real.norm_of_nonneg (le_max_left 0 (1 - s))]
  by_cases hs : s ≤ 1
  · rw [max_eq_left hs, max_eq_right (by linarith : 0 ≤ 1 - s)]
    ring
  · push Not at hs
    rw [max_eq_right hs.le, max_eq_left (by linarith : 1 - s ≤ 0)]
    have hs0 : s ≠ 0 := by linarith
    field_simp [hs0]
    ring

lemma retract_mem_simplex (x : l1) : retract x ∈ simplex :=
  ⟨retractAt_nonneg 0 x, retractAt_norm 0 x⟩

lemma retractAt_eq_self_of_nonneg_norm_one {m : ℕ} {u : l1} (hu : ∀ j, 0 ≤ u j) (hn : ‖u‖ = 1) :
    retractAt m u = u := by
  simp [retractAt, absVec_eq_self_of_nonneg hu, hn]

lemma retract_fix_simplex {u : l1} (hu : u ∈ simplex) : retract u = u :=
  retractAt_eq_self_of_nonneg_norm_one hu.1 hu.2

/-- `2`-Lipschitz bound for `retractAt m` on nonnegative pairs with both masses `≤ 1`. -/
lemma retractAt_lip_le_one (m : ℕ) {u v : l1} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hs : ‖u‖ ≤ 1) (ht : ‖v‖ ≤ 1) :
    ‖retractAt m u - retractAt m v‖ ≤ 2 * ‖u - v‖ := by
  have heq : retractAt m u - retractAt m v = (u - v) + (‖v‖ - ‖u‖) • basis m := by
    simp only [retractAt, absVec_eq_self_of_nonneg hu, absVec_eq_self_of_nonneg hv,
      max_eq_left hs, max_eq_left ht, max_eq_right (by linarith : 0 ≤ 1 - ‖u‖),
      max_eq_right (by linarith : 0 ≤ 1 - ‖v‖), inv_one, one_smul]
    ext j; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]
  calc ‖(u - v) + (‖v‖ - ‖u‖) • basis m‖
      ≤ ‖u - v‖ + ‖(‖v‖ - ‖u‖) • basis m‖ := norm_add_le _ _
    _ = ‖u - v‖ + |‖v‖ - ‖u‖| := by rw [norm_smul, basis_norm, mul_one, Real.norm_eq_abs]
    _ = ‖u - v‖ + |‖u‖ - ‖v‖| := by rw [abs_sub_comm]
    _ ≤ ‖u - v‖ + ‖u - v‖ := by linarith [abs_norm_sub_norm_le u v]
    _ = 2 * ‖u - v‖ := by ring

/-- `2`-Lipschitz bound for `retractAt m` on nonnegative pairs with `s ≥ t ≥ 1`. -/
lemma retractAt_lip_ge_one (m : ℕ) {u v : l1} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (ht : 1 ≤ ‖v‖) (hst : ‖v‖ ≤ ‖u‖) :
    ‖retractAt m u - retractAt m v‖ ≤ 2 * ‖u - v‖ := by
  set s := ‖u‖
  set t := ‖v‖
  have hs : 1 ≤ s := le_trans ht hst
  have hspos : 0 < s := by linarith
  have htpos : 0 < t := by linarith
  have heq : retractAt m u - retractAt m v = s⁻¹ • (u - v) + (s⁻¹ - t⁻¹) • v := by
    unfold retractAt
    rw [absVec_eq_self_of_nonneg hu, absVec_eq_self_of_nonneg hv]
    dsimp only
    change (max 1 s)⁻¹ • u + max 0 (1 - s) • basis m - ((max 1 t)⁻¹ • v + max 0 (1 - t) • basis m) =
      s⁻¹ • (u - v) + (s⁻¹ - t⁻¹) • v
    rw [max_eq_right hs, max_eq_right ht, max_eq_left (by linarith : 1 - s ≤ 0),
        max_eq_left (by linarith : 1 - t ≤ 0), zero_smul, add_zero, add_zero]
    ext j; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]
  have h1 : |s⁻¹ - t⁻¹| * t = (s - t) / s := by
    have hdiff : s⁻¹ - t⁻¹ = -(s - t) / (s * t) := by
      field_simp [hspos.ne', htpos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (mul_pos hspos htpos)]
    field_simp [hspos.ne', htpos.ne']
  calc ‖s⁻¹ • (u - v) + (s⁻¹ - t⁻¹) • v‖
      ≤ ‖s⁻¹ • (u - v)‖ + ‖(s⁻¹ - t⁻¹) • v‖ := norm_add_le _ _
    _ = s⁻¹ * ‖u - v‖ + |s⁻¹ - t⁻¹| * t := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le), Real.norm_eq_abs]
    _ = (‖u - v‖ + (s - t)) / s := by rw [h1]; field_simp [hspos.ne']
    _ ≤ (‖u - v‖ + ‖u - v‖) / s := by
        apply div_le_div_of_nonneg_right _ hspos.le
        have hst_le : s - t ≤ ‖u - v‖ :=
          le_trans (le_abs_self _) (abs_norm_sub_norm_le u v)
        linarith
    _ = 2 * ‖u - v‖ / s := by ring
    _ ≤ 2 * ‖u - v‖ := div_le_self (by positivity) hs

/-- `2`-Lipschitz bound for `retractAt m` on all of `ℓ₁`. -/
lemma retractAt_lipschitz (m : ℕ) (x y : l1) :
    ‖retractAt m x - retractAt m y‖ ≤ 2 * ‖x - y‖ := by
  have hnn : ∀ u v : l1, (∀ j, 0 ≤ u j) → (∀ j, 0 ≤ v j) →
      ‖retractAt m u - retractAt m v‖ ≤ 2 * ‖u - v‖ := by
    intro u v hu hv
    by_cases hs : ‖u‖ ≤ 1
    · by_cases ht : ‖v‖ ≤ 1
      · exact retractAt_lip_le_one m hu hv hs ht
      · push Not at ht
        -- Split segment between u and v at mass 1
        set α := (1 - ‖u‖) / (‖v‖ - ‖u‖)
        have hden : 0 < ‖v‖ - ‖u‖ := by linarith
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
        have hα1 : α ≤ 1 := by rw [div_le_one hden]; linarith
        set w : l1 := (1 - α) • u + α • v
        have hw_nn : ∀ j, 0 ≤ w j := fun j =>
          add_nonneg (mul_nonneg (by linarith) (hu j)) (mul_nonneg hα0 (hv j))
        have hw_norm : ‖w‖ = 1 := by
          rw [l1_add_nonneg_norm (fun j => mul_nonneg (by linarith) (hu j))
                (fun j => mul_nonneg hα0 (hv j)),
              norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα0]
          dsimp [α]; field_simp [hden.ne']; ring
        have huw : ‖u - w‖ = α * ‖u - v‖ := by
          have : u - w = α • (u - v) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, norm_smul, Real.norm_of_nonneg hα0]
        have hwv : ‖w - v‖ = (1 - α) * ‖u - v‖ := by
          have : w - v = (1 - α) • (u - v) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
        calc ‖retractAt m u - retractAt m v‖
            ≤ ‖retractAt m u - retractAt m w‖ + ‖retractAt m w - retractAt m v‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * ‖u - w‖ + 2 * ‖w - v‖ :=
              add_le_add (retractAt_lip_le_one m hu hw_nn hs hw_norm.le)
                (by rw [norm_sub_rev (retractAt m w), norm_sub_rev w]
                    exact retractAt_lip_ge_one m hv hw_nn hw_norm.ge (by linarith))
          _ = 2 * ‖u - v‖ := by rw [huw, hwv]; ring
    · push Not at hs
      by_cases ht : ‖v‖ ≤ 1
      · rw [norm_sub_rev (retractAt m u), norm_sub_rev u]
        -- Symmetric case: swap u and v
        set α := (1 - ‖v‖) / (‖u‖ - ‖v‖)
        have hden : 0 < ‖u‖ - ‖v‖ := by linarith
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
        have hα1 : α ≤ 1 := by rw [div_le_one hden]; linarith
        set w : l1 := (1 - α) • v + α • u
        have hw_nn : ∀ j, 0 ≤ w j := fun j =>
          add_nonneg (mul_nonneg (by linarith) (hv j)) (mul_nonneg hα0 (hu j))
        have hw_norm : ‖w‖ = 1 := by
          rw [l1_add_nonneg_norm (fun j => mul_nonneg (by linarith) (hv j))
                (fun j => mul_nonneg hα0 (hu j)),
              norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα0]
          dsimp [α]; field_simp [hden.ne']; ring
        have hvw : ‖v - w‖ = α * ‖v - u‖ := by
          have : v - w = α • (v - u) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, norm_smul, Real.norm_of_nonneg hα0]
        have hwu : ‖w - u‖ = (1 - α) * ‖v - u‖ := by
          have : w - u = (1 - α) • (v - u) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
        calc ‖retractAt m v - retractAt m u‖
            ≤ ‖retractAt m v - retractAt m w‖ + ‖retractAt m w - retractAt m u‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * ‖v - w‖ + 2 * ‖w - u‖ :=
              add_le_add (retractAt_lip_le_one m hv hw_nn ht hw_norm.le)
                (by rw [norm_sub_rev (retractAt m w), norm_sub_rev w]
                    exact retractAt_lip_ge_one m hu hw_nn hw_norm.ge (by linarith))
          _ = 2 * ‖v - u‖ := by rw [hvw, hwu]; ring
      · push Not at ht
        by_cases hst : ‖v‖ ≤ ‖u‖
        · exact retractAt_lip_ge_one m hu hv ht.le hst
        · rw [norm_sub_rev (retractAt m u), norm_sub_rev u]
          exact retractAt_lip_ge_one m hv hu hs.le (le_of_not_ge hst)
  have h1 : retractAt m x = retractAt m (absVec x) := by
    simp [retractAt, absVec_eq_self_of_nonneg (absVec_nonneg x)]
  have h2 : retractAt m y = retractAt m (absVec y) := by
    simp [retractAt, absVec_eq_self_of_nonneg (absVec_nonneg y)]
  rw [h1, h2]
  exact le_trans (hnn _ _ (absVec_nonneg x) (absVec_nonneg y))
    (mul_le_mul_of_nonneg_left (absVec_lipschitz x y) (by norm_num))

/-! ### Averaged shift operator `A_λ = (1 - λ) I + λ S` and binomial expansion -/

/-- Weighted lazy right shift `A_λ(x) = (1 - λ) x + λ S x`. -/
def avgShift (lam : ℝ) (x : l1) : l1 := (1 - lam) • x + lam • shift x

/-- Symmetric lazy right shift `A = (I + S) / 2`. -/
abbrev lazyShift (x : l1) : l1 := avgShift (1 / 2) x

lemma avgShift_add (lam : ℝ) (x y : l1) :
    avgShift lam (x + y) = avgShift lam x + avgShift lam y := by
  simp only [avgShift, shift_add, smul_add]; abel

lemma avgShift_sub (lam : ℝ) (x y : l1) :
    avgShift lam (x - y) = avgShift lam x - avgShift lam y := by
  simp only [avgShift, shift_sub, smul_sub]; abel

lemma avgShift_smul (lam c : ℝ) (x : l1) :
    avgShift lam (c • x) = c • avgShift lam x := by
  simp only [avgShift, shift_smul, smul_add, smul_comm c]

lemma avgShift_iter_add (lam : ℝ) (n : ℕ) (x y : l1) :
    (avgShift lam)^[n] (x + y) = (avgShift lam)^[n] x + (avgShift lam)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, avgShift_add,
        ← Function.iterate_succ_apply' (avgShift lam), ← Function.iterate_succ_apply' (avgShift lam)]

lemma avgShift_iter_sub (lam : ℝ) (n : ℕ) (x y : l1) :
    (avgShift lam)^[n] (x - y) = (avgShift lam)^[n] x - (avgShift lam)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, avgShift_sub,
        ← Function.iterate_succ_apply' (avgShift lam), ← Function.iterate_succ_apply' (avgShift lam)]

lemma avgShift_iter_smul (lam : ℝ) (n : ℕ) (c : ℝ) (x : l1) :
    (avgShift lam)^[n] (c • x) = c • (avgShift lam)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, avgShift_smul, ← Function.iterate_succ_apply' (avgShift lam)]

lemma avgShift_iter_sum {ι : Type*} (lam : ℝ) (n : ℕ) (s : Finset ι) (f : ι → l1) :
    (avgShift lam)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (avgShift lam)^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [avgShift, shift_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, avgShift_iter_add, ih, Finset.sum_insert ha]

lemma avgShift_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x : l1}
    (hx : ∀ j, 0 ≤ x j) (k : ℕ) : 0 ≤ avgShift lam x k := by
  simp only [avgShift, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg (by linarith) (hx k)) (mul_nonneg h0 (shift_nonneg hx k))

lemma avgShift_norm_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : l1) :
    ‖avgShift lam x‖ ≤ ‖x‖ := by
  calc ‖(1 - lam) • x + lam • shift x‖
      ≤ ‖(1 - lam) • x‖ + ‖lam • shift x‖ := norm_add_le _ _
    _ = (1 - lam) * ‖x‖ + lam * ‖x‖ := by
        rw [norm_smul, norm_smul, shift_norm,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
    _ = ‖x‖ := by ring

lemma avgShift_norm_eq_of_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x : l1}
    (hx : ∀ j, 0 ≤ x j) : ‖avgShift lam x‖ = ‖x‖ := by
  rw [avgShift, l1_add_nonneg_norm
        (fun j => mul_nonneg (by linarith) (hx j))
        (fun j => mul_nonneg h0 (shift_nonneg hx j)),
      norm_smul, norm_smul, shift_norm,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
  ring

lemma avgShift_iter_norm_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) (x : l1) :
    ‖(avgShift lam)^[n] x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (avgShift_norm_le h0 h1 _) ih

lemma avgShift_sub_id_norm_le {lam : ℝ} (h0 : 0 ≤ lam) (x : l1) :
    ‖avgShift lam x - x‖ ≤ 2 * lam * ‖x‖ := by
  have heq : avgShift lam x - x = lam • (shift x - x) := by
    ext j; simp only [avgShift, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, norm_smul, Real.norm_of_nonneg h0]
  calc lam * ‖shift x - x‖
      ≤ lam * (‖shift x‖ + ‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) h0
    _ = 2 * lam * ‖x‖ := by rw [shift_norm]; ring

/-- Binomial probability `p(lam, n, j) = C(n, j) * lam^j * (1 - lam)^(n - j)` (0 for `j > n`). -/
def binomProb (lam : ℝ) (n j : ℕ) : ℝ :=
  if j ≤ n then (Nat.choose n j : ℝ) * lam ^ j * (1 - lam) ^ (n - j) else 0

lemma binomProb_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n j : ℕ) :
    0 ≤ binomProb lam n j := by
  unfold binomProb
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _))
      (pow_nonneg (by linarith) _)
  · exact le_rfl

lemma binomProb_eq_zero_of_gt (lam : ℝ) {n j : ℕ} (h : n < j) :
    binomProb lam n j = 0 := by
  unfold binomProb; simp [not_le_of_gt h]

lemma binomProb_succ (lam : ℝ) (n j : ℕ) :
    binomProb lam (n + 1) (j + 1) =
      (1 - lam) * binomProb lam n (j + 1) + lam * binomProb lam n j := by
  unfold binomProb
  by_cases hj : j + 1 ≤ n + 1
  · have hjn : j ≤ n := Nat.le_of_succ_le_succ hj
    rw [if_pos hj, if_pos hjn]
    by_cases hjn' : j + 1 ≤ n
    · rw [if_pos hjn', Nat.choose_succ_succ, Nat.cast_add]
      have he1 : n + 1 - (j + 1) = n - j := by omega
      have he2 : n - j = (n - (j + 1)) + 1 := by omega
      rw [he1, he2, pow_succ (1 - lam), pow_succ lam]
      ring
    · have hjeq : j = n := by omega
      subst hjeq
      rw [if_neg (by omega : ¬ j + 1 ≤ j)]
      simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
        mul_zero, zero_add]
      rw [pow_succ lam]; ring
  · rw [if_neg hj, if_neg (by omega), if_neg (by omega)]; ring

lemma binomProb_zero (lam : ℝ) (n : ℕ) :
    binomProb lam (n + 1) 0 = (1 - lam) * binomProb lam n 0 := by
  unfold binomProb
  simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one, one_mul, Nat.sub_zero]
  rw [pow_succ (1 - lam)]; ring

/-- Exact binomial expansion: `A_λ^n u = ∑_{j=0}^n p(lam, n, j) S^j u`. -/
lemma avgShift_iter_eq_sum (lam : ℝ) (n : ℕ) (u : l1) :
    (avgShift lam)^[n] u = ∑ j ∈ Finset.range (n + 1), binomProb lam n j • shift^[j] u := by
  induction n with
  | zero => simp [binomProb]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, avgShift]
    have hsum1 : (1 - lam) • ∑ j ∈ Finset.range (n + 1), binomProb lam n j • shift^[j] u =
        ∑ j ∈ Finset.range (n + 1), ((1 - lam) * binomProb lam n j) • shift^[j] u := by
      rw [Finset.smul_sum]; congr 1; funext j; rw [smul_smul]
    have hshift_sum : ∀ (s : Finset ℕ) (f : ℕ → l1),
        shift (∑ j ∈ s, f j) = ∑ j ∈ s, shift (f j) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp [shift_zero]
      | insert a s ha ihs => rw [Finset.sum_insert ha, shift_add, ihs, Finset.sum_insert ha]
    have hsum2 : lam • shift (∑ j ∈ Finset.range (n + 1), binomProb lam n j • shift^[j] u) =
        ∑ j ∈ Finset.range (n + 1), (lam * binomProb lam n j) • shift^[j + 1] u := by
      rw [hshift_sum, Finset.smul_sum]
      congr 1; funext j
      rw [shift_smul, smul_smul, ← Function.iterate_succ_apply' shift]
    rw [hsum1, hsum2]
    rw [Finset.sum_range_succ' (fun j => binomProb lam (n + 1) j • shift^[j] u) (n + 1)]
    rw [Finset.sum_range_succ' (fun j => ((1 - lam) * binomProb lam n j) • shift^[j] u) n]
    rw [Finset.sum_range_succ (fun j => (lam * binomProb lam n j) • shift^[j + 1] u) n]
    rw [Finset.sum_range_succ (fun j => binomProb lam (n + 1) (j + 1) • shift^[j + 1] u) n]
    simp only [Function.iterate_zero_apply]
    have h0 : binomProb lam (n + 1) 0 • u = ((1 - lam) * binomProb lam n 0) • u := by
      rw [binomProb_zero]
    have htop : binomProb lam (n + 1) (n + 1) • shift^[n + 1] u =
        (lam * binomProb lam n n) • shift^[n + 1] u := by
      rw [binomProb_succ, binomProb_eq_zero_of_gt lam (Nat.lt_succ_self n)]
      simp
    have hmid : ∑ j ∈ Finset.range n, binomProb lam (n + 1) (j + 1) • shift^[j + 1] u =
        (∑ j ∈ Finset.range n, ((1 - lam) * binomProb lam n (j + 1)) • shift^[j + 1] u) +
        (∑ j ∈ Finset.range n, (lam * binomProb lam n j) • shift^[j + 1] u) := by
      rw [← Finset.sum_add_distrib]
      congr 1; funext j
      rw [binomProb_succ, add_smul]
    rw [h0, htop, hmid]; abel

/-- Previous binomial probability `p(lam, n, j - 1)` (0 at `j = 0`). -/
def binomProbPrev (lam : ℝ) (n j : ℕ) : ℝ :=
  match j with
  | 0 => 0
  | j + 1 => binomProb lam n j

/-- Exact difference expansion: `(A_λ - I) A_λ^n u = ∑_{j=0}^{n+1} lam * (p_{j-1} - p_j) S^j u`. -/
lemma avgShift_diff_iter_eq_sum (lam : ℝ) (n : ℕ) (u : l1) :
    avgShift lam ((avgShift lam)^[n] u) - (avgShift lam)^[n] u =
      ∑ j ∈ Finset.range (n + 2),
        (lam * (binomProbPrev lam n j - binomProb lam n j)) • shift^[j] u := by
  have heq : avgShift lam ((avgShift lam)^[n] u) - (avgShift lam)^[n] u =
      lam • (shift ((avgShift lam)^[n] u) - (avgShift lam)^[n] u) := by
    ext j; simp only [avgShift, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, avgShift_iter_eq_sum]
  have hshift_sum : ∀ (s : Finset ℕ) (f : ℕ → l1),
      shift (∑ j ∈ s, f j) = ∑ j ∈ s, shift (f j) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [shift_zero]
    | insert a s ha ihs => rw [Finset.sum_insert ha, shift_add, ihs, Finset.sum_insert ha]
  rw [hshift_sum]
  have hs1 : ∑ j ∈ Finset.range (n + 1), shift (binomProb lam n j • shift^[j] u) =
      ∑ j ∈ Finset.range (n + 2), binomProbPrev lam n j • shift^[j] u := by
    rw [Finset.sum_range_succ' (fun j => binomProbPrev lam n j • shift^[j] u) (n + 1)]
    simp only [binomProbPrev, zero_smul, add_zero]
    congr 1; funext j
    rw [shift_smul, ← Function.iterate_succ_apply' shift]
  have hs2 : ∑ j ∈ Finset.range (n + 1), binomProb lam n j • shift^[j] u =
      ∑ j ∈ Finset.range (n + 2), binomProb lam n j • shift^[j] u := by
    rw [Finset.sum_range_succ _ (n + 1), binomProb_eq_zero_of_gt lam (Nat.lt_succ_self n)]
    simp
  rw [hs1, hs2, ← Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1; funext j
  rw [← sub_smul, smul_smul]

/-- Unimodal telescoping sum lemma: if `f` rises up to `m` and falls afterwards with
`f 0 ≥ 0` and `f (K + 1) = 0`, then `∑_{j=0}^{K+1} |f_{j-1} - f_j| = 2 * f m`. -/
lemma unimodal_abs_diff_sum (f : ℕ → ℝ) (K m : ℕ) (hm : m ≤ K)
    (hnonneg : ∀ j, 0 ≤ f j)
    (hzero : f (K + 1) = 0)
    (hinc : ∀ j < m, f j ≤ f (j + 1))
    (hdec : ∀ j, m ≤ j → f (j + 1) ≤ f j) :
    ∑ j ∈ Finset.range (K + 2), |((match j with | 0 => 0 | j' + 1 => f j') - f j)| = 2 * f m := by
  have hsplit : Finset.range (K + 2) = Finset.range (m + 1) ∪ (Finset.Ico (m + 1) (K + 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (K + 2)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_range] at h1
    simp only [Finset.mem_Ico] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∀ p : ℕ, (∀ j < p, f j ≤ f (j + 1)) →
      ∑ j ∈ Finset.range (p + 1), |((match j with | 0 => 0 | j' + 1 => f j') - f j)| = f p := by
    intro p hp
    induction p with
    | zero => simp [abs_of_nonneg (hnonneg 0)]
    | succ p ih =>
      rw [Finset.sum_range_succ, ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))]
      have hle : f p ≤ f (p + 1) := hp p (Nat.lt_succ_self p)
      dsimp only
      rw [abs_of_nonpos (by linarith)]
      ring
  have hright : ∀ a b : ℕ, a ≤ b → (∀ j, a ≤ j → f (j + 1) ≤ f j) →
      ∑ j ∈ Finset.Ico (a + 1) (b + 1), |((match j with | 0 => 0 | j' + 1 => f j') - f j)| =
        f a - f b := by
    intro a b hab hdb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      by_cases hba : a ≤ b
      · have heq : Finset.Ico (a + 1) (b + 2) = Finset.Ico (a + 1) (b + 1) ∪ {b + 1} := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        rw [heq, Finset.sum_union (by simp), Finset.sum_singleton, ih hba]
        have hle : f (b + 1) ≤ f b := hdb b hba
        dsimp only
        rw [abs_of_nonneg (by linarith)]
        ring
      · have haeq : a = b + 1 := by omega
        subst haeq; simp
  rw [hleft m hinc, hright m (K + 1) (by omega) hdec, hzero]
  ring

/-- Binomial probability mode `m = ⌊(n + 1) * lam⌋`. -/
def binomMode (lam : ℝ) (n : ℕ) : ℕ := Nat.floor ((n + 1 : ℝ) * lam)

lemma binomMode_le {lam : ℝ} (h1 : lam < 1) (n : ℕ) : binomMode lam n ≤ n := by
  unfold binomMode
  have hlt : (n + 1 : ℝ) * lam < (n + 1 : ℝ) := by
    have hp : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    nlinarith
  have hfl : Nat.floor ((n + 1 : ℝ) * lam) < n + 1 := by
    by_cases h : 0 ≤ (n + 1 : ℝ) * lam
    · exact (Nat.floor_lt h).mpr (by push_cast; exact hlt)
    · rw [Nat.floor_of_nonpos (le_of_not_ge h)]; omega
  omega

lemma binomProb_mono_left {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n j : ℕ)
    (hj : j < binomMode lam n) : binomProb lam n j ≤ binomProb lam n (j + 1) := by
  have hm : binomMode lam n ≤ n := binomMode_le h1 n
  have hjn : j + 1 ≤ n := by omega
  have hjn' : j ≤ n := by omega
  unfold binomProb
  rw [if_pos hjn', if_pos hjn]
  have hch : (Nat.choose n (j + 1) : ℝ) * (j + 1 : ℝ) = (Nat.choose n j : ℝ) * (n - j : ℝ) := by
    have := Nat.choose_succ_right_eq n j
    have hc : ((Nat.choose n (j + 1) * (j + 1) : ℕ) : ℝ) = ((Nat.choose n j * (n - j) : ℕ) : ℝ) :=
      by exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjn'] at hc
    simpa [Nat.cast_add, Nat.cast_one] using hc
  have hfl : (j + 1 : ℝ) ≤ (n + 1 : ℝ) * lam := by
    have h1j : (j + 1 : ℝ) ≤ (binomMode lam n : ℝ) := by exact_mod_cast hj
    exact le_trans h1j (Nat.floor_le (by positivity))
  have hrat : (j + 1 : ℝ) * (1 - lam) ≤ (n - j : ℝ) * lam := by nlinarith
  have hpow1 : lam ^ (j + 1) = lam ^ j * lam := pow_succ lam j
  have hpow2 : (1 - lam) ^ (n - j) = (1 - lam) ^ (n - (j + 1)) * (1 - lam) := by
    have : n - j = (n - (j + 1)) + 1 := by omega
    rw [this, pow_succ]
  have hpos : (0 : ℝ) < (j + 1 : ℝ) * (1 - lam) := by
    have : 0 < 1 - lam := by linarith
    positivity
  have hmul_le :
      (Nat.choose n j : ℝ) * lam ^ j * (1 - lam) ^ (n - j) * ((j + 1 : ℝ) * (1 - lam)) ≤
      (Nat.choose n (j + 1) : ℝ) * lam ^ (j + 1) * (1 - lam) ^ (n - (j + 1)) *
        ((j + 1 : ℝ) * (1 - lam)) := by
    rw [hpow1, hpow2]
    have hrew : (Nat.choose n (j + 1) : ℝ) * (lam ^ j * lam) * (1 - lam) ^ (n - (j + 1)) *
        ((j + 1 : ℝ) * (1 - lam)) =
        ((Nat.choose n (j + 1) : ℝ) * (j + 1 : ℝ)) * lam ^ j * lam * (1 - lam) ^ (n - (j + 1)) *
        (1 - lam) := by ring
    rw [hrew, hch]
    have hnn : 0 ≤ (Nat.choose n j : ℝ) * lam ^ j * (1 - lam) ^ (n - (j + 1)) * (1 - lam) := by
      have : 0 ≤ 1 - lam := by linarith
      positivity
    nlinarith
  exact le_of_mul_le_mul_right hmul_le hpos

lemma binomProb_anti_right {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n j : ℕ)
    (hj : binomMode lam n ≤ j) : binomProb lam n (j + 1) ≤ binomProb lam n j := by
  by_cases hjn : j + 1 ≤ n
  · have hjn' : j ≤ n := by omega
    unfold binomProb
    rw [if_pos hjn, if_pos hjn']
    have hch : (Nat.choose n (j + 1) : ℝ) * (j + 1 : ℝ) = (Nat.choose n j : ℝ) * (n - j : ℝ) := by
      have := Nat.choose_succ_right_eq n j
      have hc : ((Nat.choose n (j + 1) * (j + 1) : ℕ) : ℝ) = ((Nat.choose n j * (n - j) : ℕ) : ℝ) :=
        by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjn'] at hc
      simpa [Nat.cast_add, Nat.cast_one] using hc
    have hfl : (n + 1 : ℝ) * lam < (j + 1 : ℝ) := by
      have h1j : (binomMode lam n : ℝ) + 1 ≤ (j + 1 : ℝ) := by
        have : binomMode lam n + 1 ≤ j + 1 := Nat.succ_le_succ hj
        exact_mod_cast this
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) h1j
    have hrat : (n - j : ℝ) * lam ≤ (j + 1 : ℝ) * (1 - lam) := by nlinarith
    have hpow1 : lam ^ (j + 1) = lam ^ j * lam := pow_succ lam j
    have hpow2 : (1 - lam) ^ (n - j) = (1 - lam) ^ (n - (j + 1)) * (1 - lam) := by
      have : n - j = (n - (j + 1)) + 1 := by omega
      rw [this, pow_succ]
    have hpos : (0 : ℝ) < (j + 1 : ℝ) * (1 - lam) := by
      have : 0 < 1 - lam := by linarith
      positivity
    have hmul_le :
        (Nat.choose n (j + 1) : ℝ) * lam ^ (j + 1) * (1 - lam) ^ (n - (j + 1)) *
          ((j + 1 : ℝ) * (1 - lam)) ≤
        (Nat.choose n j : ℝ) * lam ^ j * (1 - lam) ^ (n - j) * ((j + 1 : ℝ) * (1 - lam)) := by
      rw [hpow1, hpow2]
      have hrew : (Nat.choose n (j + 1) : ℝ) * (lam ^ j * lam) * (1 - lam) ^ (n - (j + 1)) *
          ((j + 1 : ℝ) * (1 - lam)) =
          ((Nat.choose n (j + 1) : ℝ) * (j + 1 : ℝ)) * lam ^ j * lam * (1 - lam) ^ (n - (j + 1)) *
          (1 - lam) := by ring
      rw [hrew, hch]
      have hnn : 0 ≤ (Nat.choose n j : ℝ) * lam ^ j * (1 - lam) ^ (n - (j + 1)) * (1 - lam) := by
        have : 0 ≤ 1 - lam := by linarith
        positivity
      nlinarith
    exact le_of_mul_le_mul_right hmul_le hpos
  · rw [binomProb_eq_zero_of_gt lam (by omega)]
    exact binomProb_nonneg h0.le h1.le n j

lemma binomProb_abs_diff_sum {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), |binomProbPrev lam n j - binomProb lam n j| =
      2 * binomProb lam n (binomMode lam n) := by
  exact unimodal_abs_diff_sum (binomProb lam n) n (binomMode lam n)
    (binomMode_le h1 n)
    (binomProb_nonneg h0.le h1.le n)
    (binomProb_eq_zero_of_gt lam (Nat.lt_succ_self n))
    (binomProb_mono_left h0 h1 n)
    (binomProb_anti_right h0 h1 n)

lemma avgShift_diff_iter_norm_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ) (u : l1) :
    ‖avgShift lam ((avgShift lam)^[n] u) - (avgShift lam)^[n] u‖ ≤
      2 * lam * binomProb lam n (binomMode lam n) * ‖u‖ := by
  rw [avgShift_diff_iter_eq_sum]
  calc ‖∑ j ∈ Finset.range (n + 2),
          (lam * (binomProbPrev lam n j - binomProb lam n j)) • shift^[j] u‖
      ≤ ∑ j ∈ Finset.range (n + 2),
          ‖(lam * (binomProbPrev lam n j - binomProb lam n j)) • shift^[j] u‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (n + 2),
          lam * |binomProbPrev lam n j - binomProb lam n j| * ‖u‖ := by
        congr 1; funext j
        rw [norm_smul, shift_iter_norm, Real.norm_eq_abs, abs_mul, abs_of_pos h0]
    _ = lam * (∑ j ∈ Finset.range (n + 2), |binomProbPrev lam n j - binomProb lam n j|) * ‖u‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = 2 * lam * binomProb lam n (binomMode lam n) * ‖u‖ := by
        rw [binomProb_abs_diff_sum h0 h1 n]; ring

/-- Elementary Stirling upper bound: `binomProb lam n (binomMode lam n) → 0` as `n → ∞`. -/
lemma binomProb_mode_tendsto_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun n : ℕ => binomProb lam n (binomMode lam n)) atTop (nhds 0) := by
  set r := 1 - lam
  have hr : 0 < r := by linarith
  have hS : Tendsto Stirling.stirlingSeq atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hmode_top : Tendsto (fun n : ℕ => binomMode lam n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨Nat.ceil ((M : ℝ) / lam) + 1, fun n hn => ?_⟩
    have h1n : (M : ℝ) / lam ≤ (n : ℝ) := by
      have : Nat.ceil ((M : ℝ) / lam) ≤ n := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have h2n : (M : ℝ) ≤ (n + 1 : ℝ) * lam := by
      have := (div_le_iff₀ h0).mp h1n
      nlinarith
    exact Nat.le_floor h2n
  have hrem_top : Tendsto (fun n : ℕ => n - binomMode lam n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨Nat.ceil (((M : ℝ) + 1) / r) + 1, fun n hn => ?_⟩
    have h1n : ((M : ℝ) + 1) / r ≤ (n : ℝ) := by
      have : Nat.ceil (((M : ℝ) + 1) / r) ≤ n := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have hm_le : (binomMode lam n : ℝ) ≤ (n + 1 : ℝ) * lam :=
      Nat.floor_le (by positivity)
    have h2n : (M : ℝ) ≤ (n : ℝ) - (binomMode lam n : ℝ) := by
      have := (div_le_iff₀ hr).mp h1n
      dsimp [r] at this
      nlinarith
    have hmn : binomMode lam n ≤ n := binomMode_le h1 n
    have : (M : ℝ) ≤ ((n - binomMode lam n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmn]; exact h2n
    exact_mod_cast this
  -- Ratio of Stirling sequences converges to 1 / √π
  have hstirl_lim : Tendsto (fun n : ℕ =>
      Stirling.stirlingSeq n /
        (Stirling.stirlingSeq (binomMode lam n) * Stirling.stirlingSeq (n - binomMode lam n)))
      atTop (nhds (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi))) :=
    hS.div ((hS.comp hmode_top).mul (hS.comp hrem_top)) (mul_pos hpi_pos hpi_pos).ne'
  have hstirl_bdd : ∀ᶠ n : ℕ in atTop,
      Stirling.stirlingSeq n /
        (Stirling.stirlingSeq (binomMode lam n) * Stirling.stirlingSeq (n - binomMode lam n)) ≤ 2 := by
    have hlt : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) < 2 := by
      have h1pi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
      have hsqrt1 : 1 < Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) h1pi
      rw [div_lt_iff₀ (mul_pos hpi_pos hpi_pos)]
      nlinarith
    exact (hstirl_lim.eventually (gt_mem_nhds hlt)).mono fun n hn => hn.le
  -- Bound the mode probability by 2 / √(k * lam * r / 2) eventually
  have hupper_tendsto : Tendsto (fun n : ℕ => 2 / Real.sqrt ((n : ℝ) * lam * r / 2))
      atTop (nhds 0) := by
    have h1n : Tendsto (fun n : ℕ => (n : ℝ) * lam * r / 2) atTop atTop := by
      have hc : 0 < lam * r / 2 := by positivity
      have := tendsto_natCast_atTop_atTop (R := ℝ)
      exact (this.atTop_mul_const hc).congr fun n => by ring
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1n)
  refine squeeze_zero' (Eventually.of_forall fun n => binomProb_nonneg h0.le h1.le n _) ?_ hupper_tendsto
  have hmode_big : ∀ᶠ n : ℕ in atTop, (n : ℝ) * lam / 2 ≤ (binomMode lam n : ℝ) := by
    refine (eventually_ge_atTop (Nat.ceil (2 / lam) + 1)).mono fun n hn => ?_
    have h1n : 2 / lam ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / lam) ≤ n))
    have h2n : 2 ≤ (n : ℝ) * lam := (div_le_iff₀ h0).mp h1n
    have hfl : (n + 1 : ℝ) * lam - 1 < (binomMode lam n : ℝ) := by
      have : (n + 1 : ℝ) * lam < (binomMode lam n : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    linarith
  have hrem_big : ∀ᶠ n : ℕ in atTop, (n : ℝ) * r / 2 ≤ ((n - binomMode lam n : ℕ) : ℝ) := by
    refine (eventually_ge_atTop (Nat.ceil (2 / r) + 1)).mono fun n hn => ?_
    have h1n : 2 / r ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / r) ≤ n))
    have h2n : 2 ≤ (n : ℝ) * r := (div_le_iff₀ hr).mp h1n
    have hm_le : (binomMode lam n : ℝ) ≤ (n + 1 : ℝ) * lam :=
      Nat.floor_le (by positivity)
    rw [Nat.cast_sub (binomMode_le h1 n)]
    dsimp [r] at h2n ⊢
    nlinarith
  filter_upwards [hstirl_bdd, hmode_big, hrem_big, eventually_ge_atTop 2] with n hsb hmb hrb hn2
  set m := binomMode lam n
  have hm_le : m ≤ n := binomMode_le h1 n
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hmb
    exact_mod_cast this
  have hnm_pos : 0 < n - m := by
    have : (0 : ℝ) < ((n - m : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hrb
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hnm_rpos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast hnm_pos
  -- Express binomial coefficient in terms of Stirling.stirlingSeq
  have hstirl_eq : ∀ k : ℕ, 1 ≤ k → (k.factorial : ℝ) =
      Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
    intro k hk
    unfold Stirling.stirlingSeq
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hd : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ hd).symm
  have hchoose_eq : (Nat.choose n m : ℝ) =
      (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by
    have hmul : (Nat.choose n m : ℝ) * ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) =
        (n.factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial hm_le
      rw [mul_assoc] at this
      exact_mod_cast this
    exact eq_div_of_mul_eq (by positivity) hmul
  have hexp_eq :
      ((n : ℝ) / Real.exp 1) ^ n /
        (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) *
      (lam ^ m * r ^ (n - m)) =
      ((n : ℝ) * lam / (m : ℝ)) ^ m * ((n : ℝ) * r / ((n - m : ℕ) : ℝ)) ^ (n - m) := by
    have hsplit_n : ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ m * ((n : ℝ) / Real.exp 1) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hm_le]
    rw [hsplit_n]
    have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have h1eq : ((n : ℝ) / Real.exp 1) ^ m / ((m : ℝ) / Real.exp 1) ^ m * lam ^ m =
        ((n : ℝ) * lam / (m : ℝ)) ^ m := by
      rw [← div_pow, ← mul_pow]; congr 1; field_simp [he1, hm_rpos.ne']
    have h2eq : ((n : ℝ) / Real.exp 1) ^ (n - m) / (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m) *
        r ^ (n - m) = ((n : ℝ) * r / ((n - m : ℕ) : ℝ)) ^ (n - m) := by
      rw [← div_pow, ← mul_pow]; congr 1; field_simp [he1, hnm_rpos.ne']
    rw [← h1eq, ← h2eq]; ring
  -- Exact AM-GM / exp upper bound ≤ 1
  have hratio_le_one :
      ((n : ℝ) * lam / (m : ℝ)) ^ m * ((n : ℝ) * r / ((n - m : ℕ) : ℝ)) ^ (n - m) ≤ 1 := by
    have h1x : (n : ℝ) * lam / (m : ℝ) ≤ Real.exp ((n : ℝ) * lam / (m : ℝ) - 1) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * lam / (m : ℝ) - 1)]
    have h2x : (n : ℝ) * r / ((n - m : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * r / ((n - m : ℕ) : ℝ) - 1) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * r / ((n - m : ℕ) : ℝ) - 1)]
    calc ((n : ℝ) * lam / (m : ℝ)) ^ m * ((n : ℝ) * r / ((n - m : ℕ) : ℝ)) ^ (n - m)
        ≤ (Real.exp ((n : ℝ) * lam / (m : ℝ) - 1)) ^ m *
            (Real.exp ((n : ℝ) * r / ((n - m : ℕ) : ℝ) - 1)) ^ (n - m) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1x m)
            (pow_le_pow_left₀ (by positivity) h2x (n - m))
            (by positivity) (by positivity)
      _ = Real.exp ((m : ℝ) * ((n : ℝ) * lam / (m : ℝ) - 1) +
            ((n - m : ℕ) : ℝ) * ((n : ℝ) * r / ((n - m : ℕ) : ℝ) - 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      _ = Real.exp 0 := by
          congr 1
          have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
          field_simp [hm_rpos.ne', hnm_rpos.ne']
          rw [hcast]
          dsimp [r]; ring
      _ = 1 := Real.exp_zero
  -- Combine all three factors
  unfold binomProb
  rw [if_pos hm_le, hchoose_eq, hstirl_eq n (by omega), hstirl_eq m hm_pos, hstirl_eq (n - m) hnm_pos]
  have hrewrite :
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
        (Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m *
          (Stirling.stirlingSeq (n - m) * Real.sqrt (2 * ((n - m : ℕ) : ℝ)) *
            (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) * lam ^ m * r ^ (n - m) =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m))) *
      (Real.sqrt (2 * (n : ℝ)) /
        (Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * ((n - m : ℕ) : ℝ)))) *
      (((n : ℝ) / Real.exp 1) ^ n /
        (((m : ℝ) / Real.exp 1) ^ m * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m)) *
        (lam ^ m * r ^ (n - m))) := by ring
  rw [hrewrite, hexp_eq]
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) /
      (Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * ((n - m : ℕ) : ℝ))) ≤
      1 / Real.sqrt ((n : ℝ) * lam * r / 2) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ)),
        ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
    rw [one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : (n : ℝ) * lam / 2 * ((n : ℝ) * r / 2) ≤ (m : ℝ) * ((n - m : ℕ) : ℝ) :=
      mul_le_mul hmb hrb (by positivity) (by positivity)
    nlinarith
  have hstirl_nn : 0 ≤ Stirling.stirlingSeq n /
      (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m)) := by
    have hspos : ∀ k, 1 ≤ k → 0 < Stirling.stirlingSeq k := fun k hk => by
      unfold Stirling.stirlingSeq
      have : (0 : ℝ) < (k : ℝ) := by positivity
      positivity
    exact div_nonneg (hspos n (by omega)).le (mul_pos (hspos m hm_pos) (hspos (n - m) hnm_pos)).le
  calc (Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m))) *
        (Real.sqrt (2 * (n : ℝ)) /
          (Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * ((n - m : ℕ) : ℝ)))) *
        (((n : ℝ) * lam / (m : ℝ)) ^ m * ((n : ℝ) * r / ((n - m : ℕ) : ℝ)) ^ (n - m))
      ≤ (Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m))) *
        (Real.sqrt (2 * (n : ℝ)) /
          (Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * ((n - m : ℕ) : ℝ)))) * 1 :=
        mul_le_mul_of_nonneg_left hratio_le_one (mul_nonneg hstirl_nn (by positivity))
    _ = (Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m))) *
        (Real.sqrt (2 * (n : ℝ)) /
          (Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * ((n - m : ℕ) : ℝ)))) := mul_one _
    _ ≤ 2 * (1 / Real.sqrt ((n : ℝ) * lam * r / 2)) :=
        mul_le_mul hsb hsqrt_le (by positivity) (by norm_num)
    _ = 2 / Real.sqrt ((n : ℝ) * lam * r / 2) := by ring

/-! ### Theorem 1 (`thm:exact`): construction, exact rate, and Stirling asymptotic -/

/-- Exact map `T = A ∘ R` from Theorem 1. -/
def exactMap (x : l1) : l1 := lazyShift (retract x)

lemma lazyShift_mem_simplex {u : l1} (hu : u ∈ simplex) : lazyShift u ∈ simplex := by
  refine ⟨avgShift_nonneg (by norm_num) (by norm_num) hu.1, ?_⟩
  rw [avgShift_norm_eq_of_nonneg (by norm_num) (by norm_num) hu.1, hu.2]

lemma exactMap_iter_eq (n : ℕ) (hn : 1 ≤ n) (x : l1) :
    exactMap^[n] x = lazyShift^[n] (retract x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 k]
  induction k with
  | zero => simp [exactMap]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), exactMap]
    have hmem : lazyShift^[k + 1] (retract x) ∈ simplex := by
      have hrec : ∀ m, lazyShift^[m] (retract x) ∈ simplex := fun m => by
        induction m with
        | zero => exact retract_mem_simplex x
        | succ m ihm => rw [Function.iterate_succ_apply']; exact lazyShift_mem_simplex ihm
      exact hrec (k + 1)
    rw [retract_fix_simplex hmem, ← Function.iterate_succ_apply' lazyShift]

lemma exactMap_self {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (x : l1) :
    exactMap x ∈ unitBall γ :=
  simplex_subset_unitBall hγ (lazyShift_mem_simplex (retract_mem_simplex x))

lemma exactMap_fpf (x : l1) : exactMap x ≠ x := by
  intro hfix
  have hx : x ∈ simplex := hfix ▸ lazyShift_mem_simplex (retract_mem_simplex x)
  have hA : lazyShift x = x := by
    have := hfix; unfold exactMap at this; rwa [retract_fix_simplex hx] at this
  have hS : shift x = x := by
    ext j
    have hj := congrArg (fun v : l1 => v j) hA
    simp only [lazyShift, avgShift, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul] at hj
    linarith
  have hzero : ∀ j : ℕ, x j = 0 := by
    intro j
    induction j with
    | zero =>
      have := congrArg (fun v : l1 => v 0) hS
      simpa using this.symm
    | succ j ih =>
      have := congrArg (fun v : l1 => v (j + 1)) hS
      rw [shift_succ_apply, ih] at this
      exact this.symm
  have hx0 : x = 0 := by ext j; exact hzero j
  have : (0 : ℝ) = 1 := by simpa [hx0] using hx.2
  norm_num at this

lemma exactMap_lip {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (n : ℕ) (hn : 1 ≤ n) :
    IsGammaLipschitzOn γ (exactMap^[n]) (2 / γ 0) := by
  intro x _ y _
  rw [exactMap_iter_eq n hn x, exactMap_iter_eq n hn y, ← avgShift_iter_sub]
  calc gammaNorm γ (lazyShift^[n] (retract x - retract y))
      ≤ ‖lazyShift^[n] (retract x - retract y)‖ := gammaNorm_le_norm hγ _
    _ ≤ ‖retract x - retract y‖ := avgShift_iter_norm_le (by norm_num) (by norm_num) n _
    _ ≤ 2 * ‖x - y‖ := retractAt_lipschitz 0 x y
    _ ≤ 2 * (gammaNorm γ (x - y) / γ 0) :=
        mul_le_mul_of_nonneg_left (norm_le_gammaNorm_div hγ _) (by norm_num)
    _ = (2 / γ 0) * gammaNorm γ (x - y) := by ring

lemma binomMode_half (n : ℕ) : binomMode (1 / 2) n = (n + 1) / 2 := by
  unfold binomMode
  have heq : (n + 1 : ℝ) * (1 / 2) = ((n + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  rw [heq]
  have hle : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
    have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    have : (2 : ℝ) * ((n + 1) / 2 : ℕ) ≤ (n + 1 : ℕ) := by exact_mod_cast this
    linarith
  have hlt : ((n + 1 : ℕ) : ℝ) / 2 < (((n + 1) / 2 : ℕ) : ℝ) + 1 := by
    have : n + 1 < 2 * ((n + 1) / 2 + 1) := by omega
    have : ((n + 1 : ℕ) : ℝ) < (2 : ℝ) * (((n + 1) / 2 : ℕ) + 1) := by exact_mod_cast this
    linarith
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hle, hlt⟩

lemma choose_half_mode_eq (n : ℕ) : Nat.choose n ((n + 1) / 2) = Nat.choose n (n / 2) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · congr 1; omega
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    have := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - (k + 1) = k by omega] at this
    exact this.symm

lemma binomProb_half_eq (n j : ℕ) (hj : j ≤ n) :
    binomProb (1 / 2) n j = (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n j : ℝ) := by
  unfold binomProb
  rw [if_pos hj]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
  ring

/-- Upper bound for Theorem 1's exact displacement formula. -/
lemma exactMap_disp_le {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (n : ℕ) (hn : 1 ≤ n)
    (x : l1) :
    gammaNorm γ (exactMap^[n + 1] x - exactMap^[n] x) ≤
      (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ) := by
  rw [exactMap_iter_eq (n + 1) (by omega) x, exactMap_iter_eq n hn x,
      Function.iterate_succ_apply']
  calc gammaNorm γ (lazyShift (lazyShift^[n] (retract x)) - lazyShift^[n] (retract x))
      ≤ ‖lazyShift (lazyShift^[n] (retract x)) - lazyShift^[n] (retract x)‖ :=
        gammaNorm_le_norm hγ _
    _ ≤ 2 * (1 / 2) * binomProb (1 / 2) n (binomMode (1 / 2) n) * ‖retract x‖ :=
        avgShift_diff_iter_norm_le (by norm_num) (by norm_num) n (retract x)
    _ = (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ) := by
        rw [(retract_mem_simplex x).2, binomMode_half,
            binomProb_half_eq n ((n + 1) / 2) (by omega), choose_half_mode_eq]
        ring

/-- Lower bound at `x = e_m` for Theorem 1's exact displacement formula. -/
lemma exactMap_disp_basis_ge {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    γ m * ((2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ)) ≤
      gammaNorm γ (exactMap^[n + 1] (basis m) - exactMap^[n] (basis m)) := by
  rw [exactMap_iter_eq (n + 1) (by omega) (basis m), exactMap_iter_eq n hn (basis m),
      show retract (basis m) = basis m from retractAt_eq_self_of_nonneg_norm_one (basis_nonneg m) (basis_norm m),
      Function.iterate_succ_apply', avgShift_diff_iter_eq_sum]
  set v : l1 := ∑ j ∈ Finset.range (n + 2),
    ((1 / 2 : ℝ) * (binomProbPrev (1 / 2) n j - binomProb (1 / 2) n j)) • shift^[j] (basis m)
  have hcoord : ∀ k : ℕ, v (m + k) =
      if k < n + 2 then (1 / 2 : ℝ) * (binomProbPrev (1 / 2) n k - binomProb (1 / 2) n k) else 0 := by
    intro k
    dsimp [v]
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → l1), (∑ j ∈ s, f j) (m + k) = ∑ j ∈ s, f j (m + k) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs => rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ihs, Finset.sum_insert ha]
    rw [hsum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, shift_iter_basis, basis_apply]
    have heq_if : ∀ j, (m + k = m + j) ↔ j = k := fun j => by omega
    simp_rw [heq_if, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (n + 2)) k]
    simp [Finset.mem_range]
  have htail : tailSum v m = (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ) := by
    rw [tailSum_eq_finset_sum_of_support v m (n + 2) (fun j hj => by
      rw [hcoord j, if_neg (not_lt_of_ge hj)])]
    calc ∑ j ∈ Finset.range (n + 2), |v (m + j)|
        = ∑ j ∈ Finset.range (n + 2),
            (1 / 2 : ℝ) * |binomProbPrev (1 / 2) n j - binomProb (1 / 2) n j| := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hcoord j, if_pos (Finset.mem_range.mp hj), abs_mul, abs_of_pos (by norm_num)]
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 2),
            |binomProbPrev (1 / 2) n j - binomProb (1 / 2) n j| := (Finset.mul_sum ..).symm
      _ = (1 / 2 : ℝ) * (2 * binomProb (1 / 2) n (binomMode (1 / 2) n)) := by
          rw [binomProb_abs_diff_sum (by norm_num) (by norm_num) n]
      _ = (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ) := by
          rw [binomMode_half, binomProb_half_eq n ((n + 1) / 2) (by omega), choose_half_mode_eq]; ring
  calc γ m * ((2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ))
      = γ m * tailSum v m := by rw [htail]
    _ ≤ gammaNorm γ v := gamma_mul_tailSum_le_gammaNorm hγ v m

/-- Exact supremum equality in Theorem 1 (eq. `eq:rate`). -/
theorem exactMap_sup_eq {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (n : ℕ) (hn : 1 ≤ n) :
    (⨆ x : unitBall γ, gammaNorm γ (exactMap^[n + 1] x.1 - exactMap^[n] x.1)) =
      (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ) := by
  have hne : Nonempty (unitBall γ) := ⟨⟨basis 0, basis_mem_unitBall hγ 0⟩⟩
  set M := (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ)
  have hbdd : BddAbove (Set.range fun x : unitBall γ =>
      gammaNorm γ (exactMap^[n + 1] x.1 - exactMap^[n] x.1)) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact exactMap_disp_le hγ n hn x.1⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun x => exactMap_disp_le hγ n hn x.1
  · have hle_m : ∀ m : ℕ, γ m * M ≤
        ⨆ x : unitBall γ, gammaNorm γ (exactMap^[n + 1] x.1 - exactMap^[n] x.1) := fun m =>
      le_trans (exactMap_disp_basis_ge hγ n hn m)
        (le_ciSup hbdd ⟨basis m, basis_mem_unitBall hγ m⟩)
    have hlim : Tendsto (fun m : ℕ => γ m * M) atTop (nhds (1 * M)) :=
      hγ.tendsto_one.mul tendsto_const_nhds
    rw [one_mul] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall hle_m)

/-- Stirling asymptotic for the central binomial probability:
`2^{-n} * choose n (n / 2) / √(2 / (π n)) → 1` as `n → ∞`. -/
theorem central_binom_stirling_asymptotic :
    Tendsto (fun n : ℕ =>
      ((2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ)) / Real.sqrt (2 / (Real.pi * n)))
      atTop (nhds 1) := by
  have hS : Tendsto Stirling.stirlingSeq atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hstirl_eq : ∀ k : ℕ, 1 ≤ k → (k.factorial : ℝ) =
      Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
    intro k hk; unfold Stirling.stirlingSeq
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hd : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ hd).symm
  have heven_eq : ∀ k : ℕ, 1 ≤ k →
      ((2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) * (Nat.choose (2 * k) k : ℝ)) /
        Real.sqrt (2 / (Real.pi * (2 * k : ℕ))) =
      Real.sqrt Real.pi * Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2 := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hch : (Nat.choose (2 * k) k : ℝ) =
        ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      have h2 : 2 * k - k = k := by omega
      rw [h2, mul_assoc, ← sq] at this
      have hcast : (Nat.choose (2 * k) k : ℝ) * (k.factorial : ℝ) ^ 2 = ((2 * k).factorial : ℝ) :=
        by exact_mod_cast this
      exact eq_div_of_mul_eq (by positivity) hcast
    rw [hch, hstirl_eq (2 * k) (by omega), hstirl_eq k hk]
    have hpow2 : (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) = ((4 : ℝ) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast, pow_mul]; norm_num
    have h2k_exp : ((2 * k : ℕ) : ℝ) / Real.exp 1 = 2 * ((k : ℝ) / Real.exp 1) := by
      push_cast; ring
    have h4_eq : (2 * ((k : ℝ) / Real.exp 1)) ^ (2 * k) =
        (4 : ℝ) ^ k * (((k : ℝ) / Real.exp 1) ^ k) ^ 2 := by
      rw [mul_pow, pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num,
          mul_comm 2 k, pow_mul ((k : ℝ) / Real.exp 1) k 2]
    have hsqrt_k : Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) / (Real.sqrt (2 * (k : ℝ))) ^ 2 =
        1 / Real.sqrt (k : ℝ) := by
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
      have h1 : Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) = 2 * Real.sqrt (k : ℝ) := by
        have : 2 * ((2 * k : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (k : ℝ) := by push_cast; ring
        rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h1]
      have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      field_simp [hsk, hk_pos.ne']
      rw [Real.sq_sqrt hk_pos.le]
    have hsqrt_rhs : Real.sqrt (2 / (Real.pi * (2 * k : ℕ))) =
        1 / (Real.sqrt Real.pi * Real.sqrt (k : ℝ)) := by
      have : 2 / (Real.pi * ((2 * k : ℕ) : ℝ)) = (Real.pi * (k : ℝ))⁻¹ := by
        push_cast; field_simp [Real.pi_pos.ne', hk_pos.ne']
      rw [this, Real.sqrt_inv, Real.sqrt_mul Real.pi_pos.le, one_div]
    rw [hpow2, h2k_exp, h4_eq, hsqrt_rhs]
    have hsk_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
    have he_ne : (((k : ℝ) / Real.exp 1) ^ k) ^ 2 ≠ 0 := by positivity
    have hst_ne : Stirling.stirlingSeq k ≠ 0 := by
      unfold Stirling.stirlingSeq; positivity
    calc ((4 : ℝ) ^ k)⁻¹ *
          (Stirling.stirlingSeq (2 * k) * Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) *
            ((4 : ℝ) ^ k * (((k : ℝ) / Real.exp 1) ^ k) ^ 2) /
            (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2) /
          (1 / (Real.sqrt Real.pi * Real.sqrt (k : ℝ)))
        = Real.sqrt Real.pi * Real.sqrt (k : ℝ) *
          (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2) *
          (Real.sqrt (2 * ((2 * k : ℕ) : ℝ)) / (Real.sqrt (2 * (k : ℝ))) ^ 2) := by
          field_simp [h4_ne, he_ne, hst_ne, hpi_pos.ne', hsk_ne, hk_pos.ne']
      _ = Real.sqrt Real.pi * Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2 := by
          rw [hsqrt_k]; field_simp [hsk_ne]
  have heven_lim : Tendsto (fun k : ℕ =>
      ((2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) * (Nat.choose (2 * k) k : ℝ)) /
        Real.sqrt (2 / (Real.pi * (2 * k : ℕ)))) atTop (nhds 1) := by
    have h2k : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => by show k ≤ 2 * k; omega) tendsto_id
    have hlim : Tendsto (fun k : ℕ =>
        Real.sqrt Real.pi * Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2)
        atTop (nhds (Real.sqrt Real.pi * Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) :=
      (tendsto_const_nhds.mul (hS.comp h2k)).div (hS.pow 2) (pow_ne_zero 2 hpi_pos.ne')
    have hone : Real.sqrt Real.pi * Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 := by
      rw [← sq, div_self (pow_ne_zero 2 hpi_pos.ne')]
    rw [hone] at hlim
    exact hlim.congr' ((eventually_ge_atTop 1).mono fun k hk => (heven_eq k hk).symm)
  have hodd_lim : Tendsto (fun k : ℕ =>
      ((2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * k + 1) k : ℝ)) /
        Real.sqrt (2 / (Real.pi * (2 * k + 1 : ℕ)))) atTop (nhds 1) := by
    have hratio : ∀ k : ℕ, 1 ≤ k →
        ((2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * k + 1) k : ℝ)) /
          Real.sqrt (2 / (Real.pi * (2 * k + 1 : ℕ))) =
        (((2 * k + 1 : ℕ) : ℝ) / (2 * (k + 1 : ℕ))) *
        Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) *
        (((2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) * (Nat.choose (2 * k) k : ℝ)) /
          Real.sqrt (2 / (Real.pi * (2 * k : ℕ)))) := by
      intro k hk
      have hch : (Nat.choose (2 * k + 1) k : ℝ) =
          (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (Nat.choose (2 * k) k : ℝ) := by
        have h1 : Nat.choose (2 * k + 1) k * (k + 1) = (2 * k + 1) * Nat.choose (2 * k) k := by
          have := Nat.choose_succ_right_eq (2 * k + 1) k
          have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
            have := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
            rw [show 2 * k + 1 - (k + 1) = k by omega] at this
            exact this.symm
          rw [hsym] at this
          have hpas : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) :=
            Nat.choose_succ_succ (2 * k) k
          have h2 : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
            have := Nat.choose_succ_right_eq (2 * k) k
            simpa [show 2 * k - k = k by omega] using this
          rw [← hsym, hpas]; linarith
        have hc : (Nat.choose (2 * k + 1) k : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast h1
        rw [div_mul_eq_mul_div]
        exact eq_div_of_mul_eq (by positivity) hc
      have hpow : (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) = (1 / 2) * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by
        have : -((2 * k + 1 : ℕ) : ℤ) = -1 + -((2 * k : ℕ) : ℤ) := by omega
        rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; norm_num
      have hsq : Real.sqrt (2 / (Real.pi * ((2 * k : ℕ) : ℝ))) /
          Real.sqrt (2 / (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
        rw [← Real.sqrt_div (by positivity)]
        congr 1
        have hk0 : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
        have hk1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [Real.pi_pos.ne', hk0, hk1]
      rw [hch, hpow, ← hsq]
      have hd1 : Real.sqrt (2 / (Real.pi * ((2 * k : ℕ) : ℝ))) ≠ 0 := by positivity
      have hd2 : Real.sqrt (2 / (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) ≠ 0 := by positivity
      have hd3 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2, hd3]
    have hfac1 : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) / (2 * (k + 1 : ℕ)))
        atTop (nhds 1) := by
      have heq : (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))) =
          (fun k : ℕ => 1 - 1 / (2 * ((k : ℝ) + 1))) := by
        funext k; push_cast
        have hd : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hd]; ring
      rw [heq]
      have h0 : Tendsto (fun k : ℕ => 1 / (2 * ((k : ℝ) + 1))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
      simpa using tendsto_const_nhds.sub h0
    have hfac2 : Tendsto (fun k : ℕ => Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)))
        atTop (nhds 1) := by
      have hinner : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ))
          atTop (nhds 1) := by
        have heq : ∀ k : ℕ, 1 ≤ k →
            ((2 * k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 + 1 / (2 * (k : ℝ)) := by
          intro k hk; push_cast
          have hd : (k : ℝ) ≠ 0 := by positivity
          field_simp [hd]
        have h0 : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ))) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
        have hlim : Tendsto (fun k : ℕ => 1 + 1 / (2 * (k : ℝ))) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add h0
        exact hlim.congr' ((eventually_ge_atTop 1).mono fun k hk => (heq k hk).symm)
      have := (Real.continuous_sqrt.tendsto 1).comp hinner
      rwa [Real.sqrt_one] at this
    have hprod := (hfac1.mul hfac2).mul heven_lim
    rw [one_mul, one_mul] at hprod
    exact hprod.congr' ((eventually_ge_atTop 1).mono fun k hk => (hratio k hk).symm)
  -- Combine even and odd subsequences
  rw [Metric.tendsto_atTop] at heven_lim hodd_lim ⊢
  intro ε hε
  obtain ⟨Ke, hKe⟩ := heven_lim ε hε
  obtain ⟨Ko, hKo⟩ := hodd_lim ε hε
  refine ⟨2 * max Ke Ko + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_eq : n = 2 * k := by omega
    subst hk_eq
    have hdiv : 2 * k / 2 = k := by omega
    rw [hdiv]
    exact hKe k (by omega)
  · subst hk
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    exact hKo k (by omega)

/-- **Theorem 1 (`thm:exact`)**: For every Lin weight `γ`, there exists a fixed-point-free
self-map `T : B_γ → B_γ` with `Lip_γ(T^n) ≤ 2 / γ 0` for every `n ≥ 1`, exact displacement
`sup_{x ∈ B_γ} ‖T^{n+1} x - T^n x‖_γ = 2^{-n} * choose n (n / 2)` for every `n ≥ 1`, and
Stirling asymptotic `~ √(2 / (π n))`. -/
theorem thm_exact {γ : ℕ → ℝ} (hγ : IsLinWeight γ) :
    ∃ T : l1 → l1,
      (∀ x ∈ unitBall γ, T x ∈ unitBall γ) ∧
      (∀ x ∈ unitBall γ, T x ≠ x) ∧
      (∀ n : ℕ, 1 ≤ n → IsGammaLipschitzOn γ (T^[n]) (2 / γ 0)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (⨆ x : unitBall γ, gammaNorm γ (T^[n + 1] x.1 - T^[n] x.1)) =
          (2 : ℝ) ^ (-(n : ℤ)) * (Nat.choose n (n / 2) : ℝ)) ∧
      Tendsto (fun n : ℕ =>
        (⨆ x : unitBall γ, gammaNorm γ (T^[n + 1] x.1 - T^[n] x.1)) /
          Real.sqrt (2 / (Real.pi * n))) atTop (nhds 1) := by
  refine ⟨exactMap, fun x _ => exactMap_self hγ x, fun x _ => exactMap_fpf x,
    fun n hn => exactMap_lip hγ n hn, fun n hn => exactMap_sup_eq hγ n hn, ?_⟩
  exact central_binom_stirling_asymptotic.congr'
    ((eventually_ge_atTop 1).mono fun n hn => by dsimp only; rw [exactMap_sup_eq hγ n hn])

/-! ## Section 3: A one-step bound arbitrarily close to one (`thm:small`) -/

/-- Tail projection `(Q_N x)_j = |x_j|` for `j ≥ N` and `0` for `j < N`. -/
def tailProjFun (N : ℕ) (x : l1) (j : ℕ) : ℝ :=
  if N ≤ j then |x j| else 0

lemma tailProjFun_summable (N : ℕ) (x : l1) : Summable (fun j : ℕ => |tailProjFun N x j|) := by
  refine (l1_summable_abs x).of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
  unfold tailProjFun; split_ifs <;> [simp; simp]

def tailProj (N : ℕ) (x : l1) : l1 := mkL1 (tailProjFun N x) (tailProjFun_summable N x)

lemma tailProj_nonneg (N : ℕ) (x : l1) (j : ℕ) : 0 ≤ tailProj N x j := by
  change 0 ≤ tailProjFun N x j
  unfold tailProjFun; split_ifs <;> positivity

lemma tailProj_lt_zero (N : ℕ) (x : l1) {j : ℕ} (hj : j < N) : tailProj N x j = 0 := by
  change tailProjFun N x j = 0
  unfold tailProjFun; exact if_neg (not_le_of_gt hj)

lemma tailProj_norm_eq_tailSum (N : ℕ) (x : l1) : ‖tailProj N x‖ = tailSum x N := by
  rw [l1_norm_eq_tsum_of_nonneg (tailProj_nonneg N x), tailSum]
  have hs : Summable (fun j => tailProj N x j) := by
    simpa [abs_of_nonneg (tailProj_nonneg N x _)] using l1_summable_abs (tailProj N x)
  rw [← hs.sum_add_tsum_nat_add N]
  have hz : ∑ i ∈ Finset.range N, tailProj N x i = 0 :=
    Finset.sum_eq_zero fun i hi => tailProj_lt_zero N x (Finset.mem_range.mp hi)
  rw [hz, zero_add]
  congr 1; funext j
  change tailProjFun N x (j + N) = |x (N + j)|
  unfold tailProjFun
  rw [if_pos (Nat.le_add_left N j), add_comm j N]

lemma tailProj_lip_l1 (N : ℕ) (x y : l1) : ‖tailProj N x - tailProj N y‖ ≤ tailSum (x - y) N := by
  rw [l1_norm_eq_tsum, tailSum]
  have h1 := l1_summable_abs (tailProj N x - tailProj N y)
  rw [← h1.sum_add_tsum_nat_add N]
  have hz : ∑ i ∈ Finset.range N, |(tailProj N x - tailProj N y) i| = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [tailProj_lt_zero N x (Finset.mem_range.mp hi),
            tailProj_lt_zero N y (Finset.mem_range.mp hi)]
  rw [hz, zero_add]
  have htail := (l1_summable_abs (tailProj N x - tailProj N y)).comp_injective
    (add_left_injective N)
  refine htail.tsum_le_tsum (fun j => ?_) (tailSum_summable (x - y) N)
  change |tailProjFun N x (j + N) - tailProjFun N y (j + N)| ≤ |x (N + j) - y (N + j)|
  unfold tailProjFun
  rw [if_pos (Nat.le_add_left N j), if_pos (Nat.le_add_left N j), add_comm j N]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma tailProj_lip_gamma {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) (x y : l1) :
    ‖tailProj N x - tailProj N y‖ ≤ gammaNorm γ (x - y) / γ N :=
  le_trans (tailProj_lip_l1 N x y) (tailSum_le_gammaNorm_div hγ (x - y) N)

/-- Nonnegative tail vectors in `B_γ`: `E = {u ∈ B_γ : u ≥ 0, u_j = 0 for j < N}`. -/
def tailCone (γ : ℕ → ℝ) (N : ℕ) : Set l1 :=
  {u | u ∈ unitBall γ ∧ (∀ j, 0 ≤ u j) ∧ (∀ j < N, u j = 0)}

lemma tailProj_mem_tailCone {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {x : l1}
    (hx : x ∈ unitBall γ) : tailProj N x ∈ tailCone γ N := by
  refine ⟨?_, tailProj_nonneg N x, fun j hj => tailProj_lt_zero N x hj⟩
  change gammaNorm γ (tailProj N x) ≤ 1
  refine ciSup_le fun m => ?_
  by_cases hm : m ≤ N
  · have htail : tailSum (tailProj N x) m = tailSum x N := by
      unfold tailSum
      have hs := tailSum_summable (tailProj N x) m
      rw [← hs.sum_add_tsum_nat_add (N - m)]
      have hz : ∑ i ∈ Finset.range (N - m), |tailProj N x (m + i)| = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : m + i < N := by have := Finset.mem_range.mp hi; omega
          simp [tailProj_lt_zero N x this]
      rw [hz, zero_add]
      congr 1; funext j
      have heq : m + (j + (N - m)) = N + j := by omega
      rw [heq, abs_of_nonneg (tailProj_nonneg N x _)]
      change tailProjFun N x (N + j) = |x (N + j)|
      unfold tailProjFun; simp
    rw [htail]
    calc γ m * tailSum x N
        ≤ γ N * tailSum x N := mul_le_mul_of_nonneg_right (hγ.mono hm) (tailSum_nonneg x N)
      _ ≤ gammaNorm γ x := gamma_mul_tailSum_le_gammaNorm hγ x N
      _ ≤ 1 := hx
  · push Not at hm
    have hle : tailSum (tailProj N x) m ≤ tailSum x m := by
      unfold tailSum
      refine (tailSum_summable (tailProj N x) m).tsum_le_tsum (fun j => ?_)
        (tailSum_summable x m)
      change |tailProjFun N x (m + j)| ≤ |x (m + j)|
      unfold tailProjFun; split_ifs <;> simp
    calc γ m * tailSum (tailProj N x) m
        ≤ γ m * tailSum x m := mul_le_mul_of_nonneg_left hle (hγ.nonneg m)
      _ ≤ gammaNorm γ x := gamma_mul_tailSum_le_gammaNorm hγ x m
      _ ≤ 1 := hx

lemma tailProj_fix_tailCone {γ : ℕ → ℝ} (N : ℕ) {u : l1} (hu : u ∈ tailCone γ N) :
    tailProj N u = u := by
  ext j
  change tailProjFun N u j = u j
  unfold tailProjFun
  split_ifs with hj
  · exact abs_of_nonneg (hu.2.1 j)
  · exact (hu.2.2 j (lt_of_not_ge hj)).symm

/-- Tail map `F(u) = (1 - λ) u + λ S R_N u`. -/
def tailF (N : ℕ) (lam : ℝ) (u : l1) : l1 :=
  (1 - lam) • u + lam • shift (retractAt N u)

/-- Full map `T = F ∘ Q_N` for Theorem 2. -/
def smallMap (N : ℕ) (lam : ℝ) (x : l1) : l1 := tailF N lam (tailProj N x)

lemma shift_retractAt_mem_tailCone {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) (u : l1)
    (hu_lt : ∀ j < N, u j = 0) :
    shift (retractAt N u) ∈ tailCone γ N := by
  refine ⟨?_, shift_nonneg (retractAt_nonneg N u), ?_⟩
  · change gammaNorm γ (shift (retractAt N u)) ≤ 1
    calc gammaNorm γ (shift (retractAt N u))
        ≤ ‖shift (retractAt N u)‖ := gammaNorm_le_norm hγ _
      _ = 1 := by rw [shift_norm, retractAt_norm]
  · intro j hj
    cases j with
    | zero => simp
    | succ j =>
      simp only [shift_succ_apply, retractAt, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, absVec_apply, basis_apply]
      rw [hu_lt j (by omega), abs_zero, mul_zero, zero_add, if_neg (by omega), mul_zero]

lemma tailF_mem_tailCone {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {u : l1} (hu : u ∈ tailCone γ N) :
    tailF N lam u ∈ tailCone γ N := by
  have hs := shift_retractAt_mem_tailCone hγ N u hu.2.2
  refine ⟨?_, ?_, ?_⟩
  · change gammaNorm γ ((1 - lam) • u + lam • shift (retractAt N u)) ≤ 1
    calc gammaNorm γ ((1 - lam) • u + lam • shift (retractAt N u))
        ≤ gammaNorm γ ((1 - lam) • u) + gammaNorm γ (lam • shift (retractAt N u)) :=
          gammaNorm_add_le hγ _ _
      _ = (1 - lam) * gammaNorm γ u + lam * gammaNorm γ (shift (retractAt N u)) := by
          rw [gammaNorm_smul, gammaNorm_smul,
              abs_of_nonneg (by linarith), abs_of_nonneg h0]
      _ ≤ (1 - lam) * 1 + lam * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu.1 (by linarith))
            (mul_le_mul_of_nonneg_left hs.1 h0)
      _ = 1 := by ring
  · intro j
    simp only [tailF, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (hu.2.1 j)) (mul_nonneg h0 (hs.2.1 j))
  · intro j hj
    simp only [tailF, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hu.2.2 j hj, hs.2.2 j hj]; ring

lemma tailF_iter_mem_tailCone {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) {u : l1} (hu : u ∈ tailCone γ N) :
    (tailF N lam)^[n] u ∈ tailCone γ N := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact tailF_mem_tailCone hγ N h0 h1 ih

lemma smallMap_iter_eq {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) (hn : 1 ≤ n) {x : l1} (hx : x ∈ unitBall γ) :
    (smallMap N lam)^[n] x = (tailF N lam)^[n] (tailProj N x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 k]
  induction k with
  | zero => simp [smallMap]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), smallMap]
    have hmem : (tailF N lam)^[k + 1] (tailProj N x) ∈ tailCone γ N :=
      tailF_iter_mem_tailCone hγ N h0 h1 (k + 1) (tailProj_mem_tailCone hγ N hx)
    rw [tailProj_fix_tailCone N hmem, ← Function.iterate_succ_apply' (tailF N lam)]

lemma tailF_norm_eq (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {u : l1} (hu : ∀ j, 0 ≤ u j) : ‖tailF N lam u‖ = (1 - lam) * ‖u‖ + lam := by
  unfold tailF
  rw [l1_add_nonneg_norm
        (fun j => mul_nonneg (by linarith) (hu j))
        (fun j => mul_nonneg h0 (shift_nonneg (retractAt_nonneg N u) j)),
      norm_smul, norm_smul, shift_norm, retractAt_norm, mul_one,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]

lemma tailF_iter_norm_eq (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ)
    {u : l1} (hu : ∀ j, 0 ≤ u j) :
    ‖(tailF N lam)^[n] u‖ = 1 + (1 - lam) ^ n * (‖u‖ - 1) := by
  have hnn : ∀ k, ∀ j, 0 ≤ (tailF N lam)^[k] u j := fun k => by
    induction k with
    | zero => exact hu
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply']
      simp only [tailF, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (ih j))
        (mul_nonneg h0 (shift_nonneg (retractAt_nonneg N _) j))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', tailF_norm_eq N h0 h1 (hnn n), ih, pow_succ]
    ring

lemma smallMap_fpf {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) {x : l1} (hx : x ∈ unitBall γ) :
    smallMap N lam x ≠ x := by
  intro hfix
  have hE : x ∈ tailCone γ N :=
    hfix ▸ tailF_mem_tailCone hγ N h0.le h1.le (tailProj_mem_tailCone hγ N hx)
  have hFx : tailF N lam x = x := by
    unfold smallMap at hfix; rwa [tailProj_fix_tailCone N hE] at hfix
  have hmass : ‖x‖ = (1 - lam) * ‖x‖ + lam := by
    have := congrArg norm hFx
    rw [tailF_norm_eq N h0.le h1.le hE.2.1] at this
    exact this.symm
  have hx1 : ‖x‖ = 1 := by nlinarith
  have hRx : retractAt N x = x := retractAt_eq_self_of_nonneg_norm_one hE.2.1 hx1
  have hS : shift x = x := by
    ext j
    have hj := congrArg (fun v : l1 => v j) hFx
    simp only [tailF, hRx, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul] at hj
    nlinarith
  have hzero : ∀ j : ℕ, x j = 0 := by
    intro j
    induction j with
    | zero =>
      have := congrArg (fun v : l1 => v 0) hS
      simpa using this.symm
    | succ j ih =>
      have := congrArg (fun v : l1 => v (j + 1)) hS
      rw [shift_succ_apply, ih] at this
      exact this.symm
  have hx0 : x = 0 := by ext j; exact hzero j
  have : (0 : ℝ) = 1 := by simp [hx0] at hx1
  norm_num at this

/-- Perturbation sequence `b_n` for `s ≤ 1`: `b_n = λ ∑_{j=0}^{n-1} r^j A_λ^{n-1-j} S e_N`. -/
def tailB (N : ℕ) (lam : ℝ) : ℕ → l1
  | 0 => 0
  | n + 1 => avgShift lam (tailB N lam n) + (lam * (1 - lam) ^ n) • shift (basis N)

lemma tailB_nonneg (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) (j : ℕ) :
    0 ≤ tailB N lam n j := by
  induction n generalizing j with
  | zero => simp [tailB]
  | succ n ih =>
    simp only [tailB, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (avgShift_nonneg h0 h1 ih j)
      (mul_nonneg (mul_nonneg h0 (pow_nonneg (by linarith) n))
        (shift_nonneg (basis_nonneg N) j))

lemma tailB_norm (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) :
    ‖tailB N lam n‖ = 1 - (1 - lam) ^ n := by
  induction n with
  | zero => simp [tailB]
  | succ n ih =>
    rw [tailB, l1_add_nonneg_norm
          (avgShift_nonneg h0 h1 (tailB_nonneg N h0 h1 n))
          (fun j => mul_nonneg (mul_nonneg h0 (pow_nonneg (by linarith) n))
            (shift_nonneg (basis_nonneg N) j)),
        avgShift_norm_eq_of_nonneg h0 h1 (tailB_nonneg N h0 h1 n),
        ih, norm_smul, shift_norm, basis_norm, mul_one,
        Real.norm_of_nonneg (mul_nonneg h0 (pow_nonneg (by linarith) n)),
        pow_succ]
    ring

lemma tailF_iter_eq_le_one (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ)
    {u : l1} (hu : ∀ j, 0 ≤ u j) (hs : ‖u‖ ≤ 1) :
    (tailF N lam)^[n] u = (avgShift lam)^[n] u + (1 - ‖u‖) • tailB N lam n := by
  have hnn : ∀ k, ∀ j, 0 ≤ (tailF N lam)^[k] u j := fun k => by
    induction k with
    | zero => exact hu
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply']
      simp only [tailF, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (ih j))
        (mul_nonneg h0 (shift_nonneg (retractAt_nonneg N _) j))
  induction n with
  | zero => simp [tailB]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hnk : ‖(tailF N lam)^[n] u‖ = 1 + (1 - lam) ^ n * (‖u‖ - 1) :=
      tailF_iter_norm_eq N h0 h1 n hu
    have hle1 : ‖(tailF N lam)^[n] u‖ ≤ 1 := by
      rw [hnk]
      have : 0 ≤ (1 - lam) ^ n := pow_nonneg (by linarith) n
      nlinarith
    have hstep : tailF N lam ((tailF N lam)^[n] u) =
        avgShift lam ((tailF N lam)^[n] u) +
          (lam * (1 - lam) ^ n * (1 - ‖u‖)) • shift (basis N) := by
      set un := (tailF N lam)^[n] u
      change (1 - lam) • un + lam • shift (retractAt N un) =
        ((1 - lam) • un + lam • shift un) + (lam * (1 - lam) ^ n * (1 - ‖u‖)) • shift (basis N)
      have hRet : retractAt N un = un + (1 - ‖un‖) • basis N := by
        unfold retractAt; rw [absVec_eq_self_of_nonneg (hnn n)]; dsimp only
        rw [max_eq_left hle1, inv_one, one_smul, max_eq_right (by linarith : 0 ≤ 1 - ‖un‖)]
      rw [hRet, shift_add, shift_smul, hnk]
      ext j; simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hstep, ih, avgShift_add, avgShift_smul, ← Function.iterate_succ_apply' (avgShift lam), tailB,
        smul_add, smul_smul]
    ext j; simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Lipschitz bound `‖F^n u - F^n v‖₁ ≤ (2 - r^n) ‖u - v‖₁` for nonnegative `u, v` with masses `≤ 1`. -/
lemma tailF_iter_lip_le_one (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ)
    {u v : l1} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (hs : ‖u‖ ≤ 1) (ht : ‖v‖ ≤ 1) :
    ‖(tailF N lam)^[n] u - (tailF N lam)^[n] v‖ ≤ (2 - (1 - lam) ^ n) * ‖u - v‖ := by
  rw [tailF_iter_eq_le_one N h0 h1 n hu hs, tailF_iter_eq_le_one N h0 h1 n hv ht]
  have heq : ((avgShift lam)^[n] u + (1 - ‖u‖) • tailB N lam n) -
      ((avgShift lam)^[n] v + (1 - ‖v‖) • tailB N lam n) =
      (avgShift lam)^[n] (u - v) + (‖v‖ - ‖u‖) • tailB N lam n := by
    rw [avgShift_iter_sub]; ext j; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]
  have hr_le : 0 ≤ 1 - (1 - lam) ^ n := by
    have : (1 - lam) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  calc ‖(avgShift lam)^[n] (u - v) + (‖v‖ - ‖u‖) • tailB N lam n‖
      ≤ ‖(avgShift lam)^[n] (u - v)‖ + ‖(‖v‖ - ‖u‖) • tailB N lam n‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ + |‖v‖ - ‖u‖| * (1 - (1 - lam) ^ n) := by
        rw [norm_smul, tailB_norm N h0 h1 n, Real.norm_eq_abs]
        linarith [avgShift_iter_norm_le h0 h1 n (u - v)]
    _ = ‖u - v‖ + |‖u‖ - ‖v‖| * (1 - (1 - lam) ^ n) := by rw [abs_sub_comm]
    _ ≤ ‖u - v‖ + ‖u - v‖ * (1 - (1 - lam) ^ n) := by
        linarith [mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) hr_le]
    _ = (2 - (1 - lam) ^ n) * ‖u - v‖ := by ring

/-- Lipschitz bound `‖F^n u - F^n v‖₁ ≤ (2 - r^n) ‖u - v‖₁` for nonnegative `u, v` with `s ≥ t ≥ 1`. -/
lemma tailF_iter_lip_ge_one (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ)
    {u v : l1} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (ht : 1 ≤ ‖v‖) (hst : ‖v‖ ≤ ‖u‖) :
    ‖(tailF N lam)^[n] u - (tailF N lam)^[n] v‖ ≤ (2 - (1 - lam) ^ n) * ‖u - v‖ := by
  have hnn : ∀ w : l1, (∀ j, 0 ≤ w j) → ∀ k j, 0 ≤ (tailF N lam)^[k] w j := fun w hw k => by
    induction k with
    | zero => exact hw
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply']
      simp only [tailF, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (ih j))
        (mul_nonneg h0 (shift_nonneg (retractAt_nonneg N _) j))
  have hstep : ∀ k,
      ‖(tailF N lam)^[k + 1] u - (tailF N lam)^[k + 1] v‖ ≤
        ‖(tailF N lam)^[k] u - (tailF N lam)^[k] v‖ + lam * (1 - lam) ^ k * (‖u‖ - ‖v‖) := by
    intro k
    set uk := (tailF N lam)^[k] u
    set vk := (tailF N lam)^[k] v
    set sk := ‖uk‖
    set tk := ‖vk‖
    have hsk_eq : sk = 1 + (1 - lam) ^ k * (‖u‖ - 1) := tailF_iter_norm_eq N h0 h1 k hu
    have htk_eq : tk = 1 + (1 - lam) ^ k * (‖v‖ - 1) := tailF_iter_norm_eq N h0 h1 k hv
    have htk1 : 1 ≤ tk := by
      rw [htk_eq]
      have : 0 ≤ (1 - lam) ^ k := pow_nonneg (by linarith) k
      nlinarith
    have hst_k : tk ≤ sk := by
      rw [hsk_eq, htk_eq]
      have : 0 ≤ (1 - lam) ^ k := pow_nonneg (by linarith) k
      nlinarith
    have hsk1 : 1 ≤ sk := le_trans htk1 hst_k
    have hsk_pos : 0 < sk := by linarith
    have htk_pos : 0 < tk := by linarith
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : tailF N lam uk - tailF N lam vk =
        ((1 - lam) • (uk - vk) + (lam * sk⁻¹) • shift (uk - vk)) +
        (lam * (sk⁻¹ - tk⁻¹)) • shift vk := by
      unfold tailF retractAt
      rw [absVec_eq_self_of_nonneg (hnn u hu k), absVec_eq_self_of_nonneg (hnn v hv k)]
      dsimp only
      change (1 - lam) • uk + lam • shift ((max 1 sk)⁻¹ • uk + max 0 (1 - sk) • basis N) -
        ((1 - lam) • vk + lam • shift ((max 1 tk)⁻¹ • vk + max 0 (1 - tk) • basis N)) = _
      rw [max_eq_right hsk1, max_eq_right htk1, max_eq_left (by linarith : 1 - sk ≤ 0),
          max_eq_left (by linarith : 1 - tk ≤ 0), zero_smul, add_zero,
          add_zero, shift_smul, shift_smul, shift_sub, smul_smul, smul_smul, smul_sub]
      ext j; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    have hpart1 : ‖(1 - lam) • (uk - vk) + (lam * sk⁻¹) • shift (uk - vk)‖ ≤ ‖uk - vk‖ := by
      calc ‖(1 - lam) • (uk - vk) + (lam * sk⁻¹) • shift (uk - vk)‖
          ≤ ‖(1 - lam) • (uk - vk)‖ + ‖(lam * sk⁻¹) • shift (uk - vk)‖ := norm_add_le _ _
        _ = (1 - lam + lam * sk⁻¹) * ‖uk - vk‖ := by
            rw [norm_smul, norm_smul, shift_norm, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg (mul_nonneg h0 (inv_nonneg.mpr hsk_pos.le))]
            ring
        _ ≤ 1 * ‖uk - vk‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            have hinv : sk⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsk1
            nlinarith
        _ = ‖uk - vk‖ := one_mul _
    have hpart2 : ‖(lam * (sk⁻¹ - tk⁻¹)) • shift vk‖ ≤ lam * (1 - lam) ^ k * (‖u‖ - ‖v‖) := by
      rw [norm_smul, shift_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      have hdiff : sk⁻¹ - tk⁻¹ = -(sk - tk) / (sk * tk) := by
        field_simp [hsk_pos.ne', htk_pos.ne']; ring
      have habs : |sk⁻¹ - tk⁻¹| * tk = (sk - tk) / sk := by
        rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by linarith),
            abs_of_pos (mul_pos hsk_pos htk_pos)]
        field_simp [hsk_pos.ne', htk_pos.ne']
      rw [mul_assoc, habs]
      have hdiv : (sk - tk) / sk ≤ sk - tk := div_le_self (by linarith) hsk1
      have hdiff_eq : sk - tk = (1 - lam) ^ k * (‖u‖ - ‖v‖) := by rw [hsk_eq, htk_eq]; ring
      rw [hdiff_eq] at hdiv ⊢
      calc lam * ((1 - lam) ^ k * (‖u‖ - ‖v‖) / sk)
          ≤ lam * ((1 - lam) ^ k * (‖u‖ - ‖v‖)) :=
            mul_le_mul_of_nonneg_left hdiv h0
        _ = lam * (1 - lam) ^ k * (‖u‖ - ‖v‖) := by ring
    exact le_trans (norm_add_le _ _) (add_le_add hpart1 hpart2)
  have hsum_bound : ‖(tailF N lam)^[n] u - (tailF N lam)^[n] v‖ ≤
      ‖u - v‖ + (1 - (1 - lam) ^ n) * (‖u‖ - ‖v‖) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc ‖(tailF N lam)^[n + 1] u - (tailF N lam)^[n + 1] v‖
          ≤ ‖(tailF N lam)^[n] u - (tailF N lam)^[n] v‖ + lam * (1 - lam) ^ n * (‖u‖ - ‖v‖) :=
            hstep n
        _ ≤ (‖u - v‖ + (1 - (1 - lam) ^ n) * (‖u‖ - ‖v‖)) +
              lam * (1 - lam) ^ n * (‖u‖ - ‖v‖) := by linarith
        _ = ‖u - v‖ + (1 - (1 - lam) ^ (n + 1)) * (‖u‖ - ‖v‖) := by rw [pow_succ]; ring
  have h1rn : 0 ≤ 1 - (1 - lam) ^ n := by
    have : (1 - lam) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hst_le : ‖u‖ - ‖v‖ ≤ ‖u - v‖ :=
    le_trans (le_abs_self _) (abs_norm_sub_norm_le u v)
  calc ‖(tailF N lam)^[n] u - (tailF N lam)^[n] v‖
      ≤ ‖u - v‖ + (1 - (1 - lam) ^ n) * (‖u‖ - ‖v‖) := hsum_bound
    _ ≤ ‖u - v‖ + (1 - (1 - lam) ^ n) * ‖u - v‖ := by
        linarith [mul_le_mul_of_nonneg_left hst_le h1rn]
    _ = (2 - (1 - lam) ^ n) * ‖u - v‖ := by ring

/-- Full `(2 - r^n)`-Lipschitz bound for `F^n` on all nonnegative vectors. -/
lemma tailF_iter_lip (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ)
    {u v : l1} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) :
    ‖(tailF N lam)^[n] u - (tailF N lam)^[n] v‖ ≤ (2 - (1 - lam) ^ n) * ‖u - v‖ := by
  by_cases hs : ‖u‖ ≤ 1
  · by_cases ht : ‖v‖ ≤ 1
    · exact tailF_iter_lip_le_one N h0 h1 n hu hv hs ht
    · push Not at ht
      set α := (1 - ‖u‖) / (‖v‖ - ‖u‖)
      have hden : 0 < ‖v‖ - ‖u‖ := by linarith
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
      have hα1 : α ≤ 1 := by rw [div_le_one hden]; linarith
      set w : l1 := (1 - α) • u + α • v
      have hw_nn : ∀ j, 0 ≤ w j := fun j =>
        add_nonneg (mul_nonneg (by linarith) (hu j)) (mul_nonneg hα0 (hv j))
      have hw_norm : ‖w‖ = 1 := by
        rw [l1_add_nonneg_norm (fun j => mul_nonneg (by linarith) (hu j))
              (fun j => mul_nonneg hα0 (hv j)),
            norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα0]
        dsimp [α]; field_simp [hden.ne']; ring
      have huw : ‖u - w‖ = α * ‖u - v‖ := by
        have : u - w = α • (u - v) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, norm_smul, Real.norm_of_nonneg hα0]
      have hwv : ‖w - v‖ = (1 - α) * ‖u - v‖ := by
        have : w - v = (1 - α) • (u - v) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
      calc ‖(tailF N lam)^[n] u - (tailF N lam)^[n] v‖
          ≤ ‖(tailF N lam)^[n] u - (tailF N lam)^[n] w‖ +
            ‖(tailF N lam)^[n] w - (tailF N lam)^[n] v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (2 - (1 - lam) ^ n) * ‖u - w‖ + (2 - (1 - lam) ^ n) * ‖w - v‖ :=
            add_le_add (tailF_iter_lip_le_one N h0 h1 n hu hw_nn hs hw_norm.le)
              (by rw [norm_sub_rev ((tailF N lam)^[n] w), norm_sub_rev w]
                  exact tailF_iter_lip_ge_one N h0 h1 n hv hw_nn hw_norm.ge (by linarith))
        _ = (2 - (1 - lam) ^ n) * ‖u - v‖ := by rw [huw, hwv]; ring
  · push Not at hs
    by_cases ht : ‖v‖ ≤ 1
    · rw [norm_sub_rev ((tailF N lam)^[n] u), norm_sub_rev u]
      set α := (1 - ‖v‖) / (‖u‖ - ‖v‖)
      have hden : 0 < ‖u‖ - ‖v‖ := by linarith
      have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
      have hα1 : α ≤ 1 := by rw [div_le_one hden]; linarith
      set w : l1 := (1 - α) • v + α • u
      have hw_nn : ∀ j, 0 ≤ w j := fun j =>
        add_nonneg (mul_nonneg (by linarith) (hv j)) (mul_nonneg hα0 (hu j))
      have hw_norm : ‖w‖ = 1 := by
        rw [l1_add_nonneg_norm (fun j => mul_nonneg (by linarith) (hv j))
              (fun j => mul_nonneg hα0 (hu j)),
            norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hα0]
        dsimp [α]; field_simp [hden.ne']; ring
      have hvw : ‖v - w‖ = α * ‖v - u‖ := by
        have : v - w = α • (v - u) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, norm_smul, Real.norm_of_nonneg hα0]
      have hwu : ‖w - u‖ = (1 - α) * ‖v - u‖ := by
        have : w - u = (1 - α) • (v - u) := by ext j; simp only [w, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
      calc ‖(tailF N lam)^[n] v - (tailF N lam)^[n] u‖
          ≤ ‖(tailF N lam)^[n] v - (tailF N lam)^[n] w‖ +
            ‖(tailF N lam)^[n] w - (tailF N lam)^[n] u‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (2 - (1 - lam) ^ n) * ‖v - w‖ + (2 - (1 - lam) ^ n) * ‖w - u‖ :=
            add_le_add (tailF_iter_lip_le_one N h0 h1 n hv hw_nn ht hw_norm.le)
              (by rw [norm_sub_rev ((tailF N lam)^[n] w), norm_sub_rev w]
                  exact tailF_iter_lip_ge_one N h0 h1 n hu hw_nn hw_norm.ge (by linarith))
        _ = (2 - (1 - lam) ^ n) * ‖v - u‖ := by rw [hvw, hwu]; ring
    · push Not at ht
      by_cases hst : ‖v‖ ≤ ‖u‖
      · exact tailF_iter_lip_ge_one N h0 h1 n hu hv ht.le hst
      · rw [norm_sub_rev ((tailF N lam)^[n] u), norm_sub_rev u]
        exact tailF_iter_lip_ge_one N h0 h1 n hv hu hs.le (le_of_not_ge hst)

lemma smallMap_lip {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    IsGammaLipschitzOn γ ((smallMap N lam)^[n]) ((2 - (1 - lam) ^ n) / γ N) := by
  intro x hx y hy
  rw [smallMap_iter_eq hγ N h0 h1 n hn hx, smallMap_iter_eq hγ N h0 h1 n hn hy]
  have hr_nn : 0 ≤ 2 - (1 - lam) ^ n := by
    have : (1 - lam) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  calc gammaNorm γ ((tailF N lam)^[n] (tailProj N x) - (tailF N lam)^[n] (tailProj N y))
      ≤ ‖(tailF N lam)^[n] (tailProj N x) - (tailF N lam)^[n] (tailProj N y)‖ :=
        gammaNorm_le_norm hγ _
    _ ≤ (2 - (1 - lam) ^ n) * ‖tailProj N x - tailProj N y‖ :=
        tailF_iter_lip N h0 h1 n (tailProj_nonneg N x) (tailProj_nonneg N y)
    _ ≤ (2 - (1 - lam) ^ n) * (gammaNorm γ (x - y) / γ N) :=
        mul_le_mul_of_nonneg_left (tailProj_lip_gamma hγ N x y) hr_nn
    _ = ((2 - (1 - lam) ^ n) / γ N) * gammaNorm γ (x - y) := by ring

/-! ### Uniform asymptotic regularity for `smallMap` -/

lemma retractAt_sub_self_norm (N : ℕ) {u : l1} (hu : ∀ j, 0 ≤ u j) :
    ‖retractAt N u - u‖ = |‖u‖ - 1| := by
  by_cases hs : ‖u‖ ≤ 1
  · have heq : retractAt N u - u = (1 - ‖u‖) • basis N := by
      simp only [retractAt, absVec_eq_self_of_nonneg hu, max_eq_left hs,
        max_eq_right (by linarith : 0 ≤ 1 - ‖u‖), inv_one, one_smul]
      ext j; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, norm_smul, basis_norm, mul_one, Real.norm_eq_abs, abs_sub_comm]
  · push Not at hs
    have hspos : 0 < ‖u‖ := by linarith
    have heq : retractAt N u - u = (‖u‖⁻¹ - 1) • u := by
      unfold retractAt; rw [absVec_eq_self_of_nonneg hu]; dsimp only
      rw [max_eq_right hs.le, max_eq_left (by linarith : 1 - ‖u‖ ≤ 0), zero_smul, add_zero]
      ext j; simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, norm_smul, Real.norm_eq_abs]
    have hdiff : ‖u‖⁻¹ - 1 = -(‖u‖ - 1) / ‖u‖ := by field_simp [hspos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hspos, div_mul_cancel₀ _ hspos.ne']

lemma smallMap_sup_nonneg {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ) :
    0 ≤ ⨆ x : unitBall γ,
      gammaNorm γ ((smallMap N lam)^[n + 1] x.1 - (smallMap N lam)^[n] x.1) := by
  have hbdd_n : BddAbove (Set.range fun x : unitBall γ =>
      gammaNorm γ ((smallMap N lam)^[n + 1] x.1 - (smallMap N lam)^[n] x.1)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hmem : ∀ k, (smallMap N lam)^[k] x.1 ∈ unitBall γ := fun k => by
      induction k with
      | zero => exact x.2
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact (tailF_mem_tailCone hγ N h0 h1 (tailProj_mem_tailCone hγ N ihk)).1
    calc gammaNorm γ ((smallMap N lam)^[n + 1] x.1 - (smallMap N lam)^[n] x.1)
        = gammaNorm γ ((smallMap N lam)^[n + 1] x.1 + (-(smallMap N lam)^[n] x.1)) := by
          rw [sub_eq_add_neg]
      _ ≤ gammaNorm γ ((smallMap N lam)^[n + 1] x.1) +
          gammaNorm γ (-(smallMap N lam)^[n] x.1) := gammaNorm_add_le hγ _ _
      _ = gammaNorm γ ((smallMap N lam)^[n + 1] x.1) +
          gammaNorm γ ((smallMap N lam)^[n] x.1) := by rw [gammaNorm_neg]
      _ ≤ 1 + 1 := add_le_add (hmem (n + 1)) (hmem n)
      _ = 2 := by norm_num
  let f : unitBall γ → ℝ := fun x =>
    gammaNorm γ ((smallMap N lam)^[n + 1] x.1 - (smallMap N lam)^[n] x.1)
  have hbdd_f : BddAbove (Set.range f) := hbdd_n
  exact le_trans (gammaNorm_nonneg hγ _)
    (le_ciSup hbdd_f (⟨basis 0, basis_mem_unitBall hγ 0⟩ : unitBall γ))

lemma smallMap_uniform_asymp_reg {γ : ℕ → ℝ} (hγ : IsLinWeight γ) (N : ℕ) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun n : ℕ =>
      ⨆ x : unitBall γ,
        gammaNorm γ ((smallMap N lam)^[n + 1] x.1 - (smallMap N lam)^[n] x.1))
      atTop (nhds 0) := by
  set r := 1 - lam
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  set C_N := 1 / γ N + 1
  have hCN_pos : 0 < C_N := by have := hγ.pos N; positivity
  -- Perturbation terms `h_j u = lam • S (R_N u_j - u_j)`
  let hterm (u0 : l1) (j : ℕ) : l1 :=
    lam • shift (retractAt N ((tailF N lam)^[j] u0) - (tailF N lam)^[j] u0)
  have hnorm_hterm : ∀ {u0 : l1} (_ : ∀ k, 0 ≤ u0 k) (hsu : ‖u0‖ ≤ 1 / γ N) (j : ℕ),
      ‖hterm u0 j‖ ≤ lam * r ^ j * C_N := by
    intro u0 hu0 hsu j
    have hnn_j : ∀ k, 0 ≤ (tailF N lam)^[j] u0 k := by
      induction j with
      | zero => exact hu0
      | succ j ih =>
        intro k
        rw [Function.iterate_succ_apply']
        simp only [tailF, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (by linarith) (ih k))
          (mul_nonneg h0.le (shift_nonneg (retractAt_nonneg N _) k))
    dsimp [hterm]
    rw [norm_smul, shift_norm, Real.norm_of_nonneg h0.le,
        retractAt_sub_self_norm N hnn_j, tailF_iter_norm_eq N h0.le h1.le j hu0]
    have heq : 1 + r ^ j * (‖u0‖ - 1) - 1 = r ^ j * (‖u0‖ - 1) := by ring
    rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hr0.le j)]
    have habs : |‖u0‖ - 1| ≤ C_N := by
      calc |‖u0‖ - 1| ≤ |‖u0‖| + |1| := abs_sub _ _
        _ = ‖u0‖ + 1 := by simp [abs_of_nonneg (norm_nonneg u0)]
        _ ≤ 1 / γ N + 1 := by linarith
    calc lam * (r ^ j * |‖u0‖ - 1|)
        ≤ lam * (r ^ j * C_N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs (pow_nonneg hr0.le j)) h0.le
      _ = lam * r ^ j * C_N := by ring
  -- Duhamel expansion: `u_n = A_λ^n u_0 + ∑_{j<n} A_λ^{n-1-j} h_j`
  have hduhamel : ∀ (u0 : l1) (n : ℕ),
      (tailF N lam)^[n] u0 =
        (avgShift lam)^[n] u0 +
        ∑ j ∈ Finset.range n, (avgShift lam)^[n - 1 - j] (hterm u0 j) := by
    intro u0 n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep : tailF N lam ((tailF N lam)^[n] u0) =
          avgShift lam ((tailF N lam)^[n] u0) + hterm u0 n := by
        simp only [tailF, avgShift, hterm, shift_sub, smul_sub]
        ext k; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hstep, ih, avgShift_add, ← Function.iterate_succ_apply' (avgShift lam)]
      have hshift_sum : ∀ (s : Finset ℕ) (f : ℕ → l1),
          avgShift lam (∑ j ∈ s, f j) = ∑ j ∈ s, avgShift lam (f j) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [avgShift, shift_zero]
        | insert a s ha ihs => rw [Finset.sum_insert ha, avgShift_add, ihs, Finset.sum_insert ha]
      rw [hshift_sum, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero_apply]
      rw [add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      have heq_sub : n - j = (n - 1 - j) + 1 := by omega
      rw [heq_sub, Function.iterate_succ_apply']
  -- Pointwise uniform bound `M_bound n` over all `x ∈ B_γ`
  let M_seq (k : ℕ) : ℝ := binomProb lam k (binomMode lam k)
  let tailSup (K : ℕ) : ℝ := ⨆ k : ℕ, M_seq (K + k)
  have hM_nn : ∀ k, 0 ≤ M_seq k := fun k => binomProb_nonneg h0.le h1.le k _
  have hM_le1 : ∀ k, M_seq k ≤ 1 := fun k => by
    unfold M_seq binomProb
    split_ifs with h
    · calc (Nat.choose k (binomMode lam k) : ℝ) * lam ^ binomMode lam k *
              (1 - lam) ^ (k - binomMode lam k)
          ≤ ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℝ) * lam ^ j * (1 - lam) ^ (k - j) :=
            Finset.single_le_sum (f := fun j => (Nat.choose k j : ℝ) * lam ^ j * (1 - lam) ^ (k - j))
              (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0.le _)) (pow_nonneg (by linarith) _))
              (Finset.mem_range.mpr (by omega))
        _ = (lam + (1 - lam)) ^ k := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := by ring
    · norm_num
  have htailSup_bdd : ∀ K, BddAbove (Set.range fun k : ℕ => M_seq (K + k)) := fun K =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact hM_le1 _⟩
  have htailSup_tendsto : Tendsto tailSup atTop (nhds 0) := by
    have hM0 : Tendsto M_seq atTop (nhds 0) := binomProb_mode_tendsto_zero h0 h1
    rw [Metric.tendsto_atTop] at hM0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hM0 (ε / 2) (by linarith)
    refine ⟨K, fun n hn => ?_⟩
    have hnn : 0 ≤ tailSup n := le_trans (hM_nn n) (by simpa using le_ciSup (htailSup_bdd n) 0)
    have hle : tailSup n ≤ ε / 2 := ciSup_le fun k => by
      have := hK (n + k) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn _)] at this
      exact this.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  let bound (n : ℕ) : ℝ :=
    2 * lam * M_seq n * (1 / γ N) +
    2 * lam * C_N * tailSup (n - 1 - n / 2) +
    2 * lam * C_N * r ^ (n / 2 + 1) +
    lam * C_N * r ^ n
  have hbound_tendsto : Tendsto bound atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ => 2 * lam * M_seq n * (1 / γ N)) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul (binomProb_mode_tendsto_zero h0 h1)).mul
        tendsto_const_nhds)
    have hsub_top : Tendsto (fun n : ℕ => n - 1 - n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨2 * M + 4, fun n hn => by omega⟩
    have ht2 : Tendsto (fun n : ℕ => 2 * lam * C_N * tailSup (n - 1 - n / 2))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (htailSup_tendsto.comp hsub_top)
    have hdiv_top : Tendsto (fun n : ℕ => n / 2 + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨2 * M, fun n hn => by omega⟩
    have ht3 : Tendsto (fun n : ℕ => 2 * lam * C_N * r ^ (n / 2 + 1)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp hdiv_top)
    have ht4 : Tendsto (fun n : ℕ => lam * C_N * r ^ n) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
    simpa [bound] using ((ht1.add ht2).add ht3).add ht4
  have hpt : ∀ n : ℕ, 1 ≤ n → ∀ x : unitBall γ,
      gammaNorm γ ((smallMap N lam)^[n + 1] x.1 - (smallMap N lam)^[n] x.1) ≤ bound n := by
    intro n hn x
    rw [smallMap_iter_eq hγ N h0.le h1.le (n + 1) (by omega) x.2,
        smallMap_iter_eq hγ N h0.le h1.le n hn x.2]
    set u0 := tailProj N x.1
    have hu0_nn : ∀ k, 0 ≤ u0 k := tailProj_nonneg N x.1
    have hu0_norm : ‖u0‖ ≤ 1 / γ N := by
      rw [tailProj_norm_eq_tailSum]
      calc tailSum x.1 N ≤ gammaNorm γ x.1 / γ N := tailSum_le_gammaNorm_div hγ x.1 N
        _ ≤ 1 / γ N := div_le_div_of_nonneg_right x.2 (hγ.pos N).le
    rw [Function.iterate_succ_apply']
    have hstep_n : tailF N lam ((tailF N lam)^[n] u0) - (tailF N lam)^[n] u0 =
        (avgShift lam ((tailF N lam)^[n] u0) - (tailF N lam)^[n] u0) + hterm u0 n := by
      simp only [tailF, avgShift, hterm, shift_sub, smul_sub]
      ext k; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hstep_n, hduhamel u0 n]
    have hlin_diff : avgShift lam ((avgShift lam)^[n] u0 +
          ∑ j ∈ Finset.range n, (avgShift lam)^[n - 1 - j] (hterm u0 j)) -
        ((avgShift lam)^[n] u0 +
          ∑ j ∈ Finset.range n, (avgShift lam)^[n - 1 - j] (hterm u0 j)) =
        (avgShift lam ((avgShift lam)^[n] u0) - (avgShift lam)^[n] u0) +
        ∑ j ∈ Finset.range n,
          (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
            (avgShift lam)^[n - 1 - j] (hterm u0 j)) := by
      have hshift_sum : ∀ (s : Finset ℕ) (f : ℕ → l1),
          avgShift lam (∑ j ∈ s, f j) = ∑ j ∈ s, avgShift lam (f j) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [avgShift, shift_zero]
        | insert a s ha ihs => rw [Finset.sum_insert ha, avgShift_add, ihs, Finset.sum_insert ha]
      rw [avgShift_add, hshift_sum, Finset.sum_sub_distrib]
      ext k; simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]; ring
    rw [hlin_diff]
    have hsum_le :
        ‖∑ j ∈ Finset.range n,
            (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
              (avgShift lam)^[n - 1 - j] (hterm u0 j))‖ ≤
        2 * lam * C_N * tailSup (n - 1 - n / 2) + 2 * lam * C_N * r ^ (n / 2 + 1) := by
      calc ‖∑ j ∈ Finset.range n,
              (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
                (avgShift lam)^[n - 1 - j] (hterm u0 j))‖
          ≤ ∑ j ∈ Finset.range n,
              ‖avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
                (avgShift lam)^[n - 1 - j] (hterm u0 j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range n,
              (if j ≤ n / 2 then
                2 * lam * tailSup (n - 1 - n / 2) * (lam * r ^ j * C_N)
              else
                2 * lam * (lam * r ^ j * C_N)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjlt : j < n := Finset.mem_range.mp hj
            split_ifs with hle
            · have hk_ge : n - 1 - n / 2 ≤ n - 1 - j := by omega
              have hM_le : M_seq (n - 1 - j) ≤ tailSup (n - 1 - n / 2) := by
                have heq : n - 1 - j = (n - 1 - n / 2) + ((n - 1 - j) - (n - 1 - n / 2)) :=
                  by omega
                rw [heq]; exact le_ciSup (htailSup_bdd _) _
              calc ‖avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
                      (avgShift lam)^[n - 1 - j] (hterm u0 j)‖
                  ≤ 2 * lam * M_seq (n - 1 - j) * ‖hterm u0 j‖ :=
                    avgShift_diff_iter_norm_le h0 h1 _ _
                _ ≤ 2 * lam * tailSup (n - 1 - n / 2) * (lam * r ^ j * C_N) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by linarith))
                      (hnorm_hterm hu0_nn hu0_norm j) (norm_nonneg _)
                      (mul_nonneg (by linarith) (le_trans (hM_nn _)
                        (by simpa using le_ciSup (htailSup_bdd _) 0)))
            · calc ‖avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
                      (avgShift lam)^[n - 1 - j] (hterm u0 j)‖
                  ≤ 2 * lam * ‖(avgShift lam)^[n - 1 - j] (hterm u0 j)‖ :=
                    avgShift_sub_id_norm_le h0.le _
                _ ≤ 2 * lam * ‖hterm u0 j‖ :=
                    mul_le_mul_of_nonneg_left (avgShift_iter_norm_le h0.le h1.le _ _) (by linarith)
                _ ≤ 2 * lam * (lam * r ^ j * C_N) :=
                    mul_le_mul_of_nonneg_left (hnorm_hterm hu0_nn hu0_norm j) (by linarith)
        _ ≤ (∑ j ∈ Finset.range (n / 2 + 1),
              2 * lam * tailSup (n - 1 - n / 2) * (lam * r ^ j * C_N)) +
            (∑ j ∈ Finset.Ico (n / 2 + 1) n,
              2 * lam * (lam * r ^ j * C_N)) := by
            have hsplit : Finset.range n ⊆
                Finset.range (n / 2 + 1) ∪ Finset.Ico (n / 2 + 1) n := by
              intro j hj
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hj ⊢
              omega
            have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ico (n / 2 + 1) n) := by
              rw [Finset.disjoint_left]; intro j h1 h2
              simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
            have hsum_ite :
                ∑ j ∈ Finset.range n,
                  (if j ≤ n / 2 then
                    2 * lam * tailSup (n - 1 - n / 2) * (lam * r ^ j * C_N)
                  else 2 * lam * (lam * r ^ j * C_N)) ≤
                ∑ j ∈ Finset.range (n / 2 + 1) ∪ Finset.Ico (n / 2 + 1) n,
                  (if j ≤ n / 2 then
                    2 * lam * tailSup (n - 1 - n / 2) * (lam * r ^ j * C_N)
                  else 2 * lam * (lam * r ^ j * C_N)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsplit fun j _ _ => by
                split_ifs
                · exact mul_nonneg (mul_nonneg (by linarith)
                    (le_trans (hM_nn _) (by simpa using le_ciSup (htailSup_bdd _) 0)))
                    (mul_nonneg (mul_nonneg h0.le (pow_nonneg hr0.le j)) hCN_pos.le)
                · exact mul_nonneg (by linarith)
                    (mul_nonneg (mul_nonneg h0.le (pow_nonneg hr0.le j)) hCN_pos.le)
            refine le_trans hsum_ite ?_
            rw [Finset.sum_union hdisj]
            refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j hj => ?_)
            · rw [if_pos (by have := Finset.mem_range.mp hj; omega)]
            · rw [if_neg (by have := (Finset.mem_Ico.mp hj).1; omega)]
        _ ≤ 2 * lam * C_N * tailSup (n - 1 - n / 2) + 2 * lam * C_N * r ^ (n / 2 + 1) := by
            have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range K, lam * r ^ j ≤ 1 := fun K => by
              induction K with
              | zero => simp
              | succ K ih =>
                rw [Finset.sum_range_succ]
                have hsum_eq : ∑ j ∈ Finset.range K, lam * r ^ j = 1 - r ^ K := by
                  clear ih
                  induction K with
                  | zero => simp
                  | succ K ihK => rw [Finset.sum_range_succ, ihK, pow_succ]; dsimp [r]; ring
                rw [hsum_eq]
                have : 1 - r ^ K + lam * r ^ K = 1 - r ^ (K + 1) := by rw [pow_succ]; dsimp [r]; ring
                rw [this]
                have : 0 ≤ r ^ (K + 1) := pow_nonneg hr0.le _
                linarith
            have hgeom_tail : ∀ a b : ℕ, ∑ j ∈ Finset.Ico a b, lam * r ^ j ≤ r ^ a := by
              intro a b
              by_cases hab : a ≤ b
              · have heq : ∑ j ∈ Finset.Ico a b, lam * r ^ j =
                    r ^ a * ∑ j ∈ Finset.range (b - a), lam * r ^ j := by
                  rw [Finset.mul_sum]
                  have : Finset.Ico a b = (Finset.range (b - a)).map ⟨(a + ·), add_right_injective a⟩ := by
                    ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
                      Function.Embedding.coeFn_mk]
                    constructor
                    · intro ⟨h1, h2⟩; exact ⟨j - a, by omega, by omega⟩
                    · rintro ⟨k, hk, rfl⟩; omega
                  rw [this, Finset.sum_map]
                  refine Finset.sum_congr rfl fun j _ => by simp [pow_add]; ring
                rw [heq]
                exact le_trans (mul_le_mul_of_nonneg_left (hgeom _) (pow_nonneg hr0.le a))
                  (by rw [mul_one])
              · simp [Finset.Ico_eq_empty_of_le (le_of_not_ge hab), pow_nonneg hr0.le a]
            refine add_le_add ?_ ?_
            · have heq : ∑ j ∈ Finset.range (n / 2 + 1),
                    2 * lam * tailSup (n - 1 - n / 2) * (lam * r ^ j * C_N) =
                  (2 * lam * C_N * tailSup (n - 1 - n / 2)) *
                    ∑ j ∈ Finset.range (n / 2 + 1), lam * r ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              rw [heq]
              have hc : 0 ≤ 2 * lam * C_N * tailSup (n - 1 - n / 2) :=
                mul_nonneg (mul_nonneg (by linarith) hCN_pos.le)
                  (le_trans (hM_nn _) (by simpa using le_ciSup (htailSup_bdd _) 0))
              exact le_trans (mul_le_mul_of_nonneg_left (hgeom _) hc) (by rw [mul_one])
            · have heq : ∑ j ∈ Finset.Ico (n / 2 + 1) n, 2 * lam * (lam * r ^ j * C_N) =
                  (2 * lam * C_N) * ∑ j ∈ Finset.Ico (n / 2 + 1) n, lam * r ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_left (hgeom_tail _ _) (mul_nonneg (by linarith) hCN_pos.le)
    calc gammaNorm γ (((avgShift lam ((avgShift lam)^[n] u0) - (avgShift lam)^[n] u0) +
            ∑ j ∈ Finset.range n,
              (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
                (avgShift lam)^[n - 1 - j] (hterm u0 j))) + hterm u0 n)
        ≤ ‖((avgShift lam ((avgShift lam)^[n] u0) - (avgShift lam)^[n] u0) +
            ∑ j ∈ Finset.range n,
              (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
                (avgShift lam)^[n - 1 - j] (hterm u0 j))) + hterm u0 n‖ :=
          gammaNorm_le_norm hγ _
      _ ≤ ‖avgShift lam ((avgShift lam)^[n] u0) - (avgShift lam)^[n] u0‖ +
          ‖∑ j ∈ Finset.range n,
            (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) -
              (avgShift lam)^[n - 1 - j] (hterm u0 j))‖ + ‖hterm u0 n‖ := by
          linarith [norm_add_le ((avgShift lam ((avgShift lam)^[n] u0) - (avgShift lam)^[n] u0) + ∑ j ∈ Finset.range n, (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) - (avgShift lam)^[n - 1 - j] (hterm u0 j))) (hterm u0 n), norm_add_le (avgShift lam ((avgShift lam)^[n] u0) - (avgShift lam)^[n] u0) (∑ j ∈ Finset.range n, (avgShift lam ((avgShift lam)^[n - 1 - j] (hterm u0 j)) - (avgShift lam)^[n - 1 - j] (hterm u0 j)))]
      _ ≤ (2 * lam * M_seq n * (1 / γ N)) +
          (2 * lam * C_N * tailSup (n - 1 - n / 2) + 2 * lam * C_N * r ^ (n / 2 + 1)) +
          (lam * r ^ n * C_N) := by
          refine add_le_add (add_le_add ?_ hsum_le) (hnorm_hterm hu0_nn hu0_norm n)
          exact le_trans (avgShift_diff_iter_norm_le h0 h1 n u0)
            (mul_le_mul_of_nonneg_left hu0_norm (mul_nonneg (by linarith) (hM_nn n)))
      _ = bound n := by dsimp [bound]; ring
  have hne : Nonempty (unitBall γ) := ⟨⟨basis 0, basis_mem_unitBall hγ 0⟩⟩
  exact squeeze_zero' (Eventually.of_forall (smallMap_sup_nonneg hγ N h0.le h1.le))
    ((eventually_ge_atTop 1).mono fun n hn => ciSup_le (hpt n hn)) hbound_tendsto

/-- **Theorem 2 (`thm:small`)**: For every `ε > 0`, there exists a fixed-point-free,
uniformly asymptotically regular self-map `T` of `B_γ` with `Lip_γ(T) ≤ 1 + ε` and
`Lip_γ(T^n) ≤ 2 + ε` for every `n ≥ 1`. -/
theorem thm_small {γ : ℕ → ℝ} (hγ : IsLinWeight γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : l1 → l1,
      (∀ x ∈ unitBall γ, T x ∈ unitBall γ) ∧
      (∀ x ∈ unitBall γ, T x ≠ x) ∧
      IsGammaLipschitzOn γ T (1 + ε) ∧
      (∀ n : ℕ, 1 ≤ n → IsGammaLipschitzOn γ (T^[n]) (2 + ε)) ∧
      Tendsto (fun n : ℕ =>
        ⨆ x : unitBall γ, gammaNorm γ (T^[n + 1] x.1 - T^[n] x.1)) atTop (nhds 0) := by
  -- Choose N with 1 / γ N < 1 + ε and 2 / γ N ≤ 2 + ε
  have hinv_lim : Tendsto (fun m : ℕ => (γ m)⁻¹) atTop (nhds 1) := by
    simpa using hγ.tendsto_one.inv₀ (by norm_num)
  have hN1 : ∀ᶠ m : ℕ in atTop, 1 / γ m < 1 + ε :=
    (hinv_lim.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))).mono fun m hm => by
      simpa [one_div] using hm
  have hN2 : ∀ᶠ m : ℕ in atTop, 2 / γ m ≤ 2 + ε :=
    (hinv_lim.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 2))).mono fun m hm => by
      have : 2 * (γ m)⁻¹ < 2 * (1 + ε / 2) := by linarith
      rw [div_eq_mul_inv]; linarith
  obtain ⟨N, h1N, h2N⟩ := (hN1.and hN2).exists
  -- Choose 0 < lam < 1 with (1 + lam) / γ N ≤ 1 + ε
  set lam : ℝ := min (1 / 2) ((1 + ε) * γ N - 1)
  have hpos_rhs : 0 < (1 + ε) * γ N - 1 := by
    have := (div_lt_iff₀ (hγ.pos N)).mp h1N
    linarith
  have hlam0 : 0 < lam := lt_min (by norm_num) hpos_rhs
  have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_bound : (1 + lam) / γ N ≤ 1 + ε := by
    rw [div_le_iff₀ (hγ.pos N)]
    have hle : lam ≤ (1 + ε) * γ N - 1 := min_le_right _ _
    linarith
  refine ⟨smallMap N lam, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (tailF_mem_tailCone hγ N hlam0.le hlam1.le (tailProj_mem_tailCone hγ N hx)).1
  · intro x hx
    exact smallMap_fpf hγ N hlam0 hlam1 hx
  · have hlip1 := smallMap_lip hγ N hlam0.le hlam1.le 1 le_rfl
    intro x hx y hy
    have h := hlip1 x hx y hy
    have hpow : 2 - (1 - lam) ^ 1 = 1 + lam := by ring
    rw [hpow] at h
    exact le_trans h (mul_le_mul_of_nonneg_right hlam_bound (gammaNorm_nonneg hγ _))
  · intro n hn x hx y hy
    have h := smallMap_lip hγ N hlam0.le hlam1.le n hn x hx y hy
    have hr_nn : 0 ≤ (1 - lam) ^ n := pow_nonneg (by linarith) n
    have hbound : (2 - (1 - lam) ^ n) / γ N ≤ 2 + ε :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (hγ.pos N).le) h2N
    exact le_trans h (mul_le_mul_of_nonneg_right hbound (gammaNorm_nonneg hγ _))
  · exact smallMap_uniform_asymp_reg hγ N hlam0 hlam1

end LinRenormingQ4

/-! ## Section 4: Axiom Audit -/

#print axioms LinRenormingQ4.linGamma_isLinWeight
#print axioms LinRenormingQ4.gammaNorm_nonneg
#print axioms LinRenormingQ4.gammaNorm_eq_zero_iff
#print axioms LinRenormingQ4.gammaNorm_smul
#print axioms LinRenormingQ4.gammaNorm_add_le
#print axioms LinRenormingQ4.gamma_zero_mul_norm_le_gammaNorm
#print axioms LinRenormingQ4.gammaNorm_le_norm
#print axioms LinRenormingQ4.thm_exact
#print axioms LinRenormingQ4.thm_small
