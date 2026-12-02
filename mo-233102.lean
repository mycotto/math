import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# A counterexample to a uniform product inequality for Kolmogorov widths
Ma Yicen (@mycotto). Formalization produced with GPT-6.2 Astra and independently verified.
Paper: https://doi.org/10.5281/zenodo.24740568
Problem: https://mathoverflow.net/questions/233102
The width definition and target follow ssepic's statement proposal, PR #135907.
This self-contained file is the real counterexample using a quarter-turn; it is not an official platform acceptance.

Reproduction: Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
In a Mathlib project pinned to that commit, run `lake env lean mo-233102.lean`.
The last command checks the axioms of the complete refutation.
-/

/-! Width and proposition from ssepic, PR 135907, git blob 6cba6082882c78d490171c0b1259770b37ff4e53. -/

namespace OMA.S_mo_233102

open Pointwise Metric

/-- The `n`-th Kolmogorov width of a bounded operator `T : X → Y`. -/
noncomputable def kolmogorovWidth {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (n : ℕ) (T : X →L[𝕜] Y) :
    ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ ∃ L : Submodule 𝕜 Y, Module.rank 𝕜 L ≤ n ∧
    T '' closedBall (0 : X) 1 ⊆ (δ : 𝕜) • closedBall (0 : Y) 1 + (L : Set Y)}

def UniversalLowerBound : Prop :=
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 X Y : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) (n : ℕ),
        c * kolmogorovWidth n T ≤ kolmogorovWidth (2 * n) (T.prodMap T)

end OMA.S_mo_233102

/-! MO233102.Frame -/
namespace MO233102

open Module Submodule
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a skew rotation, every real subspace of dimension at least `2*k` contains
an orthonormal `k`-frame perpendicular to its rotated frame. -/
theorem exists_isotropic_frame (J : E → E)
    (skew : ∀ u v : E, inner ℝ u (J v) = - inner ℝ (J u) v)
    (k : ℕ) (N : Submodule ℝ E) (dimN : 2*k ≤ finrank ℝ N) :
    ∃ h : Fin k → E, Orthonormal ℝ h ∧ (∀ i, h i ∈ N) ∧
      ∀ i j, inner ℝ (h i) (J (h j)) = 0 := by
  classical
  induction k generalizing N with
  | zero =>
    exact ⟨Fin.elim0, Orthonormal.of_isEmpty _, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i)⟩
  | succ k ih =>
    have hpos : 0 < finrank ℝ N := by omega
    have : Nontrivial N := Module.finrank_pos_iff.mp hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : N)
    let x : E := ‖v‖⁻¹ • (v : E)
    have hxN : x ∈ N := N.smul_mem _ v.property
    have hxn : ‖x‖ = 1 := by
      have hv' : (v : E) ≠ 0 := fun he => hv (Subtype.ext he)
      simp [x, norm_smul, hv']
    let S : Submodule ℝ E := (ℝ ∙ x) ⊔ (ℝ ∙ J x)
    have h1 (u : E) : finrank ℝ (ℝ ∙ u) ≤ 1 := (finrank_span_le_card {u}).trans (by simp)
    have hS : finrank ℝ S ≤ 2 :=
      (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add (h1 x) (h1 (J x)))
    have hdim : 2*k ≤ finrank ℝ (N ⊓ Sᗮ : Submodule ℝ E) := by
      have ha := S.finrank_add_finrank_orthogonal
      have hb := N.finrank_sup_add_finrank_inf_eq Sᗮ
      have hc := (N ⊔ Sᗮ : Submodule ℝ E).finrank_le
      omega
    obtain ⟨h, hon, hmem, hsk⟩ := ih (N ⊓ Sᗮ) hdim
    have hox (i) : inner ℝ x (h i) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (K := S)
        (show x ∈ S from (le_sup_left : (ℝ ∙ x) ≤ S) (mem_span_singleton_self x)) (hmem i).2
    have hoj (i) : inner ℝ (J x) (h i) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (K := S)
        (show J x ∈ S from (le_sup_right : (ℝ ∙ J x) ≤ S) (mem_span_singleton_self (J x))) (hmem i).2
    refine ⟨Matrix.vecCons x h, orthonormal_vecCons_iff.mpr ⟨hxn, hox, hon⟩,
      Fin.forall_fin_succ.mpr ⟨hxN, fun i => (hmem i).1⟩, ?_⟩
    intro i j
    refine Fin.cases (motive := fun i => inner ℝ (Matrix.vecCons x h i) (J (Matrix.vecCons x h j)) = 0)
      ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · change inner ℝ x (J x) = 0
        have hs := skew x x
        linarith [real_inner_comm x (J x)]
      · change inner ℝ x (J (h j)) = 0
        rw [skew, hoj, neg_zero]
    · refine Fin.cases ?_ (fun j => hsk i j) j
      change inner ℝ (h i) (J x) = 0
      rw [real_inner_comm, hoj]

end MO233102

/-! MO233102.Rotation -/
namespace MO233102

open Module
open scoped ComplexConjugate

/-- The real Euclidean model of dimension four times the frame length. -/
abbrev RotationSpace (k : ℕ) := EuclideanSpace ℂ (Fin (2*k))

section
variable {k : ℕ}
noncomputable scoped instance (priority := high) : InnerProductSpace ℝ (RotationSpace k) :=
  InnerProductSpace.complexToReal

noncomputable def quarterTurn (k : ℕ) : RotationSpace k →ₗ[ℝ] RotationSpace k :=
  Complex.I • (LinearMap.id : RotationSpace k →ₗ[ℝ] RotationSpace k)

theorem quarterTurn_square (x : RotationSpace k) : quarterTurn k (quarterTurn k x) = -x := by
  change Complex.I • Complex.I • x = -x
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

theorem quarterTurn_norm (x : RotationSpace k) : ‖quarterTurn k x‖ = ‖x‖ := by
  change ‖Complex.I • x‖ = ‖x‖
  simp [norm_smul]

theorem quarterTurn_skew (x y : RotationSpace k) :
    inner ℝ x (quarterTurn k y) = -inner ℝ (quarterTurn k x) y := by
  change (inner ℂ x (Complex.I • y)).re = -(inner ℂ (Complex.I • x) y).re
  simp [inner_smul_left, inner_smul_right, Complex.mul_re]

theorem quarterTurn_inner (x y : RotationSpace k) :
    inner ℝ (quarterTurn k x) (quarterTurn k y) = inner ℝ x y := by
  rw [← neg_inj, ← quarterTurn_skew, quarterTurn_square, inner_neg_right]

theorem quarterTurn_frame {ι : Type} (h : ι → RotationSpace k) (hh : Orthonormal ℝ h) :
    Orthonormal ℝ (fun i => quarterTurn k (h i)) :=
  ⟨fun i => (quarterTurn_norm _).trans (hh.norm_eq_one i),
   fun _ _ hij => (quarterTurn_inner _ _).trans (hh.inner_eq_zero hij)⟩

theorem rotationSpace_finrank (k : ℕ) : finrank ℝ (RotationSpace k) = 4*k := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
    finrank_euclideanSpace]
  simp
  omega

end
end MO233102

/-! MO233102.GaussianFrame -/
namespace MO233102

open ProbabilityTheory MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι]

theorem gaussian_frame_independent (h : ι → E) (ho : Orthonormal ℝ h) :
    iIndepFun (fun i g => inner ℝ (h i) g) (stdGaussian E) := by
  let p : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi (fun i => innerSL ℝ (h i))
  have hg : HasGaussianLaw (fun g i => inner ℝ (h i) g) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map_fun p
  apply hg.iIndepFun_of_covariance_eq_zero
  intro i j hij
  rw [← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := stdGaussian E)),
    covarianceBilin_stdGaussian]
  exact ho.inner_eq_zero hij

theorem gaussian_coordinate_law (u : E) (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun x => inner ℝ u x) = gaussianReal 0 1 := by
  let f : StrongDual ℝ E := innerSL ℝ u
  have hg : HasGaussianLaw (fun x => f x) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map_fun f
  change (stdGaussian E).map (fun x => f x) = _
  rw [hg.map_eq_gaussianReal]
  have hm : ∫ x, f x ∂(stdGaussian E) = 0 := integral_strongDual_stdGaussian f
  have hv : Var[f; stdGaussian E] = 1 := by
    rw [variance_dual_stdGaussian]
    simp [f, hu]
  simp [hm, hv]

/-- The complete coordinate law, not only pairwise independence. -/
theorem gaussian_frame_law (h : ι → E) (ho : Orthonormal ℝ h) :
    (stdGaussian E).map (fun g i => inner ℝ (h i) g) =
      Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  have hi := gaussian_frame_independent h ho
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => by fun_prop)).mp hi]
  simp_rw [gaussian_coordinate_law _ (ho.norm_eq_one _)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
/-- The ordinary and rotated coordinates can be treated as two blocks in one orthonormal frame. -/
theorem two_frame_orthonormal (h w : ι → E) (hh : Orthonormal ℝ h)
    (hw : Orthonormal ℝ w) (hc : ∀ i j, inner ℝ (h i) (w j) = 0) :
    Orthonormal ℝ (Sum.elim h w) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro (i|i)
    · exact hh.norm_eq_one i
    · exact hw.norm_eq_one i
  · rintro (i|i) (j|j) hij
    · exact hh.inner_eq_zero (fun he => hij (congrArg Sum.inl he))
    · exact hc i j
    · rw [real_inner_comm]
      exact hc j i
    · exact hw.inner_eq_zero (fun he => hij (congrArg Sum.inr he))

theorem gaussian_two_frame_law (h w : ι → E) (hh : Orthonormal ℝ h)
    (hw : Orthonormal ℝ w) (hc : ∀ i j, inner ℝ (h i) (w j) = 0) :
    (stdGaussian E).map (fun g i => inner ℝ (Sum.elim h w i) g) =
      Measure.pi (fun _ : ι ⊕ ι => gaussianReal 0 1) :=
  gaussian_frame_law _ (two_frame_orthonormal h w hh hw hc)

end MO233102

/-! MO233102.Batch -/
namespace MO233102

open ProbabilityTheory MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable abbrev standardRows (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The entire two arrays are independent, with independent standard Gaussian entries
inside each array. This makes further conditioning unnecessary. -/
theorem sample_two_frame_law (h w : ι → E) (hh : Orthonormal ℝ h)
    (hw : Orthonormal ℝ w) (hc : ∀ i j, inner ℝ (h i) (w j) = 0) :
    MeasurePreserving (fun (g : κ → E) =>
      ((fun j i => inner ℝ (h i) (g j)), (fun j i => inner ℝ (w i) (g j))))
      (Measure.pi fun _ : κ => stdGaussian E)
      ((Measure.pi fun _ : κ => standardRows ι).prod (Measure.pi fun _ : κ => standardRows ι)) := by
  let cols (x : E) : ι ⊕ ι → ℝ := fun i => inner ℝ (Sum.elim h w i) x
  have hcols : MeasurePreserving cols (stdGaussian E) (standardRows (ι ⊕ ι)) :=
    ⟨by dsimp [cols]; fun_prop, gaussian_two_frame_law h w hh hw hc⟩
  have hpair := (measurePreserving_sumPiEquivProdPi
    (X := fun _ : ι ⊕ ι => ℝ) (fun _ => gaussianReal 0 1)).comp hcols
  have hbatch := measurePreserving_pi (fun _ : κ => stdGaussian E)
    (fun _ => (standardRows ι).prod (standardRows ι)) (fun _ => hpair)
  exact (measurePreserving_arrowProdEquivProdArrow (ι → ℝ) (ι → ℝ) κ
    (fun _ => standardRows ι) (fun _ => standardRows ι)).comp hbatch

/-- A fixed finite net centre only fails if all sample columns lie in the same
bad set determined by the first array. The failure probability decays as a power. -/
theorem all_columns_bound {A W : Type} [MeasurableSpace A] [MeasurableSpace W]
    (μ : Measure A) (ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set (A × (κ → W))) (hs : MeasurableSet s)
    (bad : A → Set W) (p : ENNReal)
    (hf : ∀ a, Measure.pi (fun _ : κ => ν) (Prod.mk a ⁻¹' s) ≤
      Measure.pi (fun _ : κ => ν) (univ.pi (fun _ => bad a)))
    (hb : ∀ a, ν (bad a) ≤ p) :
    (μ.prod (Measure.pi fun _ : κ => ν)) s ≤ p ^ Fintype.card κ := by
  rw [Measure.prod_apply hs]
  calc
    _ ≤ ∫⁻ _ : A, p ^ Fintype.card κ ∂μ := by
      apply lintegral_mono
      intro a
      refine (hf a).trans ?_
      rw [Measure.pi_pi]
      simpa using Finset.prod_le_prod' (s := Finset.univ)
        (f := fun _ : κ => ν (bad a)) (g := fun _ => p) (fun _ _ => hb a)
    _ = _ := by simp

end MO233102

/-! MO233102.Probability -/
namespace MO233102
open ProbabilityTheory MeasureTheory Set
open scoped Real

theorem gaussian_small_interval :
    (gaussianReal 0 1).real (Icc (-(1/16:ℝ)) (1/16)) ≤ 1/8 := by
  let s := Icc (-(1/16:ℝ)) (1/16)
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hden : 1 ≤ Real.sqrt (2 * Real.pi) := (Real.one_le_sqrt).mpr hπ
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ hden) (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have hm : volume.real s = 1/8 := by rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) s volume := integrableOn_const (by simp [s])
  have hh := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hi
    (show MeasurableSet s from measurableSet_Icc) (fun x _ => hpdf x)
  rw [setIntegral_const, smul_eq_mul, mul_one, hm] at hh
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
  exact (ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
    (fun x _ => gaussianPDFReal_nonneg _ _ x))).le.trans hh

theorem gaussian_two_tails (q : ℝ) :
    (gaussianReal 0 1).real {x | q ≤ |x|} ≤ 2 * Real.exp (1/2-q) := by
  let μ := gaussianReal 0 1
  have hu := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) q (show (0:ℝ) ≤ 1 by norm_num)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  have hl := measure_le_le_exp_mul_mgf (μ := μ) (X := id) (-q) (show (-1:ℝ) ≤ 0 by norm_num)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1))
  have he : {x : ℝ | q ≤ |x|} = {x | q ≤ id x} ∪ {x | id x ≤ -q} := by
    ext x; simp only [mem_ofPred_eq, mem_union, id_eq, le_abs']; tauto
  rw [he]
  refine (measureReal_union_le _ _).trans ?_
  change μ.real _ + μ.real _ ≤ _
  rw [mgf_id_gaussianReal (μ := 0) (v := 1)] at hu hl
  norm_num [← Real.exp_add] at hu hl
  rw [show 1/2-q = -q+1/2 by ring]
  simp only [id_eq] at *
  linarith

variable {ι : Type} [Fintype ι]
/-- A quarter-probability small-energy estimate. The proof bounds the expected
number of coordinates lying in a fixed short interval. -/
theorem row_small_energy (hk : 0 < Fintype.card ι) :
    (standardRows ι).real {x | ∑ i, (x i)^2 ≤ (Fintype.card ι : ℝ)/512} ≤ 1/4 := by
  classical
  let μ := standardRows ι
  let s := Icc (-(1/16:ℝ)) (1/16)
  let event (i : ι) : Set (ι → ℝ) := (fun x => x i) ⁻¹' s
  have hmeas (i : ι) : MeasurableSet (event i) := measurableSet_Icc.preimage (measurable_pi_apply i)
  let c (i : ι) := (event i).indicator (1 : (ι → ℝ) → ℝ)
  have hc (i) : Integrable (c i) μ := (integrable_const 1).indicator (hmeas i)
  have hcmean (i) : ∫ x, c i x ∂μ ≤ 1/8 := by
    rw [show (∫ x, c i x ∂μ) = μ.real (event i) from integral_indicator_one (hmeas i)]
    exact ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).measureReal_preimage
      measurableSet_Icc.nullMeasurableSet).le.trans gaussian_small_interval
  let f (x : ι → ℝ) := ∑ i, c i x
  have fn (x) : 0 ≤ f x := Finset.sum_nonneg fun i _ => by
    dsimp [c]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hint : Integrable f μ := integrable_finsetSum _ fun i _ => hc i
  have hj := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fn) hint ((Fintype.card ι : ℝ)/2)
  have hmean : ∫ x, f x ∂μ ≤ (Fintype.card ι : ℝ)/8 := by
    dsimp [f]; rw [integral_finsetSum _ fun i _ => hc i]
    exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcmean i)).trans_eq (by simp; ring)
  have incl : {x : ι → ℝ | ∑ i, (x i)^2 ≤ (Fintype.card ι : ℝ)/512} ⊆
      {x | (Fintype.card ι : ℝ)/2 ≤ f x} := by
    intro x hx
    have point (i : ι) : 1 ≤ c i x + 256*(x i)^2 := by
      by_cases hh : x ∈ event i
      · simp [c, hh, sq_nonneg]
      · have ha : x i < -(1/16:ℝ) ∨ (1/16:ℝ) < x i :=
          not_and_or.mp hh |>.imp lt_of_not_ge lt_of_not_ge
        rw [show c i x = 0 from indicator_of_notMem hh _]
        have hab : (1/16:ℝ) ≤ |x i| := by rw [le_abs']; rcases ha with ha|ha <;> first | exact Or.inl ha.le | exact Or.inr (by linarith)
        nlinarith [sq_abs (x i), mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/16) hab]
    have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
      ← Finset.mul_sum] at total
    dsimp [mem_ofPred_eq] at hx ⊢
    dsimp [f]; linarith
  have hle := (measureReal_mono (μ := μ) incl)
  have hpos : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr hk
  change μ.real _ ≤ _
  by_contra! h
  nlinarith [mul_pos hpos (sub_pos.mpr (h.trans_le hle)), hj.trans hmean]

end MO233102

/-! MO233102.Width -/
namespace MO233102

open OMA.S_mo_233102 Metric
open scoped Pointwise

section RealWidths

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Error at most `r` when approximating the unit ball image by a particular linear space. -/
def Covers (T : X →L[ℝ] Y) (L : Submodule ℝ Y) (r : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ 1 → ∃ y ∈ L, ‖T x - y‖ ≤ r

theorem image_subset_iff_covers (T : X →L[ℝ] Y) (L : Submodule ℝ Y)
    {r : ℝ} (hr : 0 < r) :
    (T '' closedBall 0 1 ⊆ r • closedBall 0 1 + (L : Set Y)) ↔ Covers T L r := by
  rw [smul_closedBall' hr.ne' (0 : Y) 1, smul_zero, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h x hx
    obtain ⟨u, hu, v, hv, heq⟩ := h ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩
    exact ⟨v, hv, by simpa [← heq] using mem_closedBall_zero_iff.mp hu⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, herr⟩ := h x (mem_closedBall_zero_iff.mp hx)
    exact ⟨T x - v, mem_closedBall_zero_iff.mpr herr, v, hv, sub_add_cancel _ _⟩

theorem width_le_of_cover (T : X →L[ℝ] Y) (n : ℕ) (L : Submodule ℝ Y)
    {r : ℝ} (hr : 0 < r) (hdim : Module.rank ℝ L ≤ n) (h : Covers T L r) :
    kolmogorovWidth n T ≤ r := by
  apply csInf_le (show BddBelow _ from ⟨0, fun _ ht => ht.1.le⟩)
  exact ⟨hr, L, hdim, (image_subset_iff_covers T L hr).mpr h⟩

theorem lower_le_width_of_obstruction (T : X →L[ℝ] Y) (n : ℕ) {r : ℝ}
    (h : ∀ L : Submodule ℝ Y, Module.rank ℝ L ≤ n → ¬ Covers T L r) :
    r ≤ kolmogorovWidth n T := by
  apply le_csInf
  · let b : ℝ := ‖T‖ + 1
    have hb : 0 < b := by dsimp [b]; positivity
    refine ⟨b, hb, ⊥, ?_, (image_subset_iff_covers T ⊥ hb).mpr ?_⟩
    · simp
    · intro x hx
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      simpa [b] using (T.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_left hx (norm_nonneg T)).trans (by simp))
  · rintro s ⟨hs, L, hdim, hcover⟩
    by_contra! hsr
    apply h L hdim
    intro x hx
    obtain ⟨y, hy, herr⟩ := (image_subset_iff_covers T L hs).mp hcover x hx
    exact ⟨y, hy, herr.trans hsr.le⟩

/-- The graph argument works for two operators on arbitrary normed spaces. The assumptions
say that the input synthesis and its second image both lie in the target unit ball. -/
theorem graph_square_upper (A : X →L[ℝ] Y) (D : Y →L[ℝ] Y) (n : ℕ)
    (hd : Module.rank ℝ Y ≤ (2 * n : ℕ))
    (hA : ∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ 1)
    (hDA : ∀ x : X, ‖x‖ ≤ 1 → ‖D (D (A x))‖ ≤ 1) :
    kolmogorovWidth (2*n) ((D.comp A).prodMap (D.comp A)) ≤ 1 := by
  apply width_le_of_cover _ _ D.toLinearMap.graph zero_lt_one
  · rw [LinearMap.graph_eq_range_prod]
    exact (rank_range_le _).trans hd
  · rintro ⟨x,y⟩ hxy
    have hx : ‖x‖ ≤ 1 := (norm_fst_le (x,y)).trans hxy
    have hy : ‖y‖ ≤ 1 := (norm_snd_le (x,y)).trans hxy
    let z := D (A x) + A y
    refine ⟨(z, D z), (LinearMap.mem_graph_iff _ _).mpr rfl, ?_⟩
    change max ‖D (A x) - (D (A x) + A y)‖ ‖D (A y) - D (D (A x) + A y)‖ ≤ 1
    simpa [map_add, sub_add_cancel_left, sub_add_cancel_right] using
      max_le (hA y hy) (hDA x hx)

end RealWidths

/-- A real graph counterexample at a specified one-copy error. -/
def GraphExample (b : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : NormedAddCommGroup X)
      (_ : NormedSpace ℝ X) (_ : CompleteSpace X) (_ : NormedAddCommGroup Y)
      (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y) (A : X →L[ℝ] Y) (D : Y →L[ℝ] Y) (n : ℕ),
      Module.rank ℝ Y ≤ (2*n : ℕ) ∧
      (∀ x : X, ‖x‖ ≤ 1 → ‖A x‖ ≤ 1) ∧
      (∀ x : X, ‖x‖ ≤ 1 → ‖D (D (A x))‖ ≤ 1) ∧
      (∀ L : Submodule ℝ Y, Module.rank ℝ L ≤ n → ¬ Covers (D.comp A) L b)

/-- It suffices to produce the indicated real finite-dimensional counterexamples, even though
the target in the upstream statement ranges over every RCLike field. -/
theorem not_universal_of_unbounded_graph
    (examples : ∀ b : ℝ, 0 < b → GraphExample b) :
    ¬ UniversalLowerBound := by
  rintro ⟨c, hc, estimate⟩
  obtain ⟨X,Y,_,_,_,_,_,_,A,D,n,hd,hA,hDA,ho⟩ := examples (2/c) (div_pos (by norm_num) hc)
  have hlo := lower_le_width_of_obstruction (D.comp A) n ho
  have hhi := graph_square_upper A D n hd hA hDA
  have hle := (mul_le_mul_of_nonneg_left hlo hc.le).trans ((estimate ℝ X Y (D.comp A) n).trans hhi)
  have hh : c * (2/c) = 2 := by field_simp
  linarith

end MO233102

/-! MO233102.Realization -/
namespace MO233102

open Module Submodule

/-- Euclidean scalar tests sufficient for a real counterexample. Both the scalar product
and the first term in the maximum use the original Euclidean geometry. -/
def Separates {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (g : I → E) (J : E →ₗ[ℝ] E) (n : ℕ) (b : ℝ) : Prop :=
  ∀ N : Submodule ℝ E, finrank ℝ E ≤ finrank ℝ N + n →
    ∃ w ∈ N, ∃ j : I, b * max ‖w‖ ‖fun i => inner ℝ (g i) w‖ < |inner ℝ (g j) (J w)|

set_option backward.isDefEq.respectTransparency false in
/-- Realize the Euclidean separation certificate as an operator on a genuine real Banach
space. Its predual is a graph with the product maximum norm. -/
theorem graphExample_of_separates {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (g : I → E) (J : E →ₗ[ℝ] E)
    (hJ : ∀ v, J (J v) = -v) (n : ℕ) (b : ℝ) (hd : finrank ℝ E ≤ 2*n)
    (hs : Separates g J n b) : GraphExample b := by
  classical
  let p : E →ₗ[ℝ] E × (I → ℝ) := LinearMap.id.prod
    (LinearMap.pi fun j => (innerₗ E) (g j))
  have hp : Function.Injective p := fun x y he => congrArg Prod.fst he
  let F := LinearMap.range p
  let e : E ≃ₗ[ℝ] F := LinearEquiv.ofInjective p hp
  let Y := F →L[ℝ] ℝ
  let conv : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Y := LinearMap.toContinuousLinearMap
  have : FiniteDimensional ℝ Y := Module.Finite.equiv conv
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have hdim : finrank ℝ Y = finrank ℝ E :=
    conv.finrank_eq.symm.trans ((Subspace.dual_finrank_eq (K := ℝ) (V := F)).trans e.finrank_eq.symm)
  let K : F →L[ℝ] F := LinearMap.toContinuousLinearMap (e.conj J)
  let D : Y →L[ℝ] Y := (ContinuousLinearMap.compL ℝ F F ℝ).flip K
  have hK (v : E) : K (e v) = e (J v) := by
    change e (J (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hsq (y : Y) : D (D y) = -y := by
    ext x
    obtain ⟨v,rfl⟩ := e.surjective x
    change y (K (K (e v))) = -(y (e v))
    rw [hK, hK, hJ, map_neg, map_neg]
  refine ⟨Y, Y, (inferInstance : NormedAddCommGroup Y), (inferInstance : NormedSpace ℝ Y),
    (inferInstance : CompleteSpace Y), (inferInstance : NormedAddCommGroup Y),
    (inferInstance : NormedSpace ℝ Y), (inferInstance : CompleteSpace Y),
    ContinuousLinearMap.id ℝ Y, D, n,?_,?_,?_,?_⟩
  · rw [← Module.finrank_eq_rank, hdim]
    exact_mod_cast hd
  · exact fun x hx => hx
  · intro x hx
    change ‖D (D x)‖ ≤ 1
    rw [hsq]
    exact (norm_neg (E := Y) x).le.trans hx
  · intro L hL cover
    let ev : L →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      { toFun := fun l => l.val.toLinearMap.comp e.toLinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let t := ev.flip
    have hker : finrank ℝ E ≤ finrank ℝ t.ker + n := by
      have heq := t.finrank_range_add_finrank_ker
      have hle := t.range.finrank_le
      change finrank ℝ t.range ≤ finrank ℝ (Module.Dual ℝ L) at hle
      rw [Subspace.dual_finrank_eq] at hle
      rw [← Module.finrank_eq_rank] at hL
      have hLn : finrank ℝ L ≤ n := by exact_mod_cast hL
      omega
    obtain ⟨w, hw, j, hsep⟩ := hs t.ker hker
    let y : Y := (ContinuousLinearMap.proj (R := ℝ) j).comp
      ((ContinuousLinearMap.snd ℝ E (I → ℝ)).comp p.range.subtypeL)
    have hy : ‖y‖ ≤ 1 := by
      apply y.opNorm_le_bound zero_le_one
      intro v
      change ‖v.val.2 j‖ ≤ 1 * ‖v.val‖
      rw [one_mul]
      exact (norm_le_pi_norm v.val.2 j).trans (norm_snd_le v.val)
    obtain ⟨l, hl, herr⟩ := cover y hy
    have hzero : l (e w) = 0 := congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hw)) (⟨l,hl⟩ : L)
    have hbound := (D y - l).le_opNorm (e w)
    have hh := hbound.trans (mul_le_mul_of_nonneg_right herr (norm_nonneg (e w)))
    change ‖y (K (e w)) - l (e w)‖ ≤ _ at hh
    rw [hK, hzero, sub_zero] at hh
    exact (not_lt_of_ge hh) hsep

end MO233102

/-! MO233102.Net -/
namespace MO233102

open Module Set

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- A finite grid whose representatives belong to the given class of unit frames. The
uniform distance is estimated by the triangle inequality in a real orthonormal basis. -/
theorem frame_net (S : Set (ι → E)) (hS : ∀ h ∈ S, ∀ i, ‖h i‖ ≤ 1)
    {s : ℕ} (hs : 0 < s) :
    ∃ C : Finset (ι → E), (∀ h ∈ C, h ∈ S) ∧
      C.card ≤ (2*s+1)^(Fintype.card ι * finrank ℝ E) ∧
      ∀ h ∈ S, ∃ h₀ ∈ C, ∀ i, ‖h i - h₀ i‖ ≤ (finrank ℝ E : ℝ)/s := by
  classical
  let d := finrank ℝ E
  let e := stdOrthonormalBasis ℝ E
  let coord (x : E) (a : Fin d) := inner ℝ (e a) x
  have coord_abs (x : E) (hx : ‖x‖ ≤ 1) (a : Fin d) : |coord x a| ≤ 1 := by
    exact (abs_real_inner_le_norm _ _).trans (by simpa [e.orthonormal.norm_eq_one] using hx)
  let val (h : ι → E) (i : ι) (a : Fin d) := (s : ℝ)*(coord (h i) a + 1)
  have hval (h : S) i a : 0 ≤ val h.val i a ∧ val h.val i a ≤ 2*s := by
    have hab := abs_le.mp (coord_abs _ (hS _ h.prop i) a)
    dsimp [val]; constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg s) (sub_nonneg.mpr hab.2),
      mul_nonneg (Nat.cast_nonneg s) (sub_nonneg.mpr hab.1)]
  let code (h : S) (i : ι) (a : Fin d) : Fin (2*s+1) :=
    ⟨⌊val h.val i a⌋₊, by
      have hh := Nat.floor_le (hval h i a).1
      have : (⌊val h.val i a⌋₊ : ℝ) ≤ ((2*s : ℕ) : ℝ) := by
        push_cast; exact hh.trans (hval h i a).2
      exact Nat.lt_succ_of_le (by exact_mod_cast this)⟩
  let T := Set.range code
  let : Fintype T := Fintype.ofFinite T
  let rep (z : T) : S := z.prop.choose
  have hrep (z : T) : code (rep z) = z.val := z.prop.choose_spec
  let C := Finset.univ.image fun z : T => (rep z).val
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact (rep z).prop
  · calc C.card ≤ Fintype.card T := Finset.card_image_le.trans_eq (by simp)
         _ ≤ _ := (Fintype.card_le_of_injective (fun z : T => z.val) Subtype.val_injective).trans_eq (by simp [← pow_mul, Nat.mul_comm, d])
  · intro h hh
    let z : T := ⟨code ⟨h,hh⟩, Set.mem_range_self _⟩
    refine ⟨(rep z).val, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, fun i => ?_⟩
    have herr (a : Fin d) : |coord (h i) a - coord ((rep z).val i) a| ≤ 1/s := by
      have he := congrArg Fin.val (congrFun (congrFun (hrep z) i) a)
      change ⌊val (rep z).val i a⌋₊ = ⌊val h i a⌋₊ at he
      have h1 := Nat.floor_le (hval (rep z) i a).1
      have h2 := Nat.lt_floor_add_one (val (rep z).val i a)
      rw [he] at h1 h2
      have h3 := Nat.floor_le (hval ⟨h,hh⟩ i a).1
      have h4 := Nat.lt_floor_add_one (val h i a)
      have hpos : (0:ℝ) < s := Nat.cast_pos.mpr hs
      rw [le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_le]
      change (⌊val h i a⌋₊ : ℝ) ≤ val h i a at h3
      dsimp [val] at h1 h2 h3 h4
      constructor <;> linarith
    have ee := e.sum_repr' (h i - (rep z).val i)
    rw [← ee]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖inner ℝ (e a) (h i - (rep z).val i) • e a‖
          ≤ ∑ _ : Fin d, (1:ℝ)/s := Finset.sum_le_sum fun a _ => by
            simpa [norm_smul, e.orthonormal.norm_eq_one, inner_sub_right, Real.norm_eq_abs, coord]
              using herr a
         _ = _ := by simp [d, div_eq_mul_inv]

end MO233102

/-! MO233102.Transfer -/
namespace MO233102
open Module

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ]

/-- The row size is Euclidean. The row cross term tests all generators of the norm. -/
def GoodRow (k : ℕ) (B : ℝ) (u w : κ → ι → ℝ) : Prop :=
  ∃ j, (k : ℝ)/512 < ∑ i, (w j i)^2 ∧ ∀ l, |∑ i, w j i * u l i| ≤ B

omit [FiniteDimensional ℝ E] in
theorem bessel_real (h : ι → E) (hh : Orthonormal ℝ h) (x : E) :
    ∑ i, (inner ℝ (h i) x)^2 ≤ ‖x‖^2 := by
  simpa [sq, real_inner_comm x] using hh.sum_inner_products_le (s := Finset.univ) x

/-- From success on a finite frame net to the strict scalar separation on every
admissible subspace. The global bound controls movement between a frame and its centre. -/
theorem separation_of_frame_net {k n : ℕ} (g : κ → E) (J : E →ₗ[ℝ] E)
    (his : ∀ x, ‖J x‖ = ‖x‖) (skew : ∀ x y, inner ℝ x (J y) = -inner ℝ (J x) y)
    (hfJ : ∀ h : Fin k → E, Orthonormal ℝ h → Orthonormal ℝ (fun i => J (h i)))
    (hd : 2*k+n ≤ finrank ℝ E) (b K B δ : ℝ) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hg : ∀ j, ‖g j‖ ≤ K) (hKB : K ≤ B) (hmesh : k*K*K*δ ≤ 1)
    (hsep : b*(B+1) < (k:ℝ)/512-1)
    (C : Finset (Fin k → E))
    (hc : ∀ h ∈ C, Orthonormal ℝ h)
    (hnet : ∀ h : Fin k → E, Orthonormal ℝ h → (∀ i j, inner ℝ (h i) (J (h j)) = 0) →
      ∃ t ∈ C, ∀ i, ‖h i-t i‖ ≤ δ)
    (good : ∀ h ∈ C, GoodRow k B (fun j i => inner ℝ (h i) (g j))
      (fun j i => inner ℝ (J (h i)) (g j))) : Separates g J n b := by
  classical
  intro N hN
  obtain ⟨h, hh, hm, hcross⟩ := exists_isotropic_frame J skew k N (by omega)
  obtain ⟨t, ht, hdist⟩ := hnet h hh hcross
  obtain ⟨j, henergy, hoff⟩ := good t ht
  let a (i : Fin k) := inner ℝ (J (t i)) (g j)
  let w := ∑ i, a i • h i
  let v := ∑ i, a i • t i
  have wm : w ∈ N := N.sum_mem fun i _ => N.smul_mem _ (hm i)
  have ha i : |a i| ≤ K := (abs_real_inner_le_norm _ _).trans (by rw [his, (hc t ht).norm_eq_one, one_mul]; exact hg j)
  have wnorm : ‖w‖ ≤ K := by
    have heq : ‖w‖^2 = ∑ i, (a i)^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [w, sq] using hh.inner_sum a a Finset.univ
    have he := bessel_real _ (hfJ t (hc t ht)) (g j)
    nlinarith [sq_nonneg (‖w‖-K), mul_self_le_mul_self (norm_nonneg _) (hg j)]
  have wv : ‖w-v‖ ≤ k*K*δ := by
    simp only [w, v, ← Finset.sum_sub_distrib, ← smul_sub]
    calc _ ≤ ∑ i, ‖a i • (h i-t i)‖ := norm_sum_le _ _
         _ ≤ ∑ _ : Fin k, K*δ := Finset.sum_le_sum fun i _ => by
           rw [norm_smul, Real.norm_eq_abs]; gcongr; exacts [ha i, hdist i]
         _ = _ := by simp; ring
  have close (l) : |inner ℝ (g l) (w-v)| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hg l) wv (norm_nonneg _) hK).trans
      (by nlinarith only [hmesh] : K*(k*K*δ) ≤ 1))
  have closeJ : |inner ℝ (g j) (J (w-v))| ≤ 1 := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [his]
    exact (mul_le_mul (hg j) wv (norm_nonneg _) hK).trans (by nlinarith only [hmesh])
  have vmax (l) : |inner ℝ (g l) v| ≤ B := by
    simpa only [v, inner_sum, real_inner_smul_right, real_inner_comm (g l), a] using hoff l
  have wmax : ‖fun l => inner ℝ (g l) w‖ ≤ B+1 := by
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ B+1)).mpr
    intro l
    change |inner ℝ (g l) w| ≤ B+1
    rw [show w = w-v+v by abel, inner_add_right]
    linarith [abs_add_le (inner ℝ (g l) (w-v)) (inner ℝ (g l) v), close l, vmax l]
  have vdiag : inner ℝ (g j) (J v) = ∑ i, (a i)^2 := by
    simp only [v, map_sum, map_smul, inner_sum, real_inner_smul_right]
    simp [a, sq, real_inner_comm (g j)]
  rw [map_sub, inner_sub_right, vdiag, abs_le] at closeJ
  refine ⟨w, wm, j, ?_⟩
  have hm' : max ‖w‖ ‖fun l => inner ℝ (g l) w‖ ≤ B+1 := max_le (by linarith) wmax
  calc _ ≤ b*(B+1) := mul_le_mul_of_nonneg_left hm' hb
       _ < inner ℝ (g j) (J w) := by change (k:ℝ)/512 < ∑ i, (a i)^2 at henergy; linarith [closeJ.1]
       _ ≤ _ := le_abs_self _

end MO233102

/-! MO233102.Tails -/
namespace MO233102
open ProbabilityTheory MeasureTheory Set WithLp
open scoped Real

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Fintype κ]

private theorem projected_tail (u : E) (h : ‖u‖ = 1) (q : ℝ) :
    (stdGaussian E).real {x | q ≤ |inner ℝ u x|} ≤ 2*Real.exp (1/2-q) := by
  let mp : MeasurePreserving (fun x => inner ℝ u x) (stdGaussian E) (gaussianReal 0 1) :=
    ⟨by fun_prop, gaussian_coordinate_law _ h⟩
  exact (mp.measureReal_preimage (s := {x : ℝ | q ≤ |x|})
    (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet).le.trans (gaussian_two_tails q)

/-- A Gaussian row against a fixed vector of Euclidean norm at most K. -/
theorem row_dot_tail (a : ι → ℝ) {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (ha : ∑ i, (a i)^2 ≤ K^2) :
    (standardRows ι).real {w | q*K < |∑ i, w i*a i|} ≤ 2*Real.exp (1/2-q) := by
  classical
  let u : EuclideanSpace ℝ ι := toLp 2 a
  have hnorm : ‖u‖ ≤ K := by
    have hh : ‖u‖^2 = ∑ i, (a i)^2 := EuclideanSpace.real_norm_sq_eq _
    nlinarith [sq_nonneg (‖u‖-K)]
  by_cases hu : u = 0
  · have haz : ∀ i, a i = 0 := fun i => congrArg (fun v : EuclideanSpace ℝ ι => v i) hu
    simp [haz, not_lt_of_ge (mul_nonneg hq hK), Real.exp_nonneg]
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hu]
  let mp : MeasurePreserving (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (standardRows ι) (stdGaussian _) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have incl : {w : ι → ℝ | q*K < |∑ i, w i*a i|} ⊆ (toLp 2) ⁻¹'
      {x : EuclideanSpace ℝ ι | q ≤ |inner ℝ v x|} := by
    intro w hw
    change q ≤ |inner ℝ v (toLp 2 w)|
    have heq : inner ℝ u (toLp 2 w) = ∑ i, w i*a i := by
      simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [show v = ‖u‖⁻¹ • u from rfl, real_inner_smul_left, heq, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.mpr hu)]
    exact (mul_le_mul_of_nonneg_left hnorm hq).trans (le_of_lt hw)
  refine (measureReal_mono (μ := standardRows ι) incl).trans ?_
  rw [mp.measureReal_preimage (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet]
  exact projected_tail v hv q

/-- Bounding every basis coordinate by q bounds the Euclidean norm by K whenever
the square of K dominates dimension times q squared. -/
theorem batch_norm_tail (q K : ℝ) (hK : 0 ≤ K)
    (hd : (Module.finrank ℝ E : ℝ)*q^2 ≤ K^2) :
    (Measure.pi fun _ : κ => stdGaussian E).real {g | ¬∀ j, ‖g j‖ ≤ K} ≤
      (Fintype.card κ : ℝ) * (Module.finrank ℝ E : ℝ) * (2*Real.exp (1/2-q)) := by
  classical
  let μ := Measure.pi fun _ : κ => stdGaussian E
  let e := stdOrthonormalBasis ℝ E
  let bad (j : κ) (i : Fin (Module.finrank ℝ E)) : Set (κ → E) :=
    {g | q ≤ |inner ℝ (e i) (g j)|}
  have hm (j i) : μ.real (bad j i) ≤ 2*Real.exp (1/2-q) := by
    have he := (measurePreserving_eval (fun _ : κ => stdGaussian E) j).measureReal_preimage
      (s := {x:E | q ≤ |inner ℝ (e i) x|})
      (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet
    exact he.le.trans (projected_tail _ (e.orthonormal.norm_eq_one i) q)
  have incl : {g : κ → E | ¬∀ j, ‖g j‖ ≤ K} ⊆ ⋃ j, ⋃ i, bad j i := by
    intro g h
    by_contra! hh
    apply h
    intro j
    have hall (i) : |inner ℝ (e i) (g j)| ≤ q :=
      (lt_of_not_ge (fun hqi => hh (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i,hqi⟩⟩))).le
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hall i) 2)
    simp only [← Real.norm_eq_abs, e.sum_sq_norm_inner_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    nlinarith [sq_nonneg (‖g j‖-K)]
  refine (measureReal_mono (μ := μ) incl).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc ∑ j, μ.real (⋃ i, bad j i)
      ≤ ∑ _ : κ, ((Module.finrank ℝ E : ℝ)*(2*Real.exp (1/2-q))) := by
        refine Finset.sum_le_sum fun j _ => (measureReal_iUnion_fintype_le _).trans ?_
        exact (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm j i).trans_eq (by simp)
       _ = _ := by simp [mul_assoc]

end MO233102

/-! MO233102.Simultaneous -/
namespace MO233102
open ProbabilityTheory MeasureTheory Set
open scoped Real

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Fintype κ]

private def rowBound (K : ℝ) (u : κ → ι → ℝ) : Prop := ∀ l, ∑ i, (u l i)^2 ≤ K^2

/-- A fixed isotropic frame fails with exponentially small probability, when all
columns of the sample are subject to the same Euclidean bound. -/
theorem fixed_frame_failure (h t : ι → E) (hh : Orthonormal ℝ h)
    (ht : Orthonormal ℝ t) (cross : ∀ i j, inner ℝ (h i) (t j) = 0)
    {q K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K) (hk : 0 < Fintype.card ι)
    (hprob : (Fintype.card κ : ℝ)*(2*Real.exp (1/2-q)) ≤ 1/4) :
    (Measure.pi fun _ : κ => stdGaussian E).real
      {g | (∀ j, ‖g j‖ ≤ K) ∧ ¬GoodRow (Fintype.card ι) (q*K)
        (fun j i => inner ℝ (h i) (g j)) (fun j i => inner ℝ (t i) (g j))} ≤
          (1/2:ℝ)^Fintype.card κ := by
  classical
  let k := Fintype.card ι
  let W := ι → ℝ
  let A := κ → W
  let μ := Measure.pi fun _ : κ => standardRows ι
  let ν := standardRows ι
  let s : Set (A × A) := {p | rowBound K p.1 ∧ ¬GoodRow k (q*K) p.1 p.2}
  have hs : MeasurableSet s := by
    dsimp [s, rowBound, GoodRow]
    apply MeasurableSet.inter
    · change MeasurableSet {p : A × A | ∀ l, ∑ i, (p.1 l i)^2 ≤ K^2}
      rw [ofPred_forall]; apply MeasurableSet.iInter; intro l
      exact measurableSet_le (by fun_prop) measurable_const
    · apply MeasurableSet.compl
      change MeasurableSet {p : A × A | ∃ j, (k:ℝ)/512 < ∑ i, (p.2 j i)^2 ∧ ∀ l, |∑ i, p.2 j i*p.1 l i| ≤ q*K}
      simp only [ofPred_exists, ofPred_and, ofPred_forall]
      apply MeasurableSet.iUnion; intro j
      apply MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
      apply MeasurableSet.iInter; intro l
      exact measurableSet_le (by fun_prop) measurable_const
  let bad (a : A) : Set W := if rowBound K a then
    {w | ∑ i, (w i)^2 ≤ (k:ℝ)/512} ∪ ⋃ l, {w | q*K < |∑ i, w i*a l i|} else ∅
  have badbound (a : A) : ν.real (bad a) ≤ 1/2 := by
    by_cases ha : rowBound K a
    · simp only [bad, if_pos ha]
      refine (measureReal_union_le _ _).trans ?_
      have hh' : ν.real (⋃ l, {w : W | q*K < |∑ i, w i*a l i|}) ≤ 1/4 := by
        apply (measureReal_iUnion_fintype_le _).trans
        refine (Finset.sum_le_sum (s := Finset.univ) fun l _ => row_dot_tail (a l) hK hq (ha l)).trans ?_
        simpa using hprob
      linarith [row_small_energy hk]
    · simp [ha, bad]
  have result := all_columns_bound (κ := κ) μ ν s hs bad (ENNReal.ofReal (1/2)) (by
    intro a
    apply measure_mono
    intro w hw j _
    obtain ⟨ha, hg⟩ := hw
    change w j ∈ bad a
    simp only [bad, if_pos ha, mem_union, mem_iUnion]
    by_contra! hh'
    exact hg ⟨j, lt_of_not_ge hh'.1, fun l => le_of_not_gt (hh'.2 l)⟩) (by
    intro a
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal (by norm_num)]
      exact badbound a))
  let Z (g : κ → E) : A × A := ((fun j i => inner ℝ (h i) (g j)),
                                 (fun j i => inner ℝ (t i) (g j)))
  have mp := sample_two_frame_law (κ := κ) h t hh ht cross
  have incl : {g : κ → E | (∀ j, ‖g j‖ ≤ K) ∧ ¬GoodRow k (q*K) (Z g).1 (Z g).2}
      ⊆ Z ⁻¹' s := by
    intro g hg
    refine ⟨fun l => (bessel_real h hh _).trans (pow_le_pow_left₀ (norm_nonneg _) (hg.1 l) 2), hg.2⟩
  refine (measureReal_mono (μ := Measure.pi fun _ : κ => stdGaussian E) incl).trans ?_
  rw [show (Measure.pi fun _ : κ => stdGaussian E).real (Z ⁻¹' s) = (μ.prod μ).real s from
    mp.measureReal_preimage hs.nullMeasurableSet]
  have hreal := ENNReal.toReal_mono (b := ENNReal.ofReal (1/2)^Fintype.card κ) (by finiteness) result
  simpa only [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/2 by norm_num)] using hreal

/-- A single finite sample succeeds simultaneously for every centre in a finite net. -/
theorem simultaneous_frames (J : E → E) (C : Finset (ι → E))
    (hC : ∀ h ∈ C, Orthonormal ℝ h ∧ Orthonormal ℝ (fun i => J (h i)) ∧
      ∀ i j, inner ℝ (h i) (J (h j)) = 0)
    {q K : ℝ} (hq : 0 ≤ q) (hK : 0 ≤ K) (hk : 0 < Fintype.card ι)
    (hsize : (Module.finrank ℝ E : ℝ)*q^2 ≤ K^2)
    (hprob : (Fintype.card κ : ℝ)*(2*Real.exp (1/2-q)) ≤ 1/4)
    (hglobal : (Fintype.card κ : ℝ) * (Module.finrank ℝ E : ℝ) * (2*Real.exp (1/2-q)) ≤ 1/4)
    (hnet : (C.card : ℝ)*(1/2:ℝ)^Fintype.card κ ≤ 1/4) :
    ∃ g : κ → E, (∀ j, ‖g j‖ ≤ K) ∧ ∀ h ∈ C, GoodRow (Fintype.card ι) (q*K)
      (fun j i => inner ℝ (h i) (g j)) (fun j i => inner ℝ (J (h i)) (g j)) := by
  classical
  let μ := Measure.pi fun _ : κ => stdGaussian E
  let small (g : κ → E) := ∀ j, ‖g j‖ ≤ K
  let good (h : ι → E) (g : κ → E) := GoodRow (Fintype.card ι) (q*K)
    (fun j i => inner ℝ (h i) (g j)) (fun j i => inner ℝ (J (h i)) (g j))
  let failure (h : ι → E) := {g : κ → E | small g ∧ ¬good h g}
  have bounds (h) (hh : h ∈ C) : μ.real (failure h) ≤ (1/2:ℝ)^Fintype.card κ :=
    fixed_frame_failure _ _ (hC h hh).1 (hC h hh).2.1 (hC h hh).2.2 hq hK hk hprob
  have hbad : μ.real (⋃ h ∈ C, failure h) ≤ 1/4 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun h hh => bounds h hh)).trans ?_)
    simpa using hnet
  have hnorm : μ.real {g | ¬small g} ≤ 1/4 := (batch_norm_tail q K hK hsize).trans hglobal
  by_contra! hn
  have heq : (univ : Set (κ → E)) = {g | ¬small g} ∪ (⋃ h ∈ C, failure h) := by
    apply le_antisymm _ (subset_univ _)
    intro g _
    by_cases hg : small g
    · obtain ⟨h, hh, hf⟩ := hn g hg
      exact Or.inr (mem_iUnion.mpr ⟨h, mem_iUnion.mpr ⟨hh,hg,hf⟩⟩)
    · exact Or.inl hg
  have hz : μ.real univ ≤ μ.real {g | ¬small g} + μ.real (⋃ h ∈ C, failure h) :=
    heq ▸ measureReal_union_le _ _
  simp only [probReal_univ] at hz
  linarith

end MO233102

/-! MO233102.Parameters -/
namespace MO233102
open scoped Real

/-- The finite net uses far fewer than 2^(M-2) centres for these parameters. -/
theorem net_card_budget {q m : ℕ} (hq : 200 ≤ q)
    (h : m ≤ (2*(16*q^26)+1)^((q^8)*(4*q^8))) :
    (m : ℝ)*(1/2:ℝ)^(q^50) ≤ 1/4 := by
  let s := 2*(16*q^26)+1
  let l := (q^8)*(4*q^8)
  have hq0 : 0 < q := by omega
  have h1 : 1 ≤ q^42 := Nat.one_le_pow _ _ hq0
  have h16 : q^16 ≤ q^42 := Nat.pow_le_pow_right hq0 (by decide)
  have h200 : 200 ≤ q^8 := hq.trans (by simpa using (Nat.pow_le_pow_right hq0 (by decide : 1 ≤ 8)))
  have hsl : s*l+2 ≤ q^50 := by
    calc s*l+2 = 128*q^42+4*q^16+2 := by dsimp [s,l]; ring
         _ ≤ 134*q^42 := by omega
         _ ≤ q^8*q^42 := Nat.mul_le_mul_right _ (by omega)
         _ = q^50 := by ring
  have hm : m ≤ 2^(s*l) :=
    h.trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := s)).le l).trans_eq (pow_mul _ _ _).symm)
  have he : 4*m ≤ 2^(q^50) := by
    calc 4*m ≤ 4*2^(s*l) := Nat.mul_le_mul_left _ hm
         _ = 2^(s*l+2) := by rw [pow_add]; ring
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hsl
  have he' : 4*(m:ℝ) ≤ (2:ℝ)^(q^50) := by exact_mod_cast he
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

/-- All scalar Gaussian tail terms are controlled by just the 59th term of exp(q). -/
theorem probability_budget {x : ℝ} (hx : 1 ≤ x)
    (hbig : 32*Real.exp (1/2)*(Nat.factorial 59 : ℝ) ≤ x) :
    x^50*(4*x^8)*(2*Real.exp (1/2-x)) ≤ 1/4 := by
  have hfac : (0:ℝ) < (Nat.factorial 59 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hexp := Real.pow_div_factorial_le_exp x (show 0 ≤ x by linarith) 59
  have h := mul_le_mul_of_nonneg_right hbig (show 0 ≤ x^58 by positivity)
  rw [Real.exp_sub]
  have he : x^50*(4*x^8)*(2*(Real.exp (1/2)/Real.exp x)) =
      (8*x^58*Real.exp (1/2))/Real.exp x := by ring
  rw [he, div_le_iff₀ (Real.exp_pos _)]
  have hz : 32*x^58*Real.exp (1/2) ≤ x^59 / (Nat.factorial 59 : ℝ) := by
    apply (le_div_iff₀ hfac).mpr
    convert h using 1 <;> ring
  linarith

/-- The separation inequality is strict for every requested one-copy error b. -/
theorem separation_budget {x b : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b) (hbig : 4096*(b+1) < x) :
    b*(x*(2*x^5)+1) < x^8/512-1 := by
  have hx6 : 1 ≤ x^6 := one_le_pow₀ hx
  have hx2 : x ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (le_trans zero_le_one hx)]
  have hsmall : 1536*b+512 < x^2 := by linarith
  have h1 : b*(2*x^6+1) ≤ b*(3*x^6) := mul_le_mul_of_nonneg_left (by linarith) hb
  have h2 := mul_lt_mul_of_pos_right hsmall (show 0<x^6 by positivity)
  have h3 : 512*(b*(x*(2*x^5)+1)+1) ≤ (1536*b+512)*x^6 := by
    nlinarith only [h1, hx6]
  nlinarith only [h2, h3]

end MO233102

/-! MO233102.Counterexample -/
namespace MO233102
open Module Set MeasureTheory
open scoped Real MO233102

/-- Real finite-dimensional graph examples of arbitrarily large one-copy width. -/
theorem unbounded_graph_examples (b : ℝ) (hb : 0 < b) : GraphExample b := by
  classical
  obtain ⟨q, hq⟩ := exists_nat_gt (max (max 200 (4096*(b+1))) (32*Real.exp (1/2)*(Nat.factorial 59 : ℝ)))
  have hx200 : (200:ℝ) < q := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hq)
  have hx : (1:ℝ) ≤ q := by linarith
  have hq200 : 200 ≤ q := by exact_mod_cast hx200.le
  have hx0 : (0:ℝ) ≤ q := by positivity
  have hq0 : 0 < q := by omega
  have hbq : 4096*(b+1) < (q:ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hq)
  have htail := probability_budget hx ((le_max_right _ _).trans hq.le)
  let k := q^8
  let m := q^50
  let s := 16*q^26
  let K := 2*(q:ℝ)^5
  let E := RotationSpace k
  let J := quarterTurn k
  let d := 4*k
  let δ := (d:ℝ)/s
  let S : Set (Fin k → E) := {h | Orthonormal ℝ h ∧ ∀ i j, inner ℝ (h i) (J (h j)) = 0}
  have hd : finrank ℝ E = d := rotationSpace_finrank k
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hk : 0 < k := pow_pos hq0 _
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C,hC,hcard,hnet⟩ := frame_net S
    (fun h hh i => (hh.1.norm_eq_one i).le) hs
  have hn : (C.card:ℝ)*(1/2:ℝ)^m ≤ 1/4 := net_card_budget hq200 (by
    simpa only [Fintype.card_fin, hd] using hcard)
  have hsize : (finrank ℝ E : ℝ)*(q:ℝ)^2 ≤ K^2 := by
    rw [hd]; dsimp [d,k,K]; push_cast; ring_nf; apply le_rfl
  have hglobal : (Fintype.card (Fin m) : ℝ)*(finrank ℝ E : ℝ)*(2*Real.exp (1/2-q)) ≤ 1/4 := by
    simpa [hd, d, k, m] using htail
  have hp : (Fintype.card (Fin m) : ℝ)*(2*Real.exp (1/2-q)) ≤ 1/4 := by
    apply le_trans _ hglobal
    gcongr
    rw [hd]; dsimp [d,k]; push_cast
    have hh : 1 ≤ (q:ℝ)^8 := one_le_pow₀ hx
    nlinarith
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨g,hg,good⟩ := simultaneous_frames (κ := Fin m) J C
    (fun h hh => ⟨(hC h hh).1, quarterTurn_frame h (hC h hh).1, (hC h hh).2⟩)
    hx0 hK (by simpa using hk) hsize hp hglobal (by simpa using hn)
  apply graphExample_of_separates g J (quarterTurn_square) (2*k) b (by rw [hd]; dsimp [d]; omega)
  apply separation_of_frame_net (k := k) (n := 2*k) (C := C) g J (quarterTurn_norm) (quarterTurn_skew) (quarterTurn_frame)
    (by rw [hd]; dsimp [d]; omega) b K ((q:ℝ)*K) δ hb.le hK hg
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hx hK
  · have hxne : (q:ℝ) ≠ 0 := by positivity
    dsimp [δ,d,k,K,s]
    push_cast
    field_simp [hxne]
    ring_nf; apply le_rfl
  · simpa [K, k] using separation_budget hx hb.le hbq
  · exact fun h hh => (hC h hh).1
  · intro h hh hcross
    simpa only [hd] using hnet h ⟨hh,hcross⟩
  · simpa only [Fintype.card_fin] using good

/-- An arbitrarily large one-copy width and a doubled width at most one,
for one and the same real operator and its Cartesian square. -/
theorem real_width_gap (b : ℝ) (hb : 0 < b) :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (T : X →L[ℝ] Y) (n : ℕ),
      b ≤ OMA.S_mo_233102.kolmogorovWidth n T ∧
        OMA.S_mo_233102.kolmogorovWidth (2*n) (T.prodMap T) ≤ 1 := by
  obtain ⟨X,Y,gX,sX,cX,gY,sY,cY,A,D,n,hd,hA,hD,ho⟩ := unbounded_graph_examples b hb
  exact ⟨X,Y,gX,sX,cX,gY,sY,cY,D.comp A,n,lower_le_width_of_obstruction _ _ ho,
    graph_square_upper A D n hd hA hD⟩

/-- Negation of the exact universal proposition from PR 135907. -/
theorem not_universalLowerBound : ¬ OMA.S_mo_233102.UniversalLowerBound :=
  not_universal_of_unbounded_graph unbounded_graph_examples

end MO233102

/-! The literal negation of the type of upstream `main`. -/

namespace OMA.S_mo_233102

theorem not_main : ¬ (
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 X Y : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) (n : ℕ),
        c * kolmogorovWidth n T ≤ kolmogorovWidth (2 * n) (T.prodMap T)) :=
  MO233102.not_universalLowerBound

end OMA.S_mo_233102

#print axioms OMA.S_mo_233102.not_main
