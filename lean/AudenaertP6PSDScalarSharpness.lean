import AudenaertP6PSDSharpABD

/-!
# Audenaert p = 6: sharpness of 30 on actual PSD scalar blocks

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the verified upstream modules in their pinned project first.
The scalar entries are real, but the blocks are actual complex matrices
with index Fin 1, so the example applies to the imported PSD theorem.
The sixth-trace excess is precisely the one used in that theorem.

Status: source candidate, not kernel-checked in this environment.
Lean/Lake is unavailable and download of the toolchain was blocked by DNS.
The commands at the end request the actual kernel dependency reports.
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter

namespace AudenaertP6PSDScalarSharpness

noncomputable section

open AudenaertP4 (frobeniusSq gramExcessRealBlock)
open AudenaertP6EvenBlockTraceSplit (diagPart offPart)
open AudenaertP6PSDSharpABD (psd_block_six_excess_ge_thirty_ABD)

local notation "M₁" => Matrix (Fin 1) (Fin 1) ℂ
local notation "M₂" => Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ

private theorem realBlock_one : gramExcessRealBlock 1 = (1 : M₁) := by
  apply Matrix.ext
  intro i j
  have hij : i = j := Subsingleton.elim _ _
  simp [gramExcessRealBlock, Matrix.one_apply, hij]

private theorem realBlock_zero : gramExcessRealBlock 0 = (0 : M₁) := by
  apply Matrix.ext
  intro i j
  simp [gramExcessRealBlock]

private theorem realBlock_adjoint (a : ℝ) :
    (gramExcessRealBlock a)ᴴ = gramExcessRealBlock a := by
  apply Matrix.ext
  intro i j
  simp [gramExcessRealBlock, Matrix.conjTranspose_apply, Complex.star_def]

private theorem realBlock_add (a b : ℝ) :
    gramExcessRealBlock a + gramExcessRealBlock b =
      gramExcessRealBlock (a + b) := by
  apply Matrix.ext
  intro i j
  simp [gramExcessRealBlock, Matrix.add_apply, Complex.ofReal_add]

private theorem realBlock_mul (a b : ℝ) :
    gramExcessRealBlock a * gramExcessRealBlock b =
      gramExcessRealBlock (a * b) := by
  apply Matrix.ext
  intro i j
  simp [gramExcessRealBlock, Matrix.mul_apply, Complex.ofReal_mul]

/-- The actual full complex block matrix with A = D = 1 and B = t. -/
def scalarPSDMatrix (t : ℝ) : M₂ :=
  Matrix.fromBlocks (1 : M₁) (gramExcessRealBlock t)
    (gramExcessRealBlock t)ᴴ (1 : M₁)

/-- Precisely the real sixth-trace excess in the imported PSD theorem. -/
def scalarPSDExcess (t : ℝ) : ℝ :=
  (Matrix.trace (scalarPSDMatrix t ^ 6)).re -
    (Matrix.trace ((diagPart (1 : M₁) (1 : M₁)) ^ 6)).re -
    (Matrix.trace ((offPart (gramExcessRealBlock t)) ^ 6)).re

/-- A symmetric scalar block, used only to compute actual sixth traces. -/
private def symmetricBlock (a b : ℝ) : M₂ :=
  Matrix.fromBlocks (gramExcessRealBlock a) (gramExcessRealBlock b)
    (gramExcessRealBlock b) (gramExcessRealBlock a)

private theorem symmetricBlock_mul (a b c d : ℝ) :
    symmetricBlock a b * symmetricBlock c d =
      symmetricBlock (a*c+b*d) (a*d+b*c) := by
  simp only [symmetricBlock, Matrix.fromBlocks_multiply, realBlock_mul,
    realBlock_add, add_comm (b*c) (a*d), add_comm (b*d) (a*c)]

private theorem symmetricBlock_trace_re (a b : ℝ) :
    (Matrix.trace (symmetricBlock a b)).re = 2*a := by
  simp [symmetricBlock, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_sum_type, gramExcessRealBlock] <;> ring

private theorem symmetricBlock_six_trace_re (a b : ℝ) :
    (Matrix.trace (symmetricBlock a b ^ 6)).re =
      2*(a^6 + 15*a^4*b^2 + 15*a^2*b^4 + b^6) := by
  let H := symmetricBlock a b
  have hpow : H^6 = H*H*H*H*H*H := by
    calc
      H^6 = H^5 * H := pow_succ H 5
      _ = _ := by rw [pow_succ H 4, pow_succ H 3, pow_succ H 2, pow_two]
  change (Matrix.trace (H^6)).re = _
  rw [hpow]
  dsimp only [H]
  simp only [symmetricBlock_mul, symmetricBlock_trace_re] <;> ring

/-- The full matrix, not just its two diagonal blocks, is PSD, including t=1.
The explicit complex Gram factor is [[1,t],[0,sqrt(1-t^2)]]. -/
theorem scalarPSDMatrix_posSemidef (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (scalarPSDMatrix t).PosSemidef := by
  have hr : 0 ≤ 1-t^2 := by
    nlinarith only [ht1, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  let r : ℝ := Real.sqrt (1-t^2)
  have hr2 : r*r = 1-t^2 := by
    simpa only [r, pow_two] using Real.sq_sqrt hr
  have hd : t*t+r*r = 1 := by rw [hr2]; ring
  let C : M₂ := Matrix.fromBlocks (gramExcessRealBlock 1)
    (gramExcessRealBlock t) (gramExcessRealBlock 0) (gramExcessRealBlock r)
  have hC : Cᴴ*C = scalarPSDMatrix t := by
    simp only [C, scalarPSDMatrix, Matrix.fromBlocks_conjTranspose,
      realBlock_adjoint, Matrix.fromBlocks_multiply, realBlock_mul,
      realBlock_add]
    simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add,
      hd, realBlock_one]
  rw [← hC]
  exact Matrix.posSemidef_conjTranspose_mul_self C

/-- Exact excess for the same complex block matrix as in the general bound. -/
theorem scalarPSDExcess_exact (t : ℝ) :
    scalarPSDExcess t = 30*t^2*(1+t^2) := by
  have hH : scalarPSDMatrix t = symmetricBlock 1 t := by
    simp only [scalarPSDMatrix, symmetricBlock, realBlock_adjoint, realBlock_one]
  have hX : diagPart (1 : M₁) (1 : M₁) = symmetricBlock 1 0 := by
    simp only [diagPart, symmetricBlock, realBlock_one, realBlock_zero]
  have hY : offPart (gramExcessRealBlock t) = symmetricBlock 0 t := by
    simp only [offPart, symmetricBlock, realBlock_adjoint, realBlock_zero]
  rw [scalarPSDExcess, hH, hX, hY]
  simp only [symmetricBlock_six_trace_re] <;> ring

/-- The denominator in the ratio is the original Frobenius square of ABD. -/
theorem scalarABD_frobeniusSq (t : ℝ) :
    frobeniusSq ((1 : M₁) * gramExcessRealBlock t * (1 : M₁)) = t^2 := by
  simp [frobeniusSq, gramExcessRealBlock, Complex.normSq_apply, pow_two]

/-- Actual ratio E_6 / ||ABD||_F^2, for nonzero real t. -/
theorem scalarPSDRatio_exact (t : ℝ) (ht : t ≠ 0) :
    scalarPSDExcess t /
      frobeniusSq ((1 : M₁) * gramExcessRealBlock t * (1 : M₁)) =
        30*(1+t^2) := by
  rw [scalarPSDExcess_exact, scalarABD_frobeniusSq]
  field_simp [ht] <;> ring

/-- Limit of the actual ratio along the positive PSD parameter interval. -/
theorem scalarPSDRatio_tendsto_thirty :
    Tendsto (fun t : ℝ => scalarPSDExcess t /
      frobeniusSq ((1 : M₁) * gramExcessRealBlock t * (1 : M₁)))
      (𝓝[Set.Ioc (0 : ℝ) 1] (0 : ℝ)) (𝓝 (30 : ℝ)) := by
  have hc : Continuous (fun t : ℝ => 30*(1+t^2)) := by fun_prop
  have hc0 : ContinuousAt (fun t : ℝ => 30*(1+t^2)) 0 := hc.continuousAt
  have hlim : Tendsto (fun t : ℝ => 30*(1+t^2)) (𝓝 (0 : ℝ)) (𝓝 (30 : ℝ)) := by
    simpa using hc0.tendsto
  have hlim' := hlim.mono_left
    (nhdsWithin_le_nhds : 𝓝[Set.Ioc (0 : ℝ) 1] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hmem : ∀ᶠ t : ℝ in 𝓝[Set.Ioc (0 : ℝ) 1] (0 : ℝ),
      t ∈ Set.Ioc (0 : ℝ) 1 := self_mem_nhdsWithin
  refine Tendsto.congr' ?_ hlim'
  filter_upwards [hmem] with t ht
  exact (scalarPSDRatio_exact t (ne_of_gt ht.1)).symm

/-- Every larger proposed coefficient fails at an explicit positive t < 1.
This avoids any dependence on an informal limiting argument for sharpness. -/
theorem scalarPSD_counterexample_to_larger (c : ℝ) (hc : 30 < c) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (scalarPSDMatrix t).PosSemidef ∧
      scalarPSDExcess t < c *
        frobeniusSq ((1 : M₁) * gramExcessRealBlock t * (1 : M₁)) := by
  let t : ℝ := min (1/2) ((c-30)/60)
  have ht : 0 < t := lt_min (by norm_num) (by linarith only [hc])
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htgap : t ≤ (c-30)/60 := min_le_right _ _
  have ht2 : t^2 ≤ t := by
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hcoeff : 30*(1+t^2) < c := by
    linarith only [hc, htgap, ht2]
  refine ⟨t, ht, ht1, scalarPSDMatrix_posSemidef t ht.le ht1, ?_⟩
  rw [scalarPSDExcess_exact, scalarABD_frobeniusSq]
  calc
    30*t^2*(1+t^2) = (30*(1+t^2))*t^2 := by ring
    _ < c*t^2 := mul_lt_mul_of_pos_right hcoeff (pow_pos ht 2)

/-- On this scalar family the imported PSD lower bound has best coefficient 30.
The counterexamples are genuine instances of the full complex PSD theorem. -/
theorem scalarPSD_sharp_constant :
    IsGreatest {c : ℝ | ∀ t : ℝ, 0 < t → t ≤ 1 →
      c * frobeniusSq ((1 : M₁) * gramExcessRealBlock t * (1 : M₁)) ≤
        scalarPSDExcess t} (30 : ℝ) := by
  constructor
  · intro t ht ht1
    have hPSD := scalarPSDMatrix_posSemidef t ht.le ht1
    exact psd_block_six_excess_ge_thirty_ABD (1 : M₁)
      (gramExcessRealBlock t) (1 : M₁) hPSD
  · intro c hc
    by_contra! hlarge
    obtain ⟨t, ht, ht1, _hPSD, hbad⟩ := scalarPSD_counterexample_to_larger c hlarge
    exact (not_lt_of_ge (hc t ht ht1)) hbad

end
end AudenaertP6PSDScalarSharpness

#print axioms AudenaertP6PSDSharpABD.psd_block_six_excess_ge_thirty_ABD
#print axioms AudenaertP6PSDScalarSharpness.scalarPSDMatrix_posSemidef
#print axioms AudenaertP6PSDScalarSharpness.scalarPSDExcess_exact
#print axioms AudenaertP6PSDScalarSharpness.scalarABD_frobeniusSq
#print axioms AudenaertP6PSDScalarSharpness.scalarPSDRatio_exact
#print axioms AudenaertP6PSDScalarSharpness.scalarPSDRatio_tendsto_thirty
#print axioms AudenaertP6PSDScalarSharpness.scalarPSD_counterexample_to_larger
#print axioms AudenaertP6PSDScalarSharpness.scalarPSD_sharp_constant
