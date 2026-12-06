import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Abrikosov prism product infimum: variational bridge

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Requested source: Abrikosov v2, DOI 10.5281/zenodo.24890076, Theorem 10.1.
The v2 manuscript, p. 26, Theorem 10.1 and (10.2), was inspected. The formalization concerns only the product-infimum
identity specified in the request, not the classification of minimizers.

This file uses actual Bochner integrals for real-valued functions, the
Lebesgue measure restricted to (0,T), and the real conditional infimum.
It does not construct Sobolev configuration spaces or establish Fubini,
H¹ slicing, gauge admissibility, integrability of physical densities, or
admissibility of physical constant extensions. Those analytic facts are
explicit hypotheses of the bridge, not results of this file.

In particular the slice integrability hypothesis is essential: the real
Bochner integral in Lean is defined to be zero on nonintegrable functions.
No sign restriction is placed on the planar energy or its infimum.
No minimizer is required in either dimension.

The axiom audit commands below can be rerun with the pinned toolchain.
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace Abrikosov

/-- Lebesgue measure of the actual open height interval. -/
def prismHeightMeasure (T : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) T)

/-- The measure of the whole ambient line under the restricted measure. -/
theorem prismHeightMeasure_univ (T : ℝ) :
    prismHeightMeasure T Set.univ = ENNReal.ofReal T := by
  rw [prismHeightMeasure, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

/-- The restricted Lebesgue measure is finite. -/
instance prismHeightMeasure_isFiniteMeasure (T : ℝ) :
    IsFiniteMeasure (prismHeightMeasure T) := by
  constructor
  rw [prismHeightMeasure_univ]
  exact ENNReal.ofReal_lt_top

/-- Integrating a constant across a positive finite height multiplies it by T.
The constant may be negative. -/
theorem prism_height_integral_const (T : ℝ) (hT : 0 < T) (c : ℝ) :
    (∫ _z : ℝ, c ∂(prismHeightMeasure T)) = T * c := by
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    prismHeightMeasure_univ, ENNReal.toReal_ofReal hT.le, smul_eq_mul]

/-- An almost-everywhere lower bound on an integrable slice energy gives
its integrated lower bound. -/
theorem prism_slice_integral_lower_bound (T : ℝ) (hT : 0 < T)
    (m : ℝ) (f : ℝ → ℝ)
    (hf : Integrable f (prismHeightMeasure T))
    (hlower : ∀ᵐ z ∂(prismHeightMeasure T), m ≤ f z) :
    T * m ≤ ∫ z, f z ∂(prismHeightMeasure T) := by
  have hc : Integrable (fun _ : ℝ => m) (prismHeightMeasure T) :=
    integrable_const m
  have hmono : (∫ _z : ℝ, m ∂(prismHeightMeasure T)) ≤
      ∫ z, f z ∂(prismHeightMeasure T) :=
    integral_mono_ae hc hf hlower
  rw [prism_height_integral_const T hT m] at hmono
  exact hmono

/-- The abstract product variational bridge, including the proof that the
prism energy set is nonempty and bounded below.

`A₂` and `A₃` are sets of attainable **finite real** energies. Each prism
energy has an integrable slice-energy representation plus a nonnegative
longitudinal remainder. Every finite planar energy is realized in the
prism after multiplication by T (constant-extension input).

Neither set is assumed to attain its infimum. `A₃.Nonempty` and
`BddBelow A₃` are conclusions, not extra assumptions. -/
theorem prism_product_infimum_with_bounds
    (T : ℝ) (hT : 0 < T) (A₂ A₃ : Set ℝ)
    (h₂ne : A₂.Nonempty) (h₂bd : BddBelow A₂)
    (hslice : ∀ e ∈ A₃, ∃ (f : ℝ → ℝ) (r : ℝ),
      Integrable f (prismHeightMeasure T) ∧
      (∀ᵐ z ∂(prismHeightMeasure T), sInf A₂ ≤ f z) ∧
      0 ≤ r ∧ e = (∫ z, f z ∂(prismHeightMeasure T)) + r)
    (hlift : ∀ e ∈ A₂, T * e ∈ A₃) :
    A₃.Nonempty ∧ BddBelow A₃ ∧ sInf A₃ = T * sInf A₂ := by
  have h₃ne : A₃.Nonempty := by
    obtain ⟨e, he⟩ := h₂ne
    exact ⟨T * e, hlift e he⟩
  have hlower : ∀ e ∈ A₃, T * sInf A₂ ≤ e := by
    intro e he
    obtain ⟨f, r, hf, hfae, hr, heq⟩ := hslice e he
    have hInt := prism_slice_integral_lower_bound T hT (sInf A₂) f hf hfae
    calc
      T * sInf A₂ ≤ (∫ z, f z ∂(prismHeightMeasure T)) := hInt
      _ ≤ (∫ z, f z ∂(prismHeightMeasure T)) + r := le_add_of_nonneg_right hr
      _ = e := heq.symm
  have h₃bd : BddBelow A₃ := ⟨T * sInf A₂, hlower⟩
  have hinfLower : T * sInf A₂ ≤ sInf A₃ := le_csInf h₃ne hlower
  -- Use every attainable planar value, not a hypothetical minimizer.
  -- Positivity of T makes division order-preserving.
  have hdiv : sInf A₃ / T ≤ sInf A₂ := by
    apply le_csInf h₂ne
    intro e he
    apply (div_le_iff₀ hT).2
    rw [mul_comm e T]
    exact csInf_le h₃bd (hlift e he)
  have hinfUpper : sInf A₃ ≤ T * sInf A₂ := by
    calc
      sInf A₃ ≤ sInf A₂ * T := (div_le_iff₀ hT).1 hdiv
      _ = T * sInf A₂ := mul_comm _ _
  exact ⟨h₃ne, h₃bd, le_antisymm hinfUpper hinfLower⟩

/-- The requested equality of the real infima. -/
theorem prism_product_infimum
    (T : ℝ) (hT : 0 < T) (A₂ A₃ : Set ℝ)
    (h₂ne : A₂.Nonempty) (h₂bd : BddBelow A₂)
    (hslice : ∀ e ∈ A₃, ∃ (f : ℝ → ℝ) (r : ℝ),
      Integrable f (prismHeightMeasure T) ∧
      (∀ᵐ z ∂(prismHeightMeasure T), sInf A₂ ≤ f z) ∧
      0 ≤ r ∧ e = (∫ z, f z ∂(prismHeightMeasure T)) + r)
    (hlift : ∀ e ∈ A₂, T * e ∈ A₃) :
    sInf A₃ = T * sInf A₂ :=
  (prism_product_infimum_with_bounds T hT A₂ A₃ h₂ne h₂bd hslice hlift).2.2

/-- Configuration-level version, with a genuine integral of the longitudinal
remainder as well. The physical application may take Ω to be the ambient
three-dimensional space with volume restricted to D × (0,T).

The functions `slice` and `lift` represent slicing and constant extension.
The stated admissibility, integrability, decomposition and zero-defect
hypotheses are the outstanding analytic inputs from the physical model.
They are not claimed to follow from abstract configuration types.

The proof derives the a.e. lower bound from admissible slices, and derives
exact T-scaling of every lifted energy from constant slices and a.e. zero
longitudinal density. It does not assume the existence of minimizers. -/
theorem prism_product_infimum_of_slicing
    {P Q Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : ℝ) (hT : 0 < T)
    (A₂ : Set P) (A₃ : Set Q) (E₂ : P → ℝ) (E₃ : Q → ℝ)
    (slice : Q → ℝ → P) (lift : P → Q) (longitudinal : Q → Ω → ℝ)
    (h₂ne : A₂.Nonempty) (h₂bd : BddBelow (E₂ '' A₂))
    (hSliceAdmissible : ∀ u ∈ A₃,
      ∀ᵐ z ∂(prismHeightMeasure T), slice u z ∈ A₂)
    (hSliceIntegrable : ∀ u ∈ A₃,
      Integrable (fun z => E₂ (slice u z)) (prismHeightMeasure T))
    (hLongIntegrable : ∀ u ∈ A₃, Integrable (longitudinal u) μ)
    (hLongNonneg : ∀ u ∈ A₃, ∀ᵐ x ∂μ, 0 ≤ longitudinal u x)
    (hDecomp : ∀ u ∈ A₃, E₃ u =
      (∫ z, E₂ (slice u z) ∂(prismHeightMeasure T)) +
      (∫ x, longitudinal u x ∂μ))
    (hLiftAdmissible : ∀ v ∈ A₂, lift v ∈ A₃)
    (hLiftSlice : ∀ v ∈ A₂,
      ∀ᵐ z ∂(prismHeightMeasure T), slice (lift v) z = v)
    (hLiftLongZero : ∀ v ∈ A₂, ∀ᵐ x ∂μ, longitudinal (lift v) x = 0) :
    (E₃ '' A₃).Nonempty ∧ BddBelow (E₃ '' A₃) ∧
      sInf (E₃ '' A₃) = T * sInf (E₂ '' A₂) := by
  have hEnergy₂ne : (E₂ '' A₂).Nonempty := by
    obtain ⟨v, hv⟩ := h₂ne
    exact ⟨E₂ v, ⟨v, hv, rfl⟩⟩
  apply prism_product_infimum_with_bounds T hT (E₂ '' A₂) (E₃ '' A₃)
    hEnergy₂ne h₂bd
  · rintro e ⟨u, hu, rfl⟩
    refine ⟨(fun z => E₂ (slice u z)), (∫ x, longitudinal u x ∂μ),
      hSliceIntegrable u hu, ?_, ?_, hDecomp u hu⟩
    · filter_upwards [hSliceAdmissible u hu] with z hz
      exact csInf_le h₂bd ⟨slice u z, hz, rfl⟩
    · have hz : Integrable (fun _ : Ω => (0 : ℝ)) μ := integrable_zero Ω ℝ μ
      have hm : (∫ _x : Ω, (0 : ℝ) ∂μ) ≤ (∫ x, longitudinal u x ∂μ) :=
        integral_mono_ae hz (hLongIntegrable u hu) (hLongNonneg u hu)
      simpa only [integral_zero] using hm
  · rintro e ⟨v, hv, rfl⟩
    refine ⟨lift v, hLiftAdmissible v hv, ?_⟩
    have hs : (∫ z, E₂ (slice (lift v) z) ∂(prismHeightMeasure T)) =
        ∫ _z : ℝ, E₂ v ∂(prismHeightMeasure T) := by
      apply integral_congr_ae
      filter_upwards [hLiftSlice v hv] with z hz
      exact congrArg E₂ hz
    have hr : (∫ x, longitudinal (lift v) x ∂μ) = 0 := by
      calc
        (∫ x, longitudinal (lift v) x ∂μ) = ∫ _x : Ω, (0 : ℝ) ∂μ :=
          integral_congr_ae (hLiftLongZero v hv)
        _ = 0 := by simp
    calc
      E₃ (lift v) = (∫ z, E₂ (slice (lift v) z) ∂(prismHeightMeasure T)) +
          (∫ x, longitudinal (lift v) x ∂μ) := hDecomp (lift v) (hLiftAdmissible v hv)
      _ = T * E₂ v := by
        rw [hs, hr, add_zero, prism_height_integral_const T hT (E₂ v)]

end Abrikosov

#print axioms Abrikosov.prismHeightMeasure_univ
#print axioms Abrikosov.prismHeightMeasure_isFiniteMeasure
#print axioms Abrikosov.prism_height_integral_const
#print axioms Abrikosov.prism_slice_integral_lower_bound
#print axioms Abrikosov.prism_product_infimum_with_bounds
#print axioms Abrikosov.prism_product_infimum
#print axioms Abrikosov.prism_product_infimum_of_slicing
