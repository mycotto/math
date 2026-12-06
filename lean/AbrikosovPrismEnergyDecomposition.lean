import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abrikosov prism energy decomposition, equation (10.2)

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Requested reference: Abrikosov v2, DOI 10.5281/zenodo.24890076, §10.
The DOI landing page was inaccessible in the delivery session. The related
manuscript `Abrikosov_Triangular_States_Ma_Yicen 3(1).pdf`, p. 26,
was inspected: equations (10.1) and (10.2) specify the decomposition below.
Exact version identity with the DOI was not independently established.

The plane is represented by two real coordinates; a prism point is (x', z).
All integrals are real Bochner integrals for actual restricted Lebesgue
measures. `Measure.prod_restrict` identifies the product of the restrictions
with the restriction of ambient product volume to D × (0,T).

The only analytic inputs are integrability of the planar and longitudinal
volume densities and, in the general lemma, their a.e. pointwise splitting
of the total density. Fubini supplies a.e. slice integrability, integrability
of the slice energy, and the iterated integral identity. No integral
energy decomposition is assumed. The concrete specialization proves the
pointwise splitting itself by algebra and proves nonnegativity of the
longitudinal term. The given component fields stand for ψ, D_j ψ and B_j;
this file does not construct their Sobolev derivatives, identify B = curl A,
prove admissibility of H¹ slices, or establish any gauge classification.

The parameter m₂ can be any finite real number (in particular the planar
energy infimum); its attainment and sign are irrelevant to (10.2).

Validation: independently compiled with the pinned Lean and Mathlib toolchain.
The axiom audit commands below can be rerun.
-/

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Abrikosov

abbrev PrismPlane := ℝ × ℝ
abbrev PrismPoint := PrismPlane × ℝ

/-- Two-dimensional Lebesgue measure restricted to D. -/
abbrev prismPlanarVolume (D : Set PrismPlane) : Measure PrismPlane :=
  (volume : Measure PrismPlane).restrict D

/-- One-dimensional Lebesgue measure restricted to the open height interval.
This is definitionally the height measure in the product-infimum bridge. -/
abbrev prismHeightVolume (T : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)

/-- Actual product of the two restricted Lebesgue measures. -/
abbrev prismVolume (D : Set PrismPlane) (T : ℝ) : Measure PrismPoint :=
  (prismPlanarVolume D).prod (prismHeightVolume T)

/-- The product of the restrictions is the ambient Lebesgue restriction
on the geometric prism, not an independently postulated measure. -/
theorem prismVolume_eq_restrict (D : Set PrismPlane) (T : ℝ) :
    prismVolume D T =
      (volume : Measure PrismPoint).restrict (D ×ˢ Ioo (0 : ℝ) T) := by
  change ((volume : Measure PrismPlane).restrict D).prod
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)) =
    ((volume : Measure PrismPlane).prod (volume : Measure ℝ)).restrict
      (D ×ˢ Ioo (0 : ℝ) T)
  exact Measure.prod_restrict D (Ioo (0 : ℝ) T)

/-- The mass of the restricted height measure. -/
theorem prismHeightVolume_univ (T : ℝ) :
    prismHeightVolume T univ = ENNReal.ofReal T := by
  change (volume : Measure ℝ).restrict (Ioo (0 : ℝ) T) univ = ENNReal.ofReal T
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

/-- Finite height gives a finite measure, with no positivity needed here. -/
theorem prismHeightVolume_finite (T : ℝ) : IsFiniteMeasure (prismHeightVolume T) := by
  constructor
  rw [prismHeightVolume_univ]
  exact ENNReal.ofReal_lt_top

/-- A constant integrates to T times that constant, including negative c. -/
theorem prismHeightVolume_integral_const (T : ℝ) (hT : 0 < T) (c : ℝ) :
    (∫ _z : ℝ, c ∂(prismHeightVolume T)) = T * c := by
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    prismHeightVolume_univ, ENNReal.toReal_ofReal hT.le, smul_eq_mul]

/-- The horizontal slice energy E_z, defined by a genuine planar integral. -/
def prismSliceEnergy (D : Set PrismPlane) (f : PrismPoint → ℝ) (z : ℝ) : ℝ :=
  ∫ x : PrismPlane, f (x, z) ∂(prismPlanarVolume D)

/-- The total prism energy, defined by a genuine volume integral. -/
def prismEnergy (D : Set PrismPlane) (T : ℝ) (f : PrismPoint → ℝ) : ℝ :=
  ∫ x : PrismPoint, f x ∂(prismVolume D T)

/-- Fubini supplies both integrability conclusions and the iterated integral
formula from product integrability, not from a slicing assumption. -/
theorem prism_slice_fubini (D : Set PrismPlane) (T : ℝ) (f : PrismPoint → ℝ)
    (hf : Integrable f (prismVolume D T)) :
    (∀ᵐ z ∂(prismHeightVolume T), Integrable (fun x : PrismPlane => f (x, z))
      (prismPlanarVolume D)) ∧
    Integrable (prismSliceEnergy D f) (prismHeightVolume T) ∧
    prismEnergy D T f = ∫ z, prismSliceEnergy D f z ∂(prismHeightVolume T) := by
  have hslice : ∀ᵐ z ∂(prismHeightVolume T), Integrable
      (fun x : PrismPlane => f (x, z)) (prismPlanarVolume D) :=
    hf.prod_left_ae
  have hint : Integrable (prismSliceEnergy D f) (prismHeightVolume T) :=
    hf.integral_prod_right
  refine ⟨hslice, hint, ?_⟩
  exact integral_prod_symm f hf

/-- Total density integrability follows from integrability of the two
parts and their a.e. pointwise equality. -/
theorem prism_total_integrable (D : Set PrismPlane) (T : ℝ)
    (total planar longitudinal : PrismPoint → ℝ)
    (hp : Integrable planar (prismVolume D T))
    (hl : Integrable longitudinal (prismVolume D T))
    (hsplit : total =ᵐ[prismVolume D T] (fun x => planar x + longitudinal x)) :
    Integrable total (prismVolume D T) := by
  have hadd : Integrable (fun x => planar x + longitudinal x) (prismVolume D T) := hp.add hl
  exact hadd.congr hsplit.symm

/-- Equation (10.2) for integrable densities with an a.e. pointwise splitting.
No equality between energy integrals is supplied as a hypothesis. -/
theorem prism_energy_decomposition_ae (D : Set PrismPlane) (T : ℝ) (hT : 0 < T)
    (m₂ : ℝ) (total planar longitudinal : PrismPoint → ℝ)
    (hp : Integrable planar (prismVolume D T))
    (hl : Integrable longitudinal (prismVolume D T))
    (hsplit : total =ᵐ[prismVolume D T] (fun x => planar x + longitudinal x)) :
    prismEnergy D T total - T * m₂ =
      (∫ z, (prismSliceEnergy D planar z - m₂) ∂(prismHeightVolume T)) +
        prismEnergy D T longitudinal := by
  letI : IsFiniteMeasure (prismHeightVolume T) := prismHeightVolume_finite T
  have hc : Integrable (fun _ : ℝ => m₂) (prismHeightVolume T) := integrable_const m₂
  obtain ⟨_, hs, hfubini⟩ := prism_slice_fubini D T planar hp
  have hsum : prismEnergy D T total =
      prismEnergy D T planar + prismEnergy D T longitudinal := by
    unfold prismEnergy
    calc
      (∫ x : PrismPoint, total x ∂(prismVolume D T)) =
          ∫ x : PrismPoint, (planar x + longitudinal x) ∂(prismVolume D T) :=
        integral_congr_ae hsplit
      _ = (∫ x : PrismPoint, planar x ∂(prismVolume D T)) +
          (∫ x : PrismPoint, longitudinal x ∂(prismVolume D T)) :=
        integral_add hp hl
  have hsub : (∫ z, (prismSliceEnergy D planar z - m₂) ∂(prismHeightVolume T)) =
      (∫ z, prismSliceEnergy D planar z ∂(prismHeightVolume T)) - T * m₂ := by
    rw [integral_sub hs hc, prismHeightVolume_integral_const T hT m₂]
  rw [hsum, hfubini, hsub]
  ring

/-- Pointwise splitting only on the geometric prism suffices. Values of the
ambient representatives outside the prism do not enter the argument. -/
theorem prism_energy_decomposition (D : Set PrismPlane) (hD : MeasurableSet D)
    (T : ℝ) (hT : 0 < T) (m₂ : ℝ)
    (total planar longitudinal : PrismPoint → ℝ)
    (hp : Integrable planar (prismVolume D T))
    (hl : Integrable longitudinal (prismVolume D T))
    (hsplit : ∀ x ∈ D ×ˢ Ioo (0 : ℝ) T, total x = planar x + longitudinal x) :
    prismEnergy D T total - T * m₂ =
      (∫ z, (prismSliceEnergy D planar z - m₂) ∂(prismHeightVolume T)) +
        prismEnergy D T longitudinal := by
  apply prism_energy_decomposition_ae D T hT m₂ total planar longitudinal hp hl
  rw [prismVolume_eq_restrict]
  exact ae_restrict_of_forall_mem (hD.prod measurableSet_Ioo) hsplit

/-! ## Concrete Ginzburg–Landau component densities -/

/-- V₀(ψ) plus the horizontal kinetic and axial magnetic terms. -/
def prismPlanarDensity (κ h : ℝ) (ψ d₁ d₂ : PrismPoint → ℂ)
    (b₃ : PrismPoint → ℝ) (x : PrismPoint) : ℝ :=
  ‖d₁ x‖ ^ 2 + ‖d₂ x‖ ^ 2 - ‖ψ x‖ ^ 2 + ‖ψ x‖ ^ 4 / 2 +
    κ ^ 2 * (b₃ x - h) ^ 2

/-- |D₃ ψ|² + κ² |B_perp|². The last squared Euclidean magnitude
is explicitly b₁²+b₂², not the sup norm on a Lean product type. -/
def prismLongitudinalDensity (κ : ℝ) (d₃ : PrismPoint → ℂ)
    (b₁ b₂ : PrismPoint → ℝ) (x : PrismPoint) : ℝ :=
  ‖d₃ x‖ ^ 2 + κ ^ 2 * (b₁ x ^ 2 + b₂ x ^ 2)

/-- Three-dimensional density in (10.1), expressed in real components
of the magnetic field and complex covariant-derivative component values. -/
def prismTotalDensity (κ h : ℝ) (ψ d₁ d₂ d₃ : PrismPoint → ℂ)
    (b₁ b₂ b₃ : PrismPoint → ℝ) (x : PrismPoint) : ℝ :=
  ‖d₁ x‖ ^ 2 + ‖d₂ x‖ ^ 2 + ‖d₃ x‖ ^ 2 - ‖ψ x‖ ^ 2 + ‖ψ x‖ ^ 4 / 2 +
    κ ^ 2 * (b₁ x ^ 2 + b₂ x ^ 2 + (b₃ x - h) ^ 2)

/-- The concrete pointwise splitting of (10.1) is an algebraic identity. -/
theorem prism_density_split (κ h : ℝ) (ψ d₁ d₂ d₃ : PrismPoint → ℂ)
    (b₁ b₂ b₃ : PrismPoint → ℝ) (x : PrismPoint) :
    prismTotalDensity κ h ψ d₁ d₂ d₃ b₁ b₂ b₃ x =
      prismPlanarDensity κ h ψ d₁ d₂ b₃ x +
        prismLongitudinalDensity κ d₃ b₁ b₂ x := by
  unfold prismTotalDensity prismPlanarDensity prismLongitudinalDensity
  ring

/-- The longitudinal density is pointwise nonnegative, even without
requiring κ > 0. -/
theorem prism_longitudinal_density_nonneg (κ : ℝ) (d₃ : PrismPoint → ℂ)
    (b₁ b₂ : PrismPoint → ℝ) (x : PrismPoint) :
    0 ≤ prismLongitudinalDensity κ d₃ b₁ b₂ x := by
  unfold prismLongitudinalDensity
  positivity

/-- The longitudinal integral is nonnegative. -/
theorem prism_longitudinal_energy_nonneg (D : Set PrismPlane) (T κ : ℝ)
    (d₃ : PrismPoint → ℂ) (b₁ b₂ : PrismPoint → ℝ) :
    0 ≤ prismEnergy D T (prismLongitudinalDensity κ d₃ b₁ b₂) := by
  unfold prismEnergy
  apply integral_nonneg_of_ae
  exact Filter.Eventually.of_forall (prism_longitudinal_density_nonneg κ d₃ b₁ b₂)

/-- Concrete equation (10.2) and nonnegativity of the longitudinal energy.
Only integrability of the two density parts is needed as analytic input;
the pointwise splitting and the Fubini integral identity are proved above.
This is not a theorem about H¹ slice admissibility or gauges. -/
theorem prism_energy_decomposition_gl (D : Set PrismPlane) (T : ℝ) (hT : 0 < T)
    (κ h m₂ : ℝ) (ψ d₁ d₂ d₃ : PrismPoint → ℂ) (b₁ b₂ b₃ : PrismPoint → ℝ)
    (hp : Integrable (prismPlanarDensity κ h ψ d₁ d₂ b₃) (prismVolume D T))
    (hl : Integrable (prismLongitudinalDensity κ d₃ b₁ b₂) (prismVolume D T)) :
    (prismEnergy D T (prismTotalDensity κ h ψ d₁ d₂ d₃ b₁ b₂ b₃) - T * m₂ =
      (∫ z, (prismSliceEnergy D (prismPlanarDensity κ h ψ d₁ d₂ b₃) z - m₂)
        ∂(prismHeightVolume T)) +
      prismEnergy D T (prismLongitudinalDensity κ d₃ b₁ b₂)) ∧
    0 ≤ prismEnergy D T (prismLongitudinalDensity κ d₃ b₁ b₂) := by
  constructor
  · apply prism_energy_decomposition_ae D T hT m₂
        (prismTotalDensity κ h ψ d₁ d₂ d₃ b₁ b₂ b₃)
        (prismPlanarDensity κ h ψ d₁ d₂ b₃)
        (prismLongitudinalDensity κ d₃ b₁ b₂) hp hl
    exact Filter.Eventually.of_forall (prism_density_split κ h ψ d₁ d₂ d₃ b₁ b₂ b₃)
  · exact prism_longitudinal_energy_nonneg D T κ d₃ b₁ b₂

end Abrikosov

#print axioms Abrikosov.prismVolume_eq_restrict
#print axioms Abrikosov.prismHeightVolume_univ
#print axioms Abrikosov.prismHeightVolume_finite
#print axioms Abrikosov.prismHeightVolume_integral_const
#print axioms Abrikosov.prism_slice_fubini
#print axioms Abrikosov.prism_total_integrable
#print axioms Abrikosov.prism_energy_decomposition_ae
#print axioms Abrikosov.prism_energy_decomposition
#print axioms Abrikosov.prism_density_split
#print axioms Abrikosov.prism_longitudinal_density_nonneg
#print axioms Abrikosov.prism_longitudinal_energy_nonneg
#print axioms Abrikosov.prism_energy_decomposition_gl
