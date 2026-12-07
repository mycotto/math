import AbrikosovCovariantKineticPullback
import AbrikosovCurlMagneticSetIntegral

/-!
# Classical planar Ginzburg–Landau energy under linear pullback

Abrikosov v2, Theorem 12.1: classical two-dimensional energy identity only.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The plane, canonical Lebesgue volume, standard column matrix M of S,
actual real Frechet derivatives, complex covariant gradient, and curl
are those of the supplied prerequisite modules. Put d = det M, K = M Mᵀ,
ψ' = ψ ∘ S, A' = Sᵀ (A ∘ S), and Ω' = S⁻¹ Ω.

The potential is V₀(ψ) = -|ψ|² + |ψ|⁴/2. The result is the single
Bochner set-integral identity

  G_{K,κ,h}(Ω;ψ,A) = |d| G_{iso,κ/d,dh}(Ω';ψ',A').

The determinant in dh is signed; the Jacobian is absolute. No positivity
of d is required. Original kinetic, potential, and unweighted magnetic
densities are separately IntegrableOn Ω. Both fields are differentiable
at every point of Ω (not necessarily outside Ω). Integrability of the
transformed terms and both total densities is derived, not assumed.

This is a classical fixed-configuration identity. It makes no assertion
about weak derivatives, Sobolev admissible classes, infima, or optimality.
Source candidate: not kernel-compiled in the delivery environment.
-/

open MeasureTheory

noncomputable section

namespace Abrikosov

/-- Actual GL potential density in the normalization of the manuscript. -/
def classicalPlanarGLPotential (ψ : PullbackPlane → ℂ) : PullbackPlane → ℝ :=
  fun x => -(‖ψ x‖ ^ 2) + ‖ψ x‖ ^ 4 / 2

/-- The unweighted magnetic density, using the actual classical curl. -/
def classicalPlanarMagneticDensity (A : PullbackPlane → PullbackPlane)
    (h : ℝ) : PullbackPlane → ℝ :=
  fun x => (planarCurl A x - h) ^ 2

/-- The actual anisotropic three-term energy density. -/
def classicalPlanarAnisotropicEnergyDensity
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane) :
    PullbackPlane → ℝ :=
  fun x => planarAnisotropicKineticDensity K (planarCovariantGradient ψ A) x +
    classicalPlanarGLPotential ψ x + κ ^ 2 * classicalPlanarMagneticDensity A h x

/-- The actual isotropic three-term energy density. -/
def classicalPlanarIsotropicEnergyDensity (κ h : ℝ)
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane) :
    PullbackPlane → ℝ :=
  fun x => planarIsotropicKineticDensity (planarCovariantGradient ψ A) x +
    classicalPlanarGLPotential ψ x + κ ^ 2 * classicalPlanarMagneticDensity A h x

/-- Potential integrability on the transformed region is a consequence of
    potential integrability on the original region. -/
theorem classical_planar_potential_integrableOn
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (ψ : PullbackPlane → ℂ) (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hV : IntegrableOn (classicalPlanarGLPotential ψ) Ω
      (volume : Measure PullbackPlane)) :
    IntegrableOn (classicalPlanarGLPotential (fun x : PullbackPlane => ψ (S x)))
      ((fun x : PullbackPlane => S x) ⁻¹' Ω) (volume : Measure PullbackPlane) :=
  planar_integrableOn_comp_linearEquiv S Ω hΩ (classicalPlanarGLPotential ψ) hV

/-- Actual GL potential set-integral change of variables, in the original
    coordinate direction. No differentiability of ψ is used in this step. -/
theorem classical_planar_potential_setIntegral_physical
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (ψ : PullbackPlane → ℂ) (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hV : IntegrableOn (classicalPlanarGLPotential ψ) Ω
      (volume : Measure PullbackPlane)) :
    (∫ y in Ω, classicalPlanarGLPotential ψ y ∂(volume : Measure PullbackPlane)) =
      |(pullbackColumnMatrix S.toContinuousLinearMap).det| *
        (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
          classicalPlanarGLPotential (fun z : PullbackPlane => ψ (S z)) x
            ∂(volume : Measure PullbackPlane)) := by
  have hd : |(pullbackColumnMatrix S.toContinuousLinearMap).det| ≠ 0 :=
    ne_of_gt (abs_pos.mpr (planar_jacobian_det_ne_zero S))
  change (∫ y in Ω, classicalPlanarGLPotential ψ y ∂(volume : Measure PullbackPlane)) =
    |(pullbackColumnMatrix S.toContinuousLinearMap).det| *
      (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
        classicalPlanarGLPotential ψ (S x) ∂(volume : Measure PullbackPlane))
  rw [planar_setIntegral_comp_linearEquiv S Ω hΩ (classicalPlanarGLPotential ψ) hV,
    ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

/-- The coefficient needed when combining the magnetic set-integral
    formula with the common absolute Jacobian. Both signs of d work. -/
theorem classical_planar_magnetic_coefficient (κ d : ℝ) (hd : d ≠ 0) :
    |d| * (κ / d) ^ 2 * |d| = κ ^ 2 := by
  calc
    |d| * (κ / d) ^ 2 * |d| = (κ / d) ^ 2 * |d| ^ 2 := by ring
    _ = κ ^ 2 := by
      rw [sq_abs]
      field_simp [hd] <;> ring

/-- The full fixed-configuration energy identity, together with actual
    integrability of both total energy densities. The proof combines
    the existing kinetic and magnetic set-integral theorems with the
    GL potential set-integral theorem above. -/
theorem classical_planar_energy_pullback_with_integrability
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hψ : ∀ y ∈ Ω, DifferentiableAt ℝ ψ y)
    (hA : ∀ y ∈ Ω, DifferentiableAt ℝ A y)
    (hKin : IntegrableOn
      (planarAnisotropicKineticDensity K (planarCovariantGradient ψ A))
      Ω (volume : Measure PullbackPlane))
    (hV : IntegrableOn (classicalPlanarGLPotential ψ) Ω
      (volume : Measure PullbackPlane))
    (hMag : IntegrableOn (classicalPlanarMagneticDensity A h) Ω
      (volume : Measure PullbackPlane)) :
    let d := (pullbackColumnMatrix S.toContinuousLinearMap).det
    let Ω' := (fun x : PullbackPlane => S x) ⁻¹' Ω
    let ψ' := fun x : PullbackPlane => ψ (S x)
    let A' := linearPullback S.toContinuousLinearMap A
    IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h ψ A)
        Ω (volume : Measure PullbackPlane) ∧
      IntegrableOn (classicalPlanarIsotropicEnergyDensity (κ / d) (d * h) ψ' A')
        Ω' (volume : Measure PullbackPlane) ∧
      (∫ y in Ω, classicalPlanarAnisotropicEnergyDensity K κ h ψ A y
        ∂(volume : Measure PullbackPlane)) =
        |d| * (∫ x in Ω',
          classicalPlanarIsotropicEnergyDensity (κ / d) (d * h) ψ' A' x
            ∂(volume : Measure PullbackPlane)) := by
  dsimp only
  let d : ℝ := (pullbackColumnMatrix S.toContinuousLinearMap).det
  let Ω' : Set PullbackPlane := (fun x : PullbackPlane => S x) ⁻¹' Ω
  let ψ' : PullbackPlane → ℂ := fun x => ψ (S x)
  let A' : PullbackPlane → PullbackPlane := linearPullback S.toContinuousLinearMap A
  let μ : Measure PullbackPlane := (volume : Measure PullbackPlane).restrict Ω
  let ν : Measure PullbackPlane := (volume : Measure PullbackPlane).restrict Ω'
  let k₀ := planarAnisotropicKineticDensity K (planarCovariantGradient ψ A)
  let v₀ := classicalPlanarGLPotential ψ
  let m₀ := classicalPlanarMagneticDensity A h
  let k₁ := planarIsotropicKineticDensity (planarCovariantGradient ψ' A')
  let v₁ := classicalPlanarGLPotential ψ'
  let m₁ := classicalPlanarMagneticDensity A' (d * h)
  have hd : d ≠ 0 := planar_jacobian_det_ne_zero S
  have hfield : (d * h) / d = h := by field_simp [hd] <;> ring
  -- Use the magnetic theorem with the signed transformed field b = d*h.
  have hMagInput : IntegrableOn
      (fun y : PullbackPlane => (planarCurl A y - (d * h) / d) ^ 2)
      Ω (volume : Measure PullbackPlane) := by
    rw [hfield]
    exact hMag
  -- Derive the three transformed integrabilities from the source terms.
  have hk₀ : Integrable k₀ μ := hKin
  have hv₀ : Integrable v₀ μ := hV
  have hm₀ : Integrable m₀ μ := hMag
  have hk₁ : Integrable k₁ ν :=
    covariant_kinetic_integrableOn S K ψ A hK Ω hΩ hψ hKin
  have hv₁ : Integrable v₁ ν :=
    classical_planar_potential_integrableOn S ψ Ω hΩ hV
  have hm₁ : Integrable m₁ ν :=
    curl_magnetic_integrableOn S A (d * h) Ω hΩ hA hMagInput
  -- The component identities, all for genuine restricted Lebesgue measures.
  have hIk : (∫ y, k₀ y ∂μ) = |d| * (∫ x, k₁ x ∂ν) :=
    covariant_kinetic_setIntegral_physical S K ψ A hK Ω hΩ hψ hKin
  have hIv : (∫ y, v₀ y ∂μ) = |d| * (∫ x, v₁ x ∂ν) :=
    classical_planar_potential_setIntegral_physical S ψ Ω hΩ hV
  have hIm : (∫ x, m₁ x ∂ν) = |d| * (∫ y, m₀ y ∂μ) := by
    have H := curl_magnetic_setIntegral S A (d * h) Ω hΩ hA hMagInput
    change (∫ x, m₁ x ∂ν) =
      |d| * (∫ y, (planarCurl A y - (d * h) / d) ^ 2 ∂μ) at H
    rw [hfield] at H
    exact H
  -- Integrability is explicit before applying Bochner linearity.
  have hkv₀ : Integrable (fun y => k₀ y + v₀ y) μ := hk₀.add hv₀
  have hkv₁ : Integrable (fun x => k₁ x + v₁ x) ν := hk₁.add hv₁
  have hwm₀ : Integrable (fun y => κ ^ 2 * m₀ y) μ := hm₀.const_mul _
  have hwm₁ : Integrable (fun x => (κ / d) ^ 2 * m₁ x) ν := hm₁.const_mul _
  change Integrable (fun y => k₀ y + v₀ y + κ ^ 2 * m₀ y) μ ∧
    Integrable (fun x => k₁ x + v₁ x + (κ / d) ^ 2 * m₁ x) ν ∧
    (∫ y, k₀ y + v₀ y + κ ^ 2 * m₀ y ∂μ) =
      |d| * (∫ x, k₁ x + v₁ x + (κ / d) ^ 2 * m₁ x ∂ν)
  refine ⟨hkv₀.add hwm₀, hkv₁.add hwm₁, ?_⟩
  rw [integral_add hkv₀ hwm₀, integral_add hk₀ hv₀,
    integral_add hkv₁ hwm₁, integral_add hk₁ hv₁,
    integral_const_mul (μ := μ) (κ ^ 2) m₀,
    integral_const_mul (μ := ν) ((κ / d) ^ 2) m₁,
    hIk, hIv, hIm]
  rw [← classical_planar_magnetic_coefficient κ d hd] <;> ring

/-- Equality-only interface: one real set integral of the actual three-term
    energy on each side, with the physical parameters on the left. -/
theorem classical_planar_energy_pullback
    (S : PullbackPlane ≃L[ℝ] PullbackPlane)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (hK : K = pullbackColumnMatrix S.toContinuousLinearMap *
      (pullbackColumnMatrix S.toContinuousLinearMap).transpose)
    (Ω : Set PullbackPlane) (hΩ : MeasurableSet Ω)
    (hψ : ∀ y ∈ Ω, DifferentiableAt ℝ ψ y)
    (hA : ∀ y ∈ Ω, DifferentiableAt ℝ A y)
    (hKin : IntegrableOn
      (planarAnisotropicKineticDensity K (planarCovariantGradient ψ A))
      Ω (volume : Measure PullbackPlane))
    (hV : IntegrableOn (classicalPlanarGLPotential ψ) Ω
      (volume : Measure PullbackPlane))
    (hMag : IntegrableOn (classicalPlanarMagneticDensity A h) Ω
      (volume : Measure PullbackPlane)) :
    let d := (pullbackColumnMatrix S.toContinuousLinearMap).det
    (∫ y in Ω, classicalPlanarAnisotropicEnergyDensity K κ h ψ A y
      ∂(volume : Measure PullbackPlane)) =
      |d| * (∫ x in (fun x : PullbackPlane => S x) ⁻¹' Ω,
        classicalPlanarIsotropicEnergyDensity (κ / d) (d * h)
          (fun z : PullbackPlane => ψ (S z)) (linearPullback S.toContinuousLinearMap A) x
          ∂(volume : Measure PullbackPlane)) :=
  (classical_planar_energy_pullback_with_integrability
    S K κ h ψ A hK Ω hΩ hψ hA hKin hV hMag).2.2

end Abrikosov

#print axioms Abrikosov.covariant_kinetic_setIntegral_physical
#print axioms Abrikosov.curl_magnetic_setIntegral
#print axioms Abrikosov.planar_setIntegral_comp_linearEquiv
#print axioms Abrikosov.classicalPlanarGLPotential
#print axioms Abrikosov.classicalPlanarMagneticDensity
#print axioms Abrikosov.classicalPlanarAnisotropicEnergyDensity
#print axioms Abrikosov.classicalPlanarIsotropicEnergyDensity
#print axioms Abrikosov.classical_planar_potential_integrableOn
#print axioms Abrikosov.classical_planar_potential_setIntegral_physical
#print axioms Abrikosov.classical_planar_magnetic_coefficient
#print axioms Abrikosov.classical_planar_energy_pullback_with_integrability
#print axioms Abrikosov.classical_planar_energy_pullback
