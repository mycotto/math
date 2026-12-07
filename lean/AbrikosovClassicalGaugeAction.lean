import AbrikosovClassicalGaugeEnergyInvariant
import AbrikosovClassicalPlanarMinimizerTransport

/-!
# Classical planar gauge action

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

The configuration space is the *existing* `ClassicalPlanarConfiguration`,
a pair of a complex scalar field and a real Euclidean vector field.
The action uses exactly the imported `planarGaugeField` and
`planarGaugePotential`, hence the actual complex exponential and actual
real Frechet derivative. Write G_χ(ψ,A) = (exp(iχ)ψ,A + ∇χ).

First prove the field and potential laws, then G_η(G_χ u) = G_(χ+η) u,
G_0 u = u, and both inverse laws for -χ. The addition law for the potential
uses genuine differentiability of the two gauges; negation of the total
Mathlib `fderiv` is valid even without differentiability. Global C^2 gauges
form an additive subgroup of the actual scalar function space. Its action
is supplied as a genuine `AddAction`, and each gauge acts by an `Equiv`
with the explicitly constructed negative-gauge inverse.

The energy corollaries reuse the preceding density and integral theorems,
with their regularity assumptions. The bijection itself is on the full
configuration space, not on an independently postulated admissible class.
No Sobolev, weak derivative, or minimizer assertions are made.

Source candidate: not kernel-compiled in the delivery environment.
-/

open MeasureTheory

noncomputable section

namespace Abrikosov

/-! ## Laws of the imported phase and gradient -/

@[simp]
theorem classical_gauge_phase_zero (x : PullbackPlane) :
    planarGaugePhase (0 : PullbackPlane → ℝ) x = 1 := by
  simp [planarGaugePhase]

/-- The phase of the sum is obtained from the actual complex exponential. -/
theorem classical_gauge_phase_add (χ η : PullbackPlane → ℝ)
    (x : PullbackPlane) :
    planarGaugePhase (χ + η) x =
      planarGaugePhase χ x * planarGaugePhase η x := by
  simp only [planarGaugePhase, Pi.add_apply, Complex.ofReal_add,
    mul_add, Complex.exp_add]

@[simp]
theorem classical_gauge_gradient_zero :
    planarRealGradient (0 : PullbackPlane → ℝ) = 0 := by
  funext x
  simp only [planarRealGradient_eq_coordinateMap, fderiv_zero,
    Pi.zero_apply, map_zero]

/-- Additivity of the imported actual Frechet gradient. -/
theorem classical_gauge_gradient_add (χ η : PullbackPlane → ℝ)
    (hχ : Differentiable ℝ χ) (hη : Differentiable ℝ η) :
    planarRealGradient (χ + η) = planarRealGradient χ + planarRealGradient η := by
  funext x
  simp only [planarRealGradient_eq_coordinateMap, Pi.add_apply]
  rw [fderiv_add (hχ x) (hη x), map_add]

/-- Negation is unconditional for Mathlib's total Frechet derivative. -/
theorem classical_gauge_gradient_neg (χ : PullbackPlane → ℝ) :
    planarRealGradient (-χ) = -planarRealGradient χ := by
  funext x
  simp only [planarRealGradient_eq_coordinateMap, Pi.neg_apply,
    fderiv_neg, map_neg]

/-! ## Laws for the actual fields -/

@[simp]
theorem classical_gauge_field_zero (ψ : PullbackPlane → ℂ) :
    planarGaugeField (0 : PullbackPlane → ℝ) ψ = ψ := by
  funext x
  simp only [planarGaugeField, classical_gauge_phase_zero, one_mul]

@[simp]
theorem classical_gauge_potential_zero (A : PullbackPlane → PullbackPlane) :
    planarGaugePotential (0 : PullbackPlane → ℝ) A = A := by
  funext x
  simp only [planarGaugePotential, classical_gauge_gradient_zero,
    Pi.zero_apply, add_zero]

/-- First χ, then η, on the complex scalar field. -/
theorem classical_gauge_field_add (χ η : PullbackPlane → ℝ)
    (ψ : PullbackPlane → ℂ) :
    planarGaugeField η (planarGaugeField χ ψ) =
      planarGaugeField (χ + η) ψ := by
  funext x
  simp only [planarGaugeField, classical_gauge_phase_add]
  ring

/-- First χ, then η, on the real potential coefficients. -/
theorem classical_gauge_potential_add (χ η : PullbackPlane → ℝ)
    (A : PullbackPlane → PullbackPlane)
    (hχ : Differentiable ℝ χ) (hη : Differentiable ℝ η) :
    planarGaugePotential η (planarGaugePotential χ A) =
      planarGaugePotential (χ + η) A := by
  funext x
  simp only [planarGaugePotential, classical_gauge_gradient_add χ η hχ hη,
    Pi.add_apply]
  exact add_assoc _ _ _

/-- Negative gauge after the original gauge on the scalar field. -/
theorem classical_gauge_field_neg_left (χ : PullbackPlane → ℝ)
    (ψ : PullbackPlane → ℂ) :
    planarGaugeField (-χ) (planarGaugeField χ ψ) = ψ := by
  rw [classical_gauge_field_add, add_neg_cancel, classical_gauge_field_zero]

/-- Negative gauge before the original gauge on the scalar field. -/
theorem classical_gauge_field_neg_right (χ : PullbackPlane → ℝ)
    (ψ : PullbackPlane → ℂ) :
    planarGaugeField χ (planarGaugeField (-χ) ψ) = ψ := by
  rw [classical_gauge_field_add, neg_add_cancel, classical_gauge_field_zero]

/-- Negative gauge after the original gauge on the potential. -/
theorem classical_gauge_potential_neg_left (χ : PullbackPlane → ℝ)
    (A : PullbackPlane → PullbackPlane) :
    planarGaugePotential (-χ) (planarGaugePotential χ A) = A := by
  funext x
  simp only [planarGaugePotential, classical_gauge_gradient_neg, Pi.neg_apply]
  abel

/-- Negative gauge before the original gauge on the potential. -/
theorem classical_gauge_potential_neg_right (χ : PullbackPlane → ℝ)
    (A : PullbackPlane → PullbackPlane) :
    planarGaugePotential χ (planarGaugePotential (-χ) A) = A := by
  funext x
  simp only [planarGaugePotential, classical_gauge_gradient_neg, Pi.neg_apply]
  abel

/-! ## Actual configuration map and its laws -/

/-- The actual gauge map on the existing configuration space. -/
def classicalPlanarGaugeTransform (χ : PullbackPlane → ℝ)
    (u : ClassicalPlanarConfiguration) : ClassicalPlanarConfiguration :=
  (planarGaugeField χ u.1, planarGaugePotential χ u.2)

@[simp]
theorem classical_planar_gauge_transform_zero (u : ClassicalPlanarConfiguration) :
    classicalPlanarGaugeTransform 0 u = u := by
  apply Prod.ext
  · exact classical_gauge_field_zero u.1
  · exact classical_gauge_potential_zero u.2

/-- The actual order is first χ and then η. -/
theorem classical_planar_gauge_transform_add (χ η : PullbackPlane → ℝ)
    (u : ClassicalPlanarConfiguration)
    (hχ : Differentiable ℝ χ) (hη : Differentiable ℝ η) :
    classicalPlanarGaugeTransform η (classicalPlanarGaugeTransform χ u) =
      classicalPlanarGaugeTransform (χ + η) u := by
  apply Prod.ext
  · exact classical_gauge_field_add χ η u.1
  · exact classical_gauge_potential_add χ η u.2 hχ hη

/-- The explicit left inverse. -/
theorem classical_planar_gauge_transform_neg_left (χ : PullbackPlane → ℝ)
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarGaugeTransform (-χ) (classicalPlanarGaugeTransform χ u) = u := by
  apply Prod.ext
  · exact classical_gauge_field_neg_left χ u.1
  · exact classical_gauge_potential_neg_left χ u.2

/-- The explicit right inverse. -/
theorem classical_planar_gauge_transform_neg_right (χ : PullbackPlane → ℝ)
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarGaugeTransform χ (classicalPlanarGaugeTransform (-χ) u) = u := by
  apply Prod.ext
  · exact classical_gauge_field_neg_right χ u.1
  · exact classical_gauge_potential_neg_right χ u.2

/-! ## Global C^2 gauges and a genuine additive group action -/

/-- The additive subgroup of globally C^2 real scalar functions. Closure
    is proved by the actual Mathlib calculus theorems. -/
def classicalPlanarC2Gauges : AddSubgroup (PullbackPlane → ℝ) where
  carrier := {χ | ContDiff ℝ 2 χ}
  zero_mem' := by
    change ContDiff ℝ 2 (fun _ : PullbackPlane => (0 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro χ η hχ hη
    change ContDiff ℝ 2 χ at hχ
    change ContDiff ℝ 2 η at hη
    change ContDiff ℝ 2 (fun x => χ x + η x)
    exact hχ.add hη
  neg_mem' := by
    intro χ hχ
    change ContDiff ℝ 2 χ at hχ
    change ContDiff ℝ 2 (fun x => -χ x)
    exact hχ.neg

abbrev ClassicalPlanarC2Gauge := ↥classicalPlanarC2Gauges

theorem classical_planar_c2_gauge_contDiff (χ : ClassicalPlanarC2Gauge) :
    ContDiff ℝ 2 χ.val := χ.property

theorem classical_planar_c2_gauge_differentiable (χ : ClassicalPlanarC2Gauge) :
    Differentiable ℝ χ.val :=
  (classical_planar_c2_gauge_contDiff χ).differentiable (by norm_num)

/-- Genuine `AddAction`, with the action laws proved above rather than
    supplied as extra hypotheses. The standard left-action convention
    reverses the order of application; scalar addition is commutative. -/
instance classicalPlanarGaugeAddAction :
    AddAction ClassicalPlanarC2Gauge ClassicalPlanarConfiguration where
  vadd χ u := classicalPlanarGaugeTransform χ.val u
  zero_vadd u := by
    change classicalPlanarGaugeTransform 0 u = u
    exact classical_planar_gauge_transform_zero u
  add_vadd χ η u := by
    change classicalPlanarGaugeTransform (χ.val + η.val) u =
      classicalPlanarGaugeTransform χ.val (classicalPlanarGaugeTransform η.val u)
    rw [add_comm χ.val η.val]
    exact (classical_planar_gauge_transform_add η.val χ.val u
      (classical_planar_c2_gauge_differentiable η)
      (classical_planar_c2_gauge_differentiable χ)).symm

/-- Explicit bijection of the whole configuration space for a global C^2
    gauge. Its inverse is the actual transformation with the negative gauge. -/
def classicalPlanarGaugeEquiv (χ : ClassicalPlanarC2Gauge) :
    ClassicalPlanarConfiguration ≃ ClassicalPlanarConfiguration where
  toFun := classicalPlanarGaugeTransform χ.val
  invFun := classicalPlanarGaugeTransform (-χ.val)
  left_inv := classical_planar_gauge_transform_neg_left χ.val
  right_inv := classical_planar_gauge_transform_neg_right χ.val

@[simp]
theorem classical_planar_gauge_equiv_apply (χ : ClassicalPlanarC2Gauge)
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarGaugeEquiv χ u = classicalPlanarGaugeTransform χ.val u := rfl

@[simp]
theorem classical_planar_gauge_equiv_symm_apply (χ : ClassicalPlanarC2Gauge)
    (u : ClassicalPlanarConfiguration) :
    (classicalPlanarGaugeEquiv χ).symm u = classicalPlanarGaugeTransform (-χ.val) u := rfl

/-- The actual bijection is exactly the bundled group action. -/
theorem classical_planar_gauge_equiv_eq_vadd (χ : ClassicalPlanarC2Gauge)
    (u : ClassicalPlanarConfiguration) :
    classicalPlanarGaugeEquiv χ u = χ +ᵥ u := rfl

/-- Composition as an equality of genuine equivalences, not just of their
    action on a restricted set. `trans` applies the first equivalence first. -/
theorem classical_planar_gauge_equiv_add (χ η : ClassicalPlanarC2Gauge) :
    (classicalPlanarGaugeEquiv χ).trans (classicalPlanarGaugeEquiv η) =
      classicalPlanarGaugeEquiv (χ + η) := by
  apply Equiv.ext
  intro u
  change classicalPlanarGaugeTransform η.val
      (classicalPlanarGaugeTransform χ.val u) =
    classicalPlanarGaugeTransform (χ.val + η.val) u
  exact classical_planar_gauge_transform_add χ.val η.val u
    (classical_planar_c2_gauge_differentiable χ)
    (classical_planar_c2_gauge_differentiable η)

/-- The identity equivalence is the zero gauge. -/
theorem classical_planar_gauge_equiv_zero :
    classicalPlanarGaugeEquiv (0 : ClassicalPlanarC2Gauge) =
      Equiv.refl ClassicalPlanarConfiguration := by
  apply Equiv.ext
  intro u
  exact classical_planar_gauge_transform_zero u

/-- The inverse equivalence is exactly the negative gauge. -/
theorem classical_planar_gauge_equiv_symm (χ : ClassicalPlanarC2Gauge) :
    (classicalPlanarGaugeEquiv χ).symm = classicalPlanarGaugeEquiv (-χ) := by
  apply Equiv.ext
  intro u
  rfl

/-- Bijection of the actual, unbundled map for every global C^2 gauge. -/
theorem classical_planar_gauge_transform_bijective (χ : ClassicalPlanarC2Gauge) :
    Function.Bijective (classicalPlanarGaugeTransform χ.val) :=
  (classicalPlanarGaugeEquiv χ).bijective

/-! ## Compatibility with the existing classical energy -/

/-- The action preserves the actual energy density at classical points. -/
theorem classical_planar_gauge_equiv_energy_density
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ)
    (χ : ClassicalPlanarC2Gauge) (u : ClassicalPlanarConfiguration)
    (x : PullbackPlane) (hψ : DifferentiableAt ℝ u.1 x)
    (hA : DifferentiableAt ℝ u.2 x) :
    classicalPlanarAnisotropicEnergyDensity K κ h
        (classicalPlanarGaugeEquiv χ u).1 (classicalPlanarGaugeEquiv χ u).2 x =
      classicalPlanarAnisotropicEnergyDensity K κ h u.1 u.2 x :=
  classical_gauge_energy_density_invariant K κ h χ.val u.1 u.2 x
    (classical_planar_c2_gauge_contDiff χ).contDiffAt hψ hA

/-- Compatibility with the existing configuration energy on a restricted
    Lebesgue measure; global C^2 of the gauge supplies its a.e. premise.
    Retain the explicit finite-energy assumption and transfer integrability. -/
theorem classical_planar_gauge_equiv_energy
    (K : Matrix (Fin 2) (Fin 2) ℝ) (κ h : ℝ) (Ω : Set PullbackPlane)
    (χ : ClassicalPlanarC2Gauge) (u : ClassicalPlanarConfiguration)
    (hψ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω),
      DifferentiableAt ℝ u.1 x)
    (hA : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω),
      DifferentiableAt ℝ u.2 x)
    (hE : IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h u.1 u.2)
      Ω (volume : Measure PullbackPlane)) :
    IntegrableOn (classicalPlanarAnisotropicEnergyDensity K κ h
      (classicalPlanarGaugeEquiv χ u).1 (classicalPlanarGaugeEquiv χ u).2)
      Ω (volume : Measure PullbackPlane) ∧
    classicalPlanarConfigurationEnergy K κ h Ω (classicalPlanarGaugeEquiv χ u) =
      classicalPlanarConfigurationEnergy K κ h Ω u := by
  have hχ : ∀ᵐ x ∂((volume : Measure PullbackPlane).restrict Ω),
      ContDiffAt ℝ 2 χ.val x :=
    Filter.Eventually.of_forall (fun x => (classical_planar_c2_gauge_contDiff χ).contDiffAt)
  exact classical_gauge_energy_setIntegral_with_integrability K κ h
    χ.val u.1 u.2 Ω hχ hψ hA hE

end Abrikosov

#print axioms Abrikosov.classical_gauge_energy_density_invariant
#print axioms Abrikosov.classical_gauge_energy_setIntegral_with_integrability
#print axioms Abrikosov.classical_gauge_phase_zero
#print axioms Abrikosov.classical_gauge_phase_add
#print axioms Abrikosov.classical_gauge_gradient_zero
#print axioms Abrikosov.classical_gauge_gradient_add
#print axioms Abrikosov.classical_gauge_gradient_neg
#print axioms Abrikosov.classical_gauge_field_zero
#print axioms Abrikosov.classical_gauge_potential_zero
#print axioms Abrikosov.classical_gauge_field_add
#print axioms Abrikosov.classical_gauge_potential_add
#print axioms Abrikosov.classical_gauge_field_neg_left
#print axioms Abrikosov.classical_gauge_field_neg_right
#print axioms Abrikosov.classical_gauge_potential_neg_left
#print axioms Abrikosov.classical_gauge_potential_neg_right
#print axioms Abrikosov.classicalPlanarGaugeTransform
#print axioms Abrikosov.classical_planar_gauge_transform_zero
#print axioms Abrikosov.classical_planar_gauge_transform_add
#print axioms Abrikosov.classical_planar_gauge_transform_neg_left
#print axioms Abrikosov.classical_planar_gauge_transform_neg_right
#print axioms Abrikosov.classicalPlanarC2Gauges
#print axioms Abrikosov.classical_planar_c2_gauge_contDiff
#print axioms Abrikosov.classical_planar_c2_gauge_differentiable
#print axioms Abrikosov.classicalPlanarGaugeAddAction
#print axioms Abrikosov.classicalPlanarGaugeEquiv
#print axioms Abrikosov.classical_planar_gauge_equiv_apply
#print axioms Abrikosov.classical_planar_gauge_equiv_symm_apply
#print axioms Abrikosov.classical_planar_gauge_equiv_eq_vadd
#print axioms Abrikosov.classical_planar_gauge_equiv_add
#print axioms Abrikosov.classical_planar_gauge_equiv_zero
#print axioms Abrikosov.classical_planar_gauge_equiv_symm
#print axioms Abrikosov.classical_planar_gauge_transform_bijective
#print axioms Abrikosov.classical_planar_gauge_equiv_energy_density
#print axioms Abrikosov.classical_planar_gauge_equiv_energy
