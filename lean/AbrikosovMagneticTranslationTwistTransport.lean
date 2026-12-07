import AbrikosovMagneticPeriodicFluxCompatibility

/-!
# Magnetic translations transport the two twist angles

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Reuse the actual Euclidean plane, signed determinant, complex phase, and
magnetic-periodic boundary laws. With D = ∇ − iA the chosen scalar
translation is T_t ψ(x) = exp(−i (b/2) det(t,x)) ψ(x+t).
No regularity, flux quantization, energy, or spectral assumptions are
needed for the twist law. The explicit translation realizing arbitrary
real increments requires only b * det(p,q) ≠ 0.
-/

noncomputable section

namespace Abrikosov

theorem magneticPlanarDet_self (s : PullbackPlane) :
    magneticPlanarDet s s = 0 := by
  unfold magneticPlanarDet
  ring

theorem magneticPlanarDet_smul_right (s t : PullbackPlane) (c : ℝ) :
    magneticPlanarDet s (c • t) = c * magneticPlanarDet s t := by
  simp only [magneticPlanarDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scalar magnetic translation with the negative phase prescribed above. -/
def magneticTwistTranslate (b : ℝ) (t : PullbackPlane)
    (ψ : PullbackPlane → ℂ) : PullbackPlane → ℂ :=
  fun x => magneticPhaseExp (-(b / 2 * magneticPlanarDet t x)) * ψ (x + t)

/-- Exact real phase identity underlying transport along one period. -/
theorem magnetic_translation_twist_phase (b θ : ℝ)
    (s t x : PullbackPlane) :
    -(b / 2 * magneticPlanarDet t (x + s)) +
        magneticBoundaryPhase b θ s (x + t) =
      magneticBoundaryPhase b (θ + b * magneticPlanarDet s t) s x +
        -(b / 2 * magneticPlanarDet t x) := by
  simp only [magneticBoundaryPhase, magneticPlanarDet_add_right,
    magneticPlanarDet_swap s t]
  ring

/-- Along s, the exact real twist increment is b det(s,t). -/
theorem magnetic_translation_twist_transport (ψ : PullbackPlane → ℂ)
    (b θ : ℝ) (s t : PullbackPlane)
    (hs : MagneticTranslationLaw ψ s (magneticBoundaryPhase b θ s)) :
    MagneticTranslationLaw (magneticTwistTranslate b t ψ) s
      (magneticBoundaryPhase b (θ + b * magneticPlanarDet s t) s) := by
  intro x
  have hx : ψ ((x + s) + t) =
      magneticPhaseExp (magneticBoundaryPhase b θ s (x + t)) * ψ (x + t) := by
    rw [show (x + s) + t = (x + t) + s by abel]
    exact hs (x + t)
  change magneticPhaseExp (-(b / 2 * magneticPlanarDet t (x + s))) *
      ψ ((x + s) + t) =
    magneticPhaseExp (magneticBoundaryPhase b (θ + b * magneticPlanarDet s t) s x) *
      (magneticPhaseExp (-(b / 2 * magneticPlanarDet t x)) * ψ (x + t))
  calc
    _ = magneticPhaseExp (-(b / 2 * magneticPlanarDet t (x + s)) +
          magneticBoundaryPhase b θ s (x + t)) * ψ (x + t) := by
        rw [hx, magnetic_phase_exp_add, mul_assoc]
    _ = _ := by
        rw [magnetic_translation_twist_phase b θ s t x,
          magnetic_phase_exp_add, mul_assoc]

/-- Both genuine boundary laws are transported at once. -/
theorem magnetic_periodic_twist_transport (ψ : PullbackPlane → ℂ)
    (p q t : PullbackPlane) (b θp θq : ℝ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq) :
    MagneticPeriodicBoundary (magneticTwistTranslate b t ψ) p q b
      (θp + b * magneticPlanarDet p t) (θq + b * magneticPlanarDet q t) :=
  ⟨magnetic_translation_twist_transport ψ b θp p t h.1,
    magnetic_translation_twist_transport ψ b θq q t h.2⟩

/-- The specified explicit vector t = −δq p/(bΔ) + δp q/(bΔ). -/
def magneticTwistTranslationVector (p q : PullbackPlane) (b δp δq : ℝ) :
    PullbackPlane :=
  (-(δq / (b * magneticPlanarDet p q))) • p +
    (δp / (b * magneticPlanarDet p q)) • q

/-- The two increments of this vector are exactly the prescribed real
numbers, not merely congruent modulo 2π. No sign condition on bΔ. -/
theorem magnetic_twist_translation_vector_increments (p q : PullbackPlane)
    (b δp δq : ℝ) (hflux : b * magneticPlanarDet p q ≠ 0) :
    b * magneticPlanarDet p (magneticTwistTranslationVector p q b δp δq) = δp ∧
    b * magneticPlanarDet q (magneticTwistTranslationVector p q b δp δq) = δq := by
  constructor
  · calc
      b * magneticPlanarDet p (magneticTwistTranslationVector p q b δp δq) =
          (δp / (b * magneticPlanarDet p q)) * (b * magneticPlanarDet p q) := by
            simp only [magneticTwistTranslationVector, magneticPlanarDet_add_right,
              magneticPlanarDet_smul_right, magneticPlanarDet_self]
            ring
      _ = δp := div_mul_cancel₀ _ hflux
  · calc
      b * magneticPlanarDet q (magneticTwistTranslationVector p q b δp δq) =
          (δq / (b * magneticPlanarDet p q)) * (b * magneticPlanarDet p q) := by
            simp only [magneticTwistTranslationVector, magneticPlanarDet_add_right,
              magneticPlanarDet_smul_right, magneticPlanarDet_self,
              magneticPlanarDet_swap p q]
            ring
      _ = δq := div_mul_cancel₀ _ hflux

/-- The actual field translated by the explicit vector satisfies the two
boundary laws with arbitrarily prescribed new twists. -/
theorem magnetic_periodic_twist_transport_explicit (ψ : PullbackPlane → ℂ)
    (p q : PullbackPlane) (b θp θq δp δq : ℝ)
    (hflux : b * magneticPlanarDet p q ≠ 0)
    (h : MagneticPeriodicBoundary ψ p q b θp θq) :
    MagneticPeriodicBoundary
      (magneticTwistTranslate b (magneticTwistTranslationVector p q b δp δq) ψ)
      p q b (θp + δp) (θq + δq) := by
  obtain ⟨hp, hq⟩ := magnetic_twist_translation_vector_increments p q b δp δq hflux
  simpa only [hp, hq] using
    magnetic_periodic_twist_transport ψ p q
      (magneticTwistTranslationVector p q b δp δq) b θp θq h

end Abrikosov

#print axioms Abrikosov.magneticPlanarDet_self
#print axioms Abrikosov.magneticPlanarDet_smul_right
#print axioms Abrikosov.magnetic_translation_twist_phase
#print axioms Abrikosov.magnetic_translation_twist_transport
#print axioms Abrikosov.magnetic_periodic_twist_transport
#print axioms Abrikosov.magnetic_twist_translation_vector_increments
#print axioms Abrikosov.magnetic_periodic_twist_transport_explicit
