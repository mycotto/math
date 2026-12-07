import AbrikosovClassicalGaugeCovariance
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Classical magnetic-periodic boundary compatibility

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Use the original `PullbackPlane = EuclideanSpace ℝ (Fin 2)` and the
original convention `planarCovariantGradient` = ∇ − iA. The ordered
period vectors p, q have signed area det[p q]; the intended cell has
positive area. The two scalar magnetic-periodic boundary conditions
have phase (b/2) det(s,x) + θ_s for s = p, q.

The two orders of translation are compared on the actual complex field.
Only a single nonzero value of that field is needed. Neither a nonzero
field everywhere nor differentiability is needed for compatibility.
The gauge boundary law uses the imported `planarGaugeField`, for any
real gauge function; its phase is not in general affine after gauging.
No potential boundary condition, identification of b with the integral
of curl of a general connection, spectral result, or minimization claim
is made. The zero scalar field is explicitly allowed and gives no
constraint on b. The source is not kernel-compiled in this environment.
-/

noncomputable section

namespace Abrikosov

/-- Signed determinant of the two actual Euclidean column vectors. -/
def magneticPlanarDet (p q : PullbackPlane) : ℝ :=
  p 0 * q 1 - p 1 * q 0

/-- The coordinate expression is the determinant of an actual real matrix,
with p as its zeroth column and q as its first column. -/
theorem magneticPlanarDet_eq_matrix_det (p q : PullbackPlane) :
    magneticPlanarDet p q =
      (Matrix.of (fun i j : Fin 2 => if j = 0 then p i else q i)).det := by
  simp [magneticPlanarDet, Matrix.det_fin_two, mul_comm]

theorem magneticPlanarDet_add_right (p x y : PullbackPlane) :
    magneticPlanarDet p (x + y) =
      magneticPlanarDet p x + magneticPlanarDet p y := by
  simp only [magneticPlanarDet, PiLp.add_apply]
  ring

theorem magneticPlanarDet_swap (p q : PullbackPlane) :
    magneticPlanarDet q p = -magneticPlanarDet p q := by
  unfold magneticPlanarDet
  ring

/-- Actual complex phase, with the same sign convention as the imported
classical gauge field. -/
def magneticPhaseExp (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ))

theorem magnetic_phase_exp_add (a c : ℝ) :
    magneticPhaseExp (a + c) = magneticPhaseExp a * magneticPhaseExp c := by
  simp only [magneticPhaseExp, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The real phase is written separately from its complex exponential. -/
def magneticBoundaryPhase (b θ : ℝ) (s x : PullbackPlane) : ℝ :=
  b / 2 * magneticPlanarDet s x + θ

/-- Actual scalar boundary condition along a period s, allowing a general
real phase function α. -/
def MagneticTranslationLaw (ψ : PullbackPlane → ℂ)
    (s : PullbackPlane) (α : PullbackPlane → ℝ) : Prop :=
  ∀ x : PullbackPlane, ψ (x + s) = magneticPhaseExp (α x) * ψ x

/-- Two affine magnetic-periodic boundary conditions in the original plane. -/
def MagneticPeriodicBoundary (ψ : PullbackPlane → ℂ)
    (p q : PullbackPlane) (b θp θq : ℝ) : Prop :=
  MagneticTranslationLaw ψ p (magneticBoundaryPhase b θp p) ∧
  MagneticTranslationLaw ψ q (magneticBoundaryPhase b θq q)

/-- The real phase accumulated by first moving q then p, minus the phase
for first moving p then q, is exactly b times the oriented area.
In particular both arbitrary constants θp and θq cancel. -/
theorem magnetic_periodic_phase_difference (p q x : PullbackPlane)
    (b θp θq : ℝ) :
    (magneticBoundaryPhase b θp p (x + q) + magneticBoundaryPhase b θq q x) -
      (magneticBoundaryPhase b θq q (x + p) + magneticBoundaryPhase b θp p x) =
      b * magneticPlanarDet p q := by
  simp only [magneticBoundaryPhase, magneticPlanarDet_add_right,
    magneticPlanarDet_swap p q]
  ring

/-- Compute the actual field after two successive shifts, in the order
first t then s, with arbitrary phase functions. -/
theorem magnetic_translation_twice (ψ : PullbackPlane → ℂ)
    (s t : PullbackPlane) (α β : PullbackPlane → ℝ)
    (hs : MagneticTranslationLaw ψ s α)
    (ht : MagneticTranslationLaw ψ t β) (x : PullbackPlane) :
    ψ ((x + t) + s) = magneticPhaseExp (α (x + t) + β x) * ψ x := by
  calc
    ψ ((x + t) + s) = magneticPhaseExp (α (x + t)) * ψ (x + t) :=
      hs (x + t)
    _ = magneticPhaseExp (α (x + t)) * (magneticPhaseExp (β x) * ψ x) := by
      rw [ht x]
    _ = magneticPhaseExp (α (x + t) + β x) * ψ x := by
      rw [magnetic_phase_exp_add, mul_assoc]

/-- Equality of the complex phases after the two orders of translation,
by cancellation at a point where the scalar field is nonzero. -/
theorem magnetic_translation_phase_compatibility (ψ : PullbackPlane → ℂ)
    (p q : PullbackPlane) (α β : PullbackPlane → ℝ)
    (hp : MagneticTranslationLaw ψ p α)
    (hq : MagneticTranslationLaw ψ q β)
    (x : PullbackPlane) (hx : ψ x ≠ 0) :
    magneticPhaseExp (α (x + q) + β x) =
      magneticPhaseExp (β (x + p) + α x) := by
  have hqp := magnetic_translation_twice ψ p q α β hp hq x
  have hpq := magnetic_translation_twice ψ q p β α hq hp x
  have hcomm : (x + q) + p = (x + p) + q := by abel
  rw [hcomm] at hqp
  exact mul_right_cancel₀ hx (hqp.symm.trans hpq)

/-- A real phase difference has exponential one if the phases agree. -/
theorem magnetic_phase_exp_sub_eq_one {a c : ℝ}
    (h : magneticPhaseExp a = magneticPhaseExp c) :
    magneticPhaseExp (a - c) = 1 := by
  change Complex.exp (Complex.I * (a : ℂ)) =
    Complex.exp (Complex.I * (c : ℂ)) at h
  unfold magneticPhaseExp
  rw [Complex.ofReal_sub, mul_sub]
  exact Complex.exp_eq_exp_iff_exp_sub_eq_one.mp h

/-- Fundamental compatibility: at a single nonzero value of ψ, the
magnetic flux phase is one. This does not even require positive area. -/
theorem magnetic_periodic_flux_phase (ψ : PullbackPlane → ℂ)
    (p q : PullbackPlane) (b θp θq : ℝ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq)
    (hnonzero : ∃ x : PullbackPlane, ψ x ≠ 0) :
    magneticPhaseExp (b * magneticPlanarDet p q) = 1 := by
  obtain ⟨x, hx⟩ := hnonzero
  have he := magnetic_translation_phase_compatibility ψ p q
    (magneticBoundaryPhase b θp p) (magneticBoundaryPhase b θq q)
    h.1 h.2 x hx
  have hd := magnetic_phase_exp_sub_eq_one he
  rw [magnetic_periodic_phase_difference p q x b θp θq] at hd
  exact hd

/-- Explicit formulation with the original complex exponential. -/
theorem magnetic_periodic_flux_exp_eq_one (ψ : PullbackPlane → ℂ)
    (p q : PullbackPlane) (b θp θq : ℝ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq)
    (hnonzero : ∃ x : PullbackPlane, ψ x ≠ 0) :
    Complex.exp (Complex.I * ((b * magneticPlanarDet p q : ℝ) : ℂ)) = 1 :=
  magnetic_periodic_flux_phase ψ p q b θp θq h hnonzero

/-- Use Mathlib's actual complex exponential kernel theorem and take the
imaginary part: no integer quantization property is an assumption. -/
theorem magnetic_phase_exp_integer {t : ℝ} (h : magneticPhaseExp t = 1) :
    ∃ N : ℤ, t = 2 * Real.pi * (N : ℝ) := by
  change Complex.exp (Complex.I * (t : ℂ)) = 1 at h
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨N, ?_⟩
  have him := congrArg Complex.im hN
  have ht : t = (N : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using him
  rw [ht]
  ring

/-- Quantized flux for the two actual magnetic-periodic boundary laws. -/
theorem magnetic_periodic_flux_integer (ψ : PullbackPlane → ℂ)
    (p q : PullbackPlane) (b θp θq : ℝ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq)
    (hnonzero : ∃ x : PullbackPlane, ψ x ≠ 0) :
    ∃ N : ℤ, b * magneticPlanarDet p q = 2 * Real.pi * (N : ℝ) :=
  magnetic_phase_exp_integer
    (magnetic_periodic_flux_phase ψ p q b θp θq h hnonzero)

/-- Positive oriented area, as in the intended cell, permits division by
that area. No positivity assumption on b is imposed. -/
theorem magnetic_periodic_field_integer_over_area (ψ : PullbackPlane → ℂ)
    (p q : PullbackPlane) (b θp θq : ℝ)
    (harea : 0 < magneticPlanarDet p q)
    (h : MagneticPeriodicBoundary ψ p q b θp θq)
    (hnonzero : ∃ x : PullbackPlane, ψ x ≠ 0) :
    ∃ N : ℤ, b = (2 * Real.pi * (N : ℝ)) / magneticPlanarDet p q := by
  obtain ⟨N, hN⟩ := magnetic_periodic_flux_integer ψ p q b θp θq h hnonzero
  exact ⟨N, (eq_div_iff (ne_of_gt harea)).2 hN⟩

/-- With a nonquantized phase the only possible scalar field satisfying
both boundary identities is the identically zero field. -/
theorem magnetic_periodic_eq_zero_of_nonquantized_phase
    (ψ : PullbackPlane → ℂ) (p q : PullbackPlane) (b θp θq : ℝ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq)
    (hflux : magneticPhaseExp (b * magneticPlanarDet p q) ≠ 1) :
    ψ = 0 := by
  funext x
  change ψ x = 0
  by_contra hx
  exact hflux (magnetic_periodic_flux_phase ψ p q b θp θq h ⟨x, hx⟩)

/-- In particular the zero scalar field satisfies both boundary identities
for every b and every pair of constants, regardless of flux quantization. -/
theorem magnetic_periodic_zero_field (p q : PullbackPlane) (b θp θq : ℝ) :
    MagneticPeriodicBoundary (0 : PullbackPlane → ℂ) p q b θp θq := by
  constructor <;> intro x <;> simp

/-- The phase increment for an arbitrary real gauge, not necessarily a
periodic or affine function. This is a statement about the original
`planarGaugeField`, not a newly stipulated gauge action. -/
theorem magnetic_translation_gauge (χ : PullbackPlane → ℝ)
    (ψ : PullbackPlane → ℂ) (s : PullbackPlane)
    (α : PullbackPlane → ℝ) (h : MagneticTranslationLaw ψ s α) :
    MagneticTranslationLaw (planarGaugeField χ ψ) s
      (fun x => α x + (χ (x + s) - χ x)) := by
  intro x
  change magneticPhaseExp (χ (x + s)) * ψ (x + s) =
    magneticPhaseExp (α x + (χ (x + s) - χ x)) *
      (magneticPhaseExp (χ x) * ψ x)
  have he : magneticPhaseExp (χ (x + s)) * magneticPhaseExp (α x) =
      magneticPhaseExp (α x + (χ (x + s) - χ x)) * magneticPhaseExp (χ x) := by
    simp only [← magnetic_phase_exp_add]
    congr 1
    ring
  calc
    magneticPhaseExp (χ (x + s)) * ψ (x + s) =
        (magneticPhaseExp (χ (x + s)) * magneticPhaseExp (α x)) * ψ x := by
      rw [h x, mul_assoc]
    _ = magneticPhaseExp (α x + (χ (x + s) - χ x)) *
        (magneticPhaseExp (χ x) * ψ x) := by rw [he, mul_assoc]

/-- Both transformed boundary conditions, with the exact real phase
increment and without assuming that the transformed phases remain affine. -/
theorem magnetic_periodic_boundary_gauge (χ : PullbackPlane → ℝ)
    (ψ : PullbackPlane → ℂ) (p q : PullbackPlane) (b θp θq : ℝ)
    (h : MagneticPeriodicBoundary ψ p q b θp θq) :
    MagneticTranslationLaw (planarGaugeField χ ψ) p
      (fun x => magneticBoundaryPhase b θp p x + (χ (x + p) - χ x)) ∧
    MagneticTranslationLaw (planarGaugeField χ ψ) q
      (fun x => magneticBoundaryPhase b θq q x + (χ (x + q) - χ x)) :=
  ⟨magnetic_translation_gauge χ ψ p _ h.1,
    magnetic_translation_gauge χ ψ q _ h.2⟩

end Abrikosov

#print axioms Abrikosov.magneticPlanarDet_eq_matrix_det
#print axioms Abrikosov.magneticPlanarDet_add_right
#print axioms Abrikosov.magneticPlanarDet_swap
#print axioms Abrikosov.magnetic_phase_exp_add
#print axioms Abrikosov.magnetic_periodic_phase_difference
#print axioms Abrikosov.magnetic_translation_twice
#print axioms Abrikosov.magnetic_translation_phase_compatibility
#print axioms Abrikosov.magnetic_phase_exp_sub_eq_one
#print axioms Abrikosov.magnetic_periodic_flux_phase
#print axioms Abrikosov.magnetic_periodic_flux_exp_eq_one
#print axioms Abrikosov.magnetic_phase_exp_integer
#print axioms Abrikosov.magnetic_periodic_flux_integer
#print axioms Abrikosov.magnetic_periodic_field_integer_over_area
#print axioms Abrikosov.magnetic_periodic_eq_zero_of_nonquantized_phase
#print axioms Abrikosov.magnetic_periodic_zero_field
#print axioms Abrikosov.magnetic_translation_gauge
#print axioms Abrikosov.magnetic_periodic_boundary_gauge
