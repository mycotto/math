import AbrikosovGLVacuumRadialProjection
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real Fréchet derivative of the complex vacuum radial projection

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Uses the actual `vacuumRadialProjection` (value 1 at zero) from the local
upstream module. Compile the upstream local imports first.
The derivative is obtained by differentiating real and imaginary coordinates,
then applying the actual real square-root, inverse and scalar-product rules.
The neighborhood argument excludes zero, not the perturbation direction.
Validation: source review only; no Lean compiler is available in this
container, so elaboration and the kernel audit commands have not been run.
-/

open Filter
open scoped Topology

namespace AbrikosovQuarticPotential

noncomputable section

/-- The real linear functional h ↦ Re(conj z * h), constructed from
Mathlib's continuous real and imaginary coordinate maps. -/
def vacuumRadialInnerCLM (z : ℂ) : ℂ →L[ℝ] ℝ :=
  z.re • Complex.reCLM + z.im • Complex.imCLM

@[simp]
theorem vacuumRadialInnerCLM_apply (z h : ℂ) :
    vacuumRadialInnerCLM z h = (star z * h).re := by
  change z.re * h.re + z.im * h.im = (star z * h).re
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Differentiate the true squared complex modulus by real coordinates. -/
private theorem vacuum_hasFDerivAt_normSq (z : ℂ) :
    HasFDerivAt Complex.normSq ((2 : ℝ) • vacuumRadialInnerCLM z) z := by
  have hre : HasFDerivAt (fun x : ℂ => x.re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun x : ℂ => x.im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt
  have hsq : HasFDerivAt (fun x : ℂ => x.re * x.re + x.im * x.im)
      ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
        (z.im • Complex.imCLM + z.im • Complex.imCLM)) z :=
    (hre.mul hre).add (him.mul him)
  have hmap :
      ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
        (z.im • Complex.imCLM + z.im • Complex.imCLM)) =
      (2 : ℝ) • vacuumRadialInnerCLM z := by
    apply ContinuousLinearMap.ext
    intro h
    change (z.re * h.re + z.re * h.re) +
        (z.im * h.im + z.im * h.im) = 2 * (z.re * h.re + z.im * h.im)
    ring
  rw [hmap] at hsq
  exact hsq

/-- The true complex modulus is sqrt(normSq z). Its real Fréchet
 derivative is the radial real functional divided by the modulus. -/
private theorem vacuum_hasFDerivAt_norm (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun x : ℂ => ‖x‖) (‖z‖⁻¹ • vacuumRadialInnerCLM z) z := by
  have hr : ‖z‖ ≠ 0 := fun h => hz (norm_eq_zero.mp h)
  have hs : Complex.normSq z ≠ 0 := fun h => hz (Complex.normSq_eq_zero.mp h)
  have hsq := vacuum_hasFDerivAt_normSq z
  have hroot := (Real.hasDerivAt_sqrt hs).comp_hasFDerivAt z hsq
  have hnorm : HasFDerivAt (fun x : ℂ => ‖x‖)
      ((1 / (2 * ‖z‖)) • ((2 : ℝ) • vacuumRadialInnerCLM z)) z := by
    simpa only [Function.comp_def, ← Complex.norm_def] using hroot
  apply hnorm.congr_fderiv
  apply ContinuousLinearMap.ext
  intro h
  change (1 / (2 * ‖z‖)) * (2 * vacuumRadialInnerCLM z h) =
    ‖z‖⁻¹ * vacuumRadialInnerCLM z h
  field_simp [hr] <;> ring

/-- A genuine continuous real-linear operator. The second summand comes
from differentiating the inverse modulus and multiplying by z. -/
def vacuumRadialProjectionDerivative (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ‖z‖⁻¹ • ContinuousLinearMap.id ℝ ℂ +
    ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • vacuumRadialInnerCLM z)).smulRight z

/-- Explicit application of the derivative to every complex direction h.
All real scalars are embedded in ℂ; `star` on ℂ is complex conjugation. -/
theorem vacuumRadialProjectionDerivative_apply (z h : ℂ) :
    vacuumRadialProjectionDerivative z h =
      (h - (((star z * h).re / ‖z‖ ^ 2 : ℝ) : ℂ) * z) / (‖z‖ : ℂ) := by
  change (‖z‖⁻¹ : ℝ) • h +
      ((-(‖z‖ ^ 2)⁻¹) * (‖z‖⁻¹ * vacuumRadialInnerCLM z h) : ℝ) • z = _
  rw [vacuumRadialInnerCLM_apply]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_inv, Complex.ofReal_div, div_eq_mul_inv]
  ring

/-- The actual piecewise radial projection has the displayed real Fréchet
 derivative at every nonzero z. No complex-holomorphic derivative is claimed. -/
theorem vacuumRadialProjection_hasFDerivAt (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt vacuumRadialProjection (vacuumRadialProjectionDerivative z) z := by
  have hr : ‖z‖ ≠ 0 := fun h => hz (norm_eq_zero.mp h)
  have hnorm := vacuum_hasFDerivAt_norm z hz
  have hinv : HasFDerivAt (fun x : ℂ => ‖x‖⁻¹)
      ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • vacuumRadialInnerCLM z)) z :=
    (hasDerivAt_inv hr).comp_hasFDerivAt z hnorm
  have hid : HasFDerivAt (fun x : ℂ => x) (ContinuousLinearMap.id ℝ ℂ) z :=
    hasFDerivAt_id z
  have hprod : HasFDerivAt (fun x : ℂ => (‖x‖⁻¹ : ℝ) • x)
      (vacuumRadialProjectionDerivative z) z :=
    hinv.smul hid
  -- The functions agree on an actual neighborhood of z, since z ≠ 0.
  apply hprod.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with x hx
  simp only [vacuumRadialProjection, if_neg hx, Complex.real_smul,
    Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- Hence the actual Mathlib `fderiv` has the requested formula. -/
theorem vacuumRadialProjection_fderiv_apply (z : ℂ) (hz : z ≠ 0) (h : ℂ) :
    fderiv ℝ vacuumRadialProjection z h =
      (h - (((star z * h).re / ‖z‖ ^ 2 : ℝ) : ℂ) * z) / (‖z‖ : ℂ) := by
  rw [(vacuumRadialProjection_hasFDerivAt z hz).fderiv]
  exact vacuumRadialProjectionDerivative_apply z h

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.vacuumRadialInnerCLM_apply
#print axioms AbrikosovQuarticPotential.vacuumRadialProjectionDerivative_apply
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_hasFDerivAt
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_fderiv_apply
