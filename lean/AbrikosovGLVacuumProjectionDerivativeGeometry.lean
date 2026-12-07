import AbrikosovGLVacuumProjectionDerivative
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Geometry of the real derivative of the complex vacuum radial projection

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The actual continuous real-linear derivative is imported unchanged.
For z ≠ 0, the real radial and tangential directions z and I*z give a
Pythagorean decomposition of every complex direction. The derivative kills
z and scales I*z by the inverse radius. Testing that tangent gives the
matching lower bound for the genuine continuous-linear-map operator norm.

Validation status: source review only; Lean/Lake are unavailable in this
container. Neither elaboration nor the kernel audit has been executed.
-/

namespace AbrikosovQuarticPotential

noncomputable section

/-- The derivative vanishes on the radial direction. -/
theorem vacuumRadialProjectionDerivative_radial (z : ℂ) (hz : z ≠ 0) :
    vacuumRadialProjectionDerivative z z = 0 := by
  have hr : ‖z‖ ≠ 0 := fun h => hz (norm_eq_zero.mp h)
  have hr2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hinner : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    ring
  rw [vacuumRadialProjectionDerivative_apply, hinner, div_self hr2,
    Complex.ofReal_one, one_mul, sub_self, zero_div]

/-- The tangential direction is real-orthogonal to z and the derivative
acts on it by real scalar multiplication by the inverse radius. -/
theorem vacuumRadialProjectionDerivative_tangential (z : ℂ) :
    vacuumRadialProjectionDerivative z (Complex.I * z) =
      (‖z‖⁻¹ : ℝ) • (Complex.I * z) := by
  have hinner : (star z * (Complex.I * z)).re = 0 := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  rw [vacuumRadialProjectionDerivative_apply, hinner, zero_div,
    Complex.ofReal_zero, zero_mul, sub_zero]
  simp only [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv]
  ring

/-- Every direction has a real radial/tangential decomposition, with
explicit coefficients obtained from the true complex coordinates. -/
private theorem vacuumProjectionGeometry_decompose (z h : ℂ) (hz : z ≠ 0) :
    ∃ a b : ℝ, h = a • z + b • (Complex.I * z) := by
  have hs : Complex.normSq z ≠ 0 :=
    fun hs0 => hz (Complex.normSq_eq_zero.mp hs0)
  refine ⟨(star z * h).re / Complex.normSq z,
    (star z * h).im / Complex.normSq z, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    field_simp [hs] <;> simp only [Complex.normSq_apply] <;> ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    field_simp [hs] <;> simp only [Complex.normSq_apply] <;> ring

/-- Pythagoras for the real-orthogonal directions z and I*z. This is the
true Euclidean complex modulus, not the norm of a product type. -/
private theorem vacuumProjectionGeometry_pythagoras (z : ℂ) (a b : ℝ) :
    ‖a • z + b • (Complex.I * z)‖ ^ 2 =
      (a ^ 2 + b ^ 2) * ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The pointwise upper bound follows by deleting the radial component
in the orthogonal decomposition. -/
private theorem vacuumProjectionGeometry_apply_norm_le (z : ℂ) (hz : z ≠ 0)
    (h : ℂ) :
    ‖vacuumRadialProjectionDerivative z h‖ ≤ ‖z‖⁻¹ * ‖h‖ := by
  obtain ⟨a, b, hab⟩ := vacuumProjectionGeometry_decompose z h hz
  have hsplit : ‖h‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖z‖ ^ 2 := by
    calc
      ‖h‖ ^ 2 = ‖a • z + b • (Complex.I * z)‖ ^ 2 :=
        congrArg (fun t : ℂ => ‖t‖ ^ 2) hab
      _ = _ := vacuumProjectionGeometry_pythagoras z a b
  have hb : ‖b • (Complex.I * z)‖ ^ 2 = b ^ 2 * ‖z‖ ^ 2 := by
    simpa using vacuumProjectionGeometry_pythagoras z 0 b
  have hsq : ‖b • (Complex.I * z)‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [hb, hsplit]
    nlinarith only [mul_nonneg (sq_nonneg a) (sq_nonneg ‖z‖)]
  have htan : ‖b • (Complex.I * z)‖ ≤ ‖h‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hD : vacuumRadialProjectionDerivative z h =
      (‖z‖⁻¹ : ℝ) • (b • (Complex.I * z)) := by
    calc
      vacuumRadialProjectionDerivative z h =
          vacuumRadialProjectionDerivative z (a • z + b • (Complex.I * z)) :=
        congrArg (fun t : ℂ => vacuumRadialProjectionDerivative z t) hab
      _ = b • ((‖z‖⁻¹ : ℝ) • (Complex.I * z)) := by
        simp only [map_add, map_smul, vacuumRadialProjectionDerivative_radial z hz,
          vacuumRadialProjectionDerivative_tangential, smul_zero, zero_add]
      _ = _ := by rw [smul_smul, smul_smul, mul_comm b]
  have hinv : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg z)
  rw [hD, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
  exact mul_le_mul_of_nonneg_left htan hinv

/-- Exact operator norm of the imported continuous real-linear map, with
attainment in the nonzero tangential direction I*z. -/
theorem vacuumRadialProjectionDerivative_opNorm (z : ℂ) (hz : z ≠ 0) :
    ‖vacuumRadialProjectionDerivative z‖ = 1 / ‖z‖ := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr hr.le
  have hupper : ‖vacuumRadialProjectionDerivative z‖ ≤ ‖z‖⁻¹ :=
    (vacuumRadialProjectionDerivative z).opNorm_le_bound hinv
      (vacuumProjectionGeometry_apply_norm_le z hz)
  have ht : ‖Complex.I * z‖ = ‖z‖ := by
    rw [Complex.norm_mul, Complex.norm_I, one_mul]
  have htD : ‖vacuumRadialProjectionDerivative z (Complex.I * z)‖ = 1 := by
    rw [vacuumRadialProjectionDerivative_tangential, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hinv, ht, inv_mul_cancel₀ (ne_of_gt hr)]
  have htest := (vacuumRadialProjectionDerivative z).le_opNorm (Complex.I * z)
  rw [htD, ht] at htest
  have hlower : 1 / ‖z‖ ≤ ‖vacuumRadialProjectionDerivative z‖ :=
    (div_le_iff₀ hr).2 htest
  exact le_antisymm (by simpa only [one_div] using hupper) hlower

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.vacuumRadialProjectionDerivative_apply
#print axioms AbrikosovQuarticPotential.vacuumRadialProjectionDerivative_radial
#print axioms AbrikosovQuarticPotential.vacuumRadialProjectionDerivative_tangential
#print axioms AbrikosovQuarticPotential.vacuumRadialProjectionDerivative_opNorm
