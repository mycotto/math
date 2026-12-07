import AbrikosovGLVacuumRadialProjection

/-!
# Abrikosov: quantitative radial projection away from the origin

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build AbrikosovGLVacuumRadialProjection and its local imports first.
We reuse the actual complex projection and its unit-modulus theorem.
The upstream factorization lemma is private, so its nonzero case is
proved locally. Only a pointwise metric identity and its Lipschitz
consequence are proved here; no integral or gradient claim is made.
Validation: source review only; compilation and kernel audit not run.
-/

open scoped NNReal

namespace AbrikosovQuarticPotential

noncomputable section

/-- The nonzero case of the radial factorization, using the imported
projection rather than introducing another definition. -/
private theorem awayZero_factor (z : ℂ) (hz : z ≠ 0) :
    z = (‖z‖ : ℂ) * vacuumRadialProjection z := by
  classical
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by
    intro h
    apply hz
    apply norm_eq_zero.mp
    simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re h
  rw [vacuumRadialProjection, if_neg hz,
    mul_comm (‖z‖ : ℂ) (z / (‖z‖ : ℂ)), div_mul_cancel₀ _ hnorm]

/-- The metric square identity for two unit complex directions and real
radial coefficients. This is derived in the genuine real and imaginary
coordinates of ℂ, with no assumed vector identity. -/
private theorem unitDirections_dist_sq (r s : ℝ) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (dist ((r : ℂ) * u) ((s : ℂ) * v)) ^ 2 =
      (r - s) ^ 2 + r * s * (dist u v) ^ 2 := by
  have hu2 : u.re * u.re + u.im * u.im = 1 := by
    calc
      _ = Complex.normSq u := (Complex.normSq_apply u).symm
      _ = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hv2 : v.re * v.re + v.im * v.im = 1 := by
    calc
      _ = Complex.normSq v := (Complex.normSq_apply v).symm
      _ = 1 := by rw [Complex.normSq_eq_norm_sq, hv, one_pow]
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    add_zero, zero_add]
  linear_combination (r ^ 2 - r * s) * hu2 + (s ^ 2 - r * s) * hv2

/-- Exact radial/angular decomposition of squared Euclidean distance for
nonzero complex numbers. The unit directions are the actual projection. -/
theorem vacuumRadialProjection_dist_sq_decomposition
    (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (dist z w) ^ 2 = (‖z‖ - ‖w‖) ^ 2 +
      ‖z‖ * ‖w‖ * (dist (vacuumRadialProjection z) (vacuumRadialProjection w)) ^ 2 := by
  calc
    (dist z w) ^ 2 =
        (dist ((‖z‖ : ℂ) * vacuumRadialProjection z)
          ((‖w‖ : ℂ) * vacuumRadialProjection w)) ^ 2 :=
      congrArg₂ (fun a b : ℂ => (dist a b) ^ 2)
        (awayZero_factor z hz) (awayZero_factor w hw)
    _ = _ := unitDirections_dist_sq ‖z‖ ‖w‖
      (vacuumRadialProjection z) (vacuumRadialProjection w)
      (vacuumRadialProjection_norm z) (vacuumRadialProjection_norm w)

/-- A positive lower bound on both moduli gives the pointwise Lipschitz
estimate with constant 1/δ, even when the segment between the two points
passes through the excluded disk. -/
theorem vacuumRadialProjection_dist_le_inv_mul_dist
    (δ : ℝ) (hδ : 0 < δ) (z w : ℂ)
    (hz : δ ≤ ‖z‖) (hw : δ ≤ ‖w‖) :
    dist (vacuumRadialProjection z) (vacuumRadialProjection w) ≤
      (1 / δ) * dist z w := by
  have hz0 : z ≠ 0 := by
    intro h
    have hp : 0 < ‖z‖ := hδ.trans_le hz
    simp [h] at hp
  have hw0 : w ≠ 0 := by
    intro h
    have hp : 0 < ‖w‖ := hδ.trans_le hw
    simp [h] at hp
  let d : ℝ := dist (vacuumRadialProjection z) (vacuumRadialProjection w)
  change d ≤ (1 / δ) * dist z w
  have hd0 : 0 ≤ d := dist_nonneg
  have hprod : δ ^ 2 ≤ ‖z‖ * ‖w‖ := by
    simpa only [pow_two] using mul_le_mul hz hw hδ.le (norm_nonneg z)
  have hid : (dist z w) ^ 2 = (‖z‖ - ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * d ^ 2 :=
    vacuumRadialProjection_dist_sq_decomposition z w hz0 hw0
  have hsq : (δ * d) ^ 2 ≤ (dist z w) ^ 2 := by
    calc
      (δ * d) ^ 2 = δ ^ 2 * d ^ 2 := by ring
      _ ≤ (‖z‖ * ‖w‖) * d ^ 2 :=
        mul_le_mul_of_nonneg_right hprod (sq_nonneg d)
      _ ≤ (dist z w) ^ 2 := by
        rw [hid]
        linarith only [sq_nonneg (‖z‖ - ‖w‖)]
  have hmul : δ * d ≤ dist z w :=
    (sq_le_sq₀ (mul_nonneg hδ.le hd0) dist_nonneg).mp hsq
  calc
    d ≤ dist z w / δ := (le_div_iff₀ hδ).2 (by
      rw [mul_comm d δ]
      exact hmul)
    _ = (1 / δ) * dist z w := by ring

/-- The standard Mathlib Lipschitz-on-a-set statement, with the exact
nonnegative real constant 1/δ on the full exterior region. -/
theorem vacuumRadialProjection_lipschitzOnWith_awayZero
    (δ : ℝ) (hδ : 0 < δ) :
    LipschitzOnWith (⟨1 / δ, div_nonneg zero_le_one hδ.le⟩ : ℝ≥0)
      vacuumRadialProjection {z : ℂ | δ ≤ ‖z‖} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  change dist (vacuumRadialProjection z) (vacuumRadialProjection w) ≤
    (1 / δ) * dist z w
  exact vacuumRadialProjection_dist_le_inv_mul_dist δ hδ z w hz hw

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_norm
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_dist_sq_decomposition
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_dist_le_inv_mul_dist
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_lipschitzOnWith_awayZero
