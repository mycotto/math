import AbrikosovGLVacuumProjectionAwayZero

/-!
# Abrikosov: sharp Lipschitz constant of the vacuum radial projection

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported local modules first. The existing radial projection and
its Lipschitz upper bound are reused; no upper-bound proof is repeated.
The two witnesses are the actual complex numbers δ and -δ, both on the
boundary of the exterior region. The result is solely a pointwise metric
optimality statement, with no gradient or energy claim.
Validation: source review only; no Lean/Lake executable is available here.
Compilation and the kernel audit commands below have not been executed.
-/

open scoped NNReal

namespace AbrikosovQuarticPotential

noncomputable section

/-- Exact distance between antipodal real points in the complex plane. -/
private theorem projectionSharp_antipodal_dist (r : ℝ) (hr : 0 ≤ r) :
    dist (r : ℂ) (-(r : ℂ)) = 2 * r := by
  calc
    dist (r : ℂ) (-(r : ℂ)) = ‖((r - -r : ℝ) : ℂ)‖ := by
      rw [dist_eq_norm, Complex.ofReal_sub, Complex.ofReal_neg]
    _ = r - -r := Complex.norm_of_nonneg (by linarith only [hr])
    _ = 2 * r := by ring

/-- The explicit antipodal points lie on the boundary of the exterior
region, project to 1 and -1, and attain the ratio 1/δ. -/
theorem vacuumRadialProjection_antipodal_witness (δ : ℝ) (hδ : 0 < δ) :
    ‖(δ : ℂ)‖ = δ ∧ ‖(-(δ : ℂ))‖ = δ ∧
    vacuumRadialProjection (δ : ℂ) = 1 ∧
    vacuumRadialProjection (-(δ : ℂ)) = -1 ∧
    dist (δ : ℂ) (-(δ : ℂ)) = 2 * δ ∧
    dist (vacuumRadialProjection (δ : ℂ))
      (vacuumRadialProjection (-(δ : ℂ))) = 2 := by
  classical
  have hz : (δ : ℂ) ≠ 0 := by
    intro hz0
    have hzero : δ = 0 := by
      simpa only [Complex.ofReal_re, Complex.zero_re] using
        congrArg Complex.re hz0
    exact (ne_of_gt hδ) hzero
  have hw : -(δ : ℂ) ≠ 0 := neg_ne_zero.mpr hz
  have hnorm : ‖(δ : ℂ)‖ = δ := Complex.norm_of_nonneg hδ.le
  have hnormNeg : ‖(-(δ : ℂ))‖ = δ := by
    rw [norm_neg, hnorm]
  have hpz : vacuumRadialProjection (δ : ℂ) = 1 := by
    rw [vacuumRadialProjection, if_neg hz, hnorm, div_self hz]
  have hpw : vacuumRadialProjection (-(δ : ℂ)) = -1 := by
    rw [vacuumRadialProjection, if_neg hw, hnormNeg, neg_div, div_self hz]
  have hpdist : dist (vacuumRadialProjection (δ : ℂ))
      (vacuumRadialProjection (-(δ : ℂ))) = 2 := by
    rw [hpz, hpw]
    simpa only [Complex.ofReal_one, mul_one] using
      projectionSharp_antipodal_dist 1 zero_le_one
  exact ⟨hnorm, hnormNeg, hpz, hpw,
    projectionSharp_antipodal_dist δ hδ.le, hpdist⟩

/-- The imported constant 1/δ is the least of all nonnegative real
Lipschitz constants on the entire exterior region, for every δ > 0.
The lower bound on any proposed constant follows by testing δ and -δ. -/
theorem vacuumRadialProjection_lipschitzOnWith_awayZero_isLeast
    (δ : ℝ) (hδ : 0 < δ) :
    IsLeast
      {K : ℝ≥0 | LipschitzOnWith K vacuumRadialProjection
        {z : ℂ | δ ≤ ‖z‖}}
      (⟨1 / δ, div_nonneg zero_le_one hδ.le⟩ : ℝ≥0) := by
  refine ⟨vacuumRadialProjection_lipschitzOnWith_awayZero δ hδ, ?_⟩
  intro K hK
  change LipschitzOnWith K vacuumRadialProjection {z : ℂ | δ ≤ ‖z‖} at hK
  obtain ⟨hnorm, hnormNeg, _hpz, _hpw, hdist, hpdist⟩ :=
    vacuumRadialProjection_antipodal_witness δ hδ
  have hz : (δ : ℂ) ∈ {z : ℂ | δ ≤ ‖z‖} := by
    change δ ≤ ‖(δ : ℂ)‖
    rw [hnorm]
  have hw : -(δ : ℂ) ∈ {z : ℂ | δ ≤ ‖z‖} := by
    change δ ≤ ‖(-(δ : ℂ))‖
    rw [hnormNeg]
  have htest := hK.dist_le_mul (δ : ℂ) hz (-(δ : ℂ)) hw
  rw [hdist, hpdist] at htest
  change 1 / δ ≤ (K : ℝ)
  apply (div_le_iff₀ hδ).2
  nlinarith only [htest]

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_lipschitzOnWith_awayZero
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_antipodal_witness
#print axioms AbrikosovQuarticPotential.vacuumRadialProjection_lipschitzOnWith_awayZero_isLeast
