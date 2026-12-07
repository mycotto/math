import AbrikosovGLPotentialRemainder

/-!
# Abrikosov: exact vacuum gap of the Ginzburg--Landau potential

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported local modules first. This file uses the original
`AbrikosovQuarticPotential.glPotential` on actual complex numbers, and the
standard complex norm (not an abstract radial variable).
Only the potential, its minimum, and its radial gap are considered.
Validation: source review only; compilation and kernel audit not run here.
-/

namespace AbrikosovQuarticPotential

noncomputable section

/-- Exact gap above the vacuum value in the original norm-square convention. -/
theorem glPotential_vacuum_gap_exact_normSq (z : ℂ) :
    glPotential z + 1 / 2 = (Complex.normSq z - 1) ^ 2 / 2 := by
  unfold glPotential
  ring

/-- The same identity in terms of the genuine complex modulus. -/
theorem glPotential_vacuum_gap_exact (z : ℂ) :
    glPotential z + 1 / 2 = (‖z‖ ^ 2 - 1) ^ 2 / 2 := by
  rw [glPotential_vacuum_gap_exact_normSq, Complex.normSq_eq_norm_sq]

/-- The potential is bounded below by the vacuum value -1/2. -/
theorem glPotential_vacuum_lower (z : ℂ) :
    -(1 / 2 : ℝ) ≤ glPotential z := by
  have h := glPotential_vacuum_gap_exact z
  linarith only [h, sq_nonneg (‖z‖ ^ 2 - 1)]

/-- Equality holds precisely on the unit circle in the complex plane. -/
theorem glPotential_vacuum_eq_iff (z : ℂ) :
    glPotential z = -(1 / 2 : ℝ) ↔ ‖z‖ = 1 := by
  have hgap := glPotential_vacuum_gap_exact z
  constructor
  · intro heq
    have hz : (‖z‖ ^ 2 - 1) ^ 2 = 0 := by
      linarith only [hgap, heq]
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [pow_two] at hz
      rcases mul_eq_zero.mp hz with h | h <;> exact sub_eq_zero.mp h
    have hfactor : (‖z‖ - 1) * (‖z‖ + 1) = 0 := by
      nlinarith only [hsq]
    have hpos : 0 < ‖z‖ + 1 := by linarith only [norm_nonneg z]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hpos))
  · intro hz
    rw [hz] at hgap
    norm_num at hgap
    linarith only [hgap]

/-- The lower bound is actually attained, so it is the minimum. -/
theorem glPotential_vacuum_isLeast :
    IsLeast (Set.range glPotential) (-(1 / 2 : ℝ)) := by
  refine ⟨⟨(1 : ℂ), (glPotential_vacuum_eq_iff (1 : ℂ)).2 (by simp)⟩, ?_⟩
  rintro y ⟨z, rfl⟩
  exact glPotential_vacuum_lower z

/-- The exact gap also controls the squared radial distance to the unit
circle. This is a pointwise potential estimate only. -/
theorem glPotential_vacuum_gap_ge_norm (z : ℂ) :
    (‖z‖ - 1) ^ 2 / 2 ≤ glPotential z + 1 / 2 := by
  have hfactor : (1 : ℝ) ≤ (‖z‖ + 1) ^ 2 := by
    nlinarith only [norm_nonneg z, sq_nonneg ‖z‖]
  have hmul := mul_le_mul_of_nonneg_right hfactor (sq_nonneg (‖z‖ - 1))
  calc
    (‖z‖ - 1) ^ 2 / 2 ≤ ((‖z‖ + 1) ^ 2 * (‖z‖ - 1) ^ 2) / 2 := by
      exact div_le_div_of_nonneg_right (by simpa only [one_mul] using hmul) (by norm_num)
    _ = glPotential z + 1 / 2 := by
      rw [glPotential_vacuum_gap_exact]
      ring

end
end AbrikosovQuarticPotential

#print axioms AbrikosovQuarticPotential.glPotential_vacuum_gap_exact_normSq
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_gap_exact
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_lower
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_eq_iff
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_isLeast
#print axioms AbrikosovQuarticPotential.glPotential_vacuum_gap_ge_norm
