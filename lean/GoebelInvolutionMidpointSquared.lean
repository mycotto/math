import Mathlib

/-!
# Goebel: squared displacement at the midpoint of an involution

Target toolchain: Lean 4.33.1.
Target Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474.
The argument works in every real inner product space, without completeness.
The central identity is obtained from `parallelogram_law_with_norm`.
This source has not been kernel-checked in the current environment.
-/

set_option autoImplicit false

/-- The squared midpoint displacement bound for a Lipschitz involution. -/
theorem involution_midpoint_displacement_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : NNReal} (T : E → E) (hLip : LipschitzWith K T)
    (hInv : Function.Involutive T) (x : E) :
    let m : E := (1 / 2 : ℝ) • (x + T x)
    dist (T m) m ^ 2 ≤ (((K : ℝ) ^ 2 - 1) / 4) * dist (T x) x ^ 2 := by
  let m : E := (1 / 2 : ℝ) • (x + T x)
  change dist (T m) m ^ 2 ≤ (((K : ℝ) ^ 2 - 1) / 4) * dist (T x) x ^ 2

  -- Both distances from the midpoint to its endpoints are half the chord.
  have hmx : dist m x = (1 / 2 : ℝ) * dist (T x) x := by
    have hv : m - x = (1 / 2 : ℝ) • (T x - x) := by
      dsimp only [m]
      module
    simp only [dist_eq_norm, hv, norm_smul]
    norm_num [Real.norm_eq_abs]

  have hmt : dist m (T x) = (1 / 2 : ℝ) * dist (T x) x := by
    have hv : T x - m = (1 / 2 : ℝ) • (T x - x) := by
      dsimp only [m]
      module
    rw [dist_comm m (T x)]
    simp only [dist_eq_norm, hv, norm_smul]
    norm_num [Real.norm_eq_abs]

  -- The involution interchanges the two endpoints.
  have h1 : dist (T m) x ≤ (K : ℝ) * ((1 / 2 : ℝ) * dist (T x) x) := by
    have h := hLip.dist_le_mul m (T x)
    rw [hInv x, hmt] at h
    exact h
  have h2 : dist (T m) (T x) ≤ (K : ℝ) * ((1 / 2 : ℝ) * dist (T x) x) := by
    have h := hLip.dist_le_mul m x
    rw [hmx] at h
    exact h

  -- Apply the parallelogram identity to the two vectors based at T m.
  have hsum : (T m - x) + (T m - T x) = (2 : ℝ) • (T m - m) := by
    dsimp only [m]
    module
  have hdiff : (T m - x) - (T m - T x) = T x - x := by
    abel
  have hpar : 4 * dist (T m) m ^ 2 + dist (T x) x ^ 2 =
      2 * (dist (T m) x ^ 2 + dist (T m) (T x) ^ 2) := by
    have h := parallelogram_law_with_norm ℝ (T m - x) (T m - T x)
    rw [hsum, hdiff, norm_smul] at h
    norm_num [Real.norm_eq_abs] at h
    simp only [dist_eq_norm]
    nlinarith only [h]

  -- Square the endpoint bounds using nonnegativity of distances.
  have hs1 : dist (T m) x ^ 2 ≤
      ((K : ℝ) * ((1 / 2 : ℝ) * dist (T x) x)) ^ 2 := by
    have h0 : 0 ≤ dist (T m) x := dist_nonneg
    exact pow_le_pow_left₀ h0 h1 2
  have hs2 : dist (T m) (T x) ^ 2 ≤
      ((K : ℝ) * ((1 / 2 : ℝ) * dist (T x) x)) ^ 2 := by
    have h0 : 0 ≤ dist (T m) (T x) := dist_nonneg
    exact pow_le_pow_left₀ h0 h2 2

  nlinarith only [hpar, hs1, hs2]

#print axioms involution_midpoint_displacement_sq
