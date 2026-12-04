import GoebelBallNorm

/-!
The inverse identity from §3 of `goebel-positive-displacement.tex`.
The definitions and norm identity are imported from GoebelBallNorm.
No finite-dimensionality or completeness is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace BallNorm24813915

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inverse identity on the entire closed unit ball. -/
theorem ballH_neg_inverse (c v : E) (hc : ‖c‖ < 1) (hv : ‖v‖ ≤ 1) :
    ballH (-c) (ballH c v) = v := by
  let s : ℝ := ballS c
  let d : ℝ := inner ℝ c v
  let t : ℝ := 1 + d
  let w : E := ballH c v
  -- Use the existing norm identity, not a new proof of it.
  obtain ⟨hsden, htpos, hnorm⟩ := ball_norm_identity c v hc hv
  change 0 < 1 + s at hsden
  change 0 < t at htpos
  change 1 - ‖w‖ ^ 2 = s ^ 2 * (1 - ‖v‖ ^ 2) / t ^ 2 at hnorm
  have hvsq : 0 ≤ 1 - ‖v‖ ^ 2 := by
    have hp : 0 ≤ (1 - ‖v‖) * (1 + ‖v‖) :=
      mul_nonneg (sub_nonneg.mpr hv) (by positivity)
    nlinarith only [hp]
  have hwsq : 0 ≤ 1 - ‖w‖ ^ 2 := by
    rw [hnorm]
    exact div_nonneg (mul_nonneg (sq_nonneg s) hvsq) (sq_nonneg t)
  have hwball : ‖w‖ ≤ 1 := by
    by_contra! h
    have hp : 0 < (‖w‖ - 1) * (‖w‖ + 1) :=
      mul_pos (sub_pos.mpr h) (by positivity)
    nlinarith only [hwsq, hp]
  have hcneg : ‖-c‖ < 1 := by simpa only [norm_neg] using hc
  have hbackpos : 0 < 1 + inner ℝ (-c) w :=
    ballH_denom_pos (-c) w hcneg hwball
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := ballS_sq c hc
  have hq : ‖c‖ ^ 2 = 1 - s ^ 2 := by linarith only [hs_sq]
  have ht : t = 1 + d := rfl
  have htne : 1 + d ≠ 0 := ne_of_gt htpos
  have hsne : 1 + s ≠ 0 := ne_of_gt hsden

  -- Reuse the existing inner-product identity for B_c.
  have hinner : inner ℝ c w = t⁻¹ * (‖c‖ ^ 2 + d) := by
    change inner ℝ c (t⁻¹ • (c + ballB c v)) = _
    rw [real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      (ballB_identities c v hc).1]
  have hBneg : ballB (-c) w = ballB c w := by
    simp only [ballB, ballS, norm_neg, inner_neg_left, neg_div,
      neg_smul, smul_neg, neg_neg]

  -- The second denominator equals s²/t.
  have hden : 1 + inner ℝ (-c) w = s ^ 2 / t := by
    rw [inner_neg_left, hinner, hq, ht]
    field_simp [htne] <;> ring

  -- The coefficient of c vanishes in the second numerator.
  have hvc : s * (t⁻¹ * s) = s ^ 2 / t := by
    rw [div_eq_mul_inv]
    ring
  have hcc : -1 + s * t⁻¹ + s * (t⁻¹ * (d / (1 + s))) +
      (t⁻¹ * (‖c‖ ^ 2 + d)) / (1 + s) = 0 := by
    rw [hq, ht]
    field_simp [htne, hsne] <;> ring
  have hw : w = t⁻¹ • (c + (s • v + (d / (1 + s)) • c)) := rfl
  have hnum : -c + ballB (-c) w = (s ^ 2 / t) • v := by
    rw [hBneg]
    change -c + (s • w + (inner ℝ c w / (1 + s)) • c) = _
    rw [hinner]
    calc
      -c + (s • w + ((t⁻¹ * (‖c‖ ^ 2 + d)) / (1 + s)) • c) =
          (s * (t⁻¹ * s)) • v +
            (-1 + s * t⁻¹ + s * (t⁻¹ * (d / (1 + s))) +
              (t⁻¹ * (‖c‖ ^ 2 + d)) / (1 + s)) • c := by
        rw [hw]
        simp only [smul_add, smul_smul, add_smul, neg_smul, one_smul,
          mul_assoc] <;> abel
      _ = (s ^ 2 / t) • v := by
        rw [hvc, hcc, zero_smul, add_zero]

  -- Cancel the same positive scalar in numerator and denominator.
  change (1 + inner ℝ (-c) w)⁻¹ • (-c + ballB (-c) w) = v
  rw [hnum, ← hden, smul_smul, inv_mul_cancel₀ (ne_of_gt hbackpos), one_smul]

end BallNorm24813915

#print axioms BallNorm24813915.ballH_neg_inverse
