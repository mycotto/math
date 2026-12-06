import AudenaertP4PSDWeightedEndpoint

/-!
# Audenaert p = 4: sharpness in the PSD weighted endpoint region

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream verified blobs (mycotto/math, lean/):
* AudenaertP4PSDWeightedEndpoint.lean: 2186f3da13b4228a3981188da5753f31ea99760c
* AudenaertP4PSDQuarter.lean: 998fe0fc892d0a6497c6a558d3076b077f356e0d

Only the missing sharpness statement is proved. The existing upper bound,
PSD family, fourth-trace excess and Frobenius-square definition are reused.
The proof supplies a positive real parameter for every strictly smaller
coefficient, including negative coefficients and zero weights. No
asymptotic hypothesis or additional positivity premise is used.
Build the local upstream imports first. Kernel audit commands follow.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP4

noncomputable section

/-- Exact weighted numerator on the verified PSD family. Use the existing
one-by-one norm evaluations and the two polarization formulas. -/
theorem gram_excess_endpoint_family_weighted_values
    (s a b : ℝ) (hs : 0 < s) :
    let A := gramExcessRealBlock s
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock (1 / s)
    frobeniusSq (a • (A * B) + b • (B * D)) =
      a ^ 2 * s ^ 2 + b ^ 2 * (1 / s) ^ 2 + 2 * a * b := by
  dsimp only
  let A := gramExcessRealBlock s
  let B : Matrix (Fin 1) (Fin 1) ℂ := 1
  let D := gramExcessRealBlock (1 / s)
  let X := A * B
  let Y := B * D
  change frobeniusSq (a • X + b • Y) =
    a ^ 2 * s ^ 2 + b ^ 2 * (1 / s) ^ 2 + 2 * a * b
  have hv := gram_excess_real_one_by_one_values s (1 / s)
  dsimp only at hv
  have hx : frobeniusSq X = s ^ 2 := hv.2.1
  have hy : frobeniusSq Y = (1 / s) ^ 2 := hv.2.2.1
  have hxy : frobeniusSq (X + Y) = (s + 1 / s) ^ 2 := hv.2.2.2
  have hmul : s * (1 / s) = 1 := by
    field_simp [ne_of_gt hs] <;> ring
  have hmix : (Matrix.trace (X * Yᴴ)).re = 1 := by
    have hp := frobeniusSq_add_rectangular_mixed_trace X Y
    rw [hx, hy, hxy] at hp
    nlinarith only [hp, hmul]
  rw [frobeniusSq_real_weighted_mixed_trace, hx, hy, hmix] <;> ring

/-- Explicit scalar witness when the first squared weight dominates the
proposed coefficient. This algebra works even for negative c and ab. -/
private theorem endpoint_scalar_witness (a b c : ℝ) (hc : c < a ^ 2 / 4) :
    ∃ s : ℝ, 0 < s ∧
      c * (4 * (s ^ 2 + 1 + (1 / s) ^ 2)) <
        a ^ 2 * s ^ 2 + b ^ 2 * (1 / s) ^ 2 + 2 * a * b := by
  let δ : ℝ := a ^ 2 - 4 * c
  let K : ℝ := 8 * |c| + |2 * a * b|
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith only [hc]
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  let s : ℝ := 1 + K / δ
  have hs1 : 1 ≤ s := by
    dsimp only [s]
    exact le_add_of_nonneg_right (div_nonneg hK hδ.le)
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hδs : δ * s = δ + K := by
    dsimp only [s]
    rw [mul_add, mul_one, mul_comm δ (K / δ), div_mul_cancel₀ _ (ne_of_gt hδ)]
  have hss : s ≤ s ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) hs.le]
  have hbig : K < δ * s ^ 2 := by
    calc
      K < δ + K := by linarith only [hδ]
      _ = δ * s := hδs.symm
      _ ≤ δ * s ^ 2 := mul_le_mul_of_nonneg_left hss hδ.le
  have hi0 : 0 ≤ 1 / s := div_nonneg zero_le_one hs.le
  have hi : 1 / s ≤ 1 :=
    (div_le_iff₀ hs).2 (by simpa only [one_mul] using hs1)
  have hi2 : (1 / s) ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hi0 zero_le_one).2 hi
  have hcomp1 : c * (1 + (1 / s) ^ 2) ≤ |c| * (1 + (1 / s) ^ 2) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have hcomp2 : |c| * (1 + (1 / s) ^ 2) ≤ |c| * 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [hi2]) (abs_nonneg c)
  have hE : c * (4 * (s ^ 2 + 1 + (1 / s) ^ 2)) ≤
      4 * c * s ^ 2 + 8 * |c| := by
    nlinarith only [hcomp1, hcomp2]
  change 8 * |c| + |2 * a * b| < (a ^ 2 - 4 * c) * s ^ 2 at hbig
  have hcross : -|2 * a * b| ≤ 2 * a * b := neg_abs_le _
  have hb : 0 ≤ b ^ 2 * (1 / s) ^ 2 :=
    mul_nonneg (sq_nonneg b) (sq_nonneg (1 / s))
  refine ⟨s, hs, ?_⟩
  nlinarith only [hE, hbig, hcross, hb]

/-- Every coefficient strictly below max(a^2,b^2)/4 fails on an actual
positive-semidefinite block matrix from the existing rank-one family.
In the second weight ordering we use the reciprocal of the scalar witness.
The region hypothesis is the domain of the imported upper bound; the
lower-bound witness itself does not require that hypothesis. Together
with that upper bound, this is sharpness on the requested region. -/
theorem gram_excess_psd_weighted_endpoint_optimal
    (a b c : ℝ) (_hab : 2 * a * b ≤ max (a ^ 2) (b ^ 2))
    (hc : c < max (a ^ 2) (b ^ 2) / 4) :
    ∃ s : ℝ, 0 < s ∧
      let A := gramExcessRealBlock s
      let B : Matrix (Fin 1) (Fin 1) ℂ := 1
      let D := gramExcessRealBlock (1 / s)
      (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
        0 < diagonalBlockGramExcess A B D ∧
        c * diagonalBlockGramExcess A B D <
          frobeniusSq (a • (A * B) + b • (B * D)) := by
  have hscalar : ∃ s : ℝ, 0 < s ∧
      c * (4 * (s ^ 2 + 1 + (1 / s) ^ 2)) <
        a ^ 2 * s ^ 2 + b ^ 2 * (1 / s) ^ 2 + 2 * a * b := by
    by_cases h : b ^ 2 ≤ a ^ 2
    · have hc' : c < a ^ 2 / 4 := by
        simpa only [max_eq_left h] using hc
      exact endpoint_scalar_witness a b c hc'
    · have h' : a ^ 2 ≤ b ^ 2 := le_of_lt (lt_of_not_ge h)
      have hc' : c < b ^ 2 / 4 := by
        simpa only [max_eq_right h'] using hc
      obtain ⟨t, ht, hw⟩ := endpoint_scalar_witness b a c hc'
      refine ⟨1 / t, div_pos zero_lt_one ht, ?_⟩
      have hinv : 1 / (1 / t) = t := by simp [one_div]
      rw [hinv]
      calc
        c * (4 * ((1 / t) ^ 2 + 1 + t ^ 2)) =
            c * (4 * (t ^ 2 + 1 + (1 / t) ^ 2)) := by ring
        _ < b ^ 2 * t ^ 2 + a ^ 2 * (1 / t) ^ 2 + 2 * b * a := hw
        _ = a ^ 2 * (1 / t) ^ 2 + b ^ 2 * t ^ 2 + 2 * a * b := by ring
  obtain ⟨s, hs, hw⟩ := hscalar
  have hv := gram_excess_quarter_family_values s hs
  have hn := gram_excess_endpoint_family_weighted_values s a b hs
  dsimp only at hv hn
  refine ⟨s, hs, hv.1, hv.2.2.2, ?_⟩
  change c * diagonalBlockGramExcess (gramExcessRealBlock s)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (gramExcessRealBlock (1 / s)) <
    frobeniusSq (a • (gramExcessRealBlock s * (1 : Matrix (Fin 1) (Fin 1) ℂ)) +
      b • ((1 : Matrix (Fin 1) (Fin 1) ℂ) * gramExcessRealBlock (1 / s)))
  rw [hv.2.1, hn]
  exact hw

end
end AudenaertP4

#print axioms AudenaertP4.gram_excess_quarter_family_values
#print axioms AudenaertP4.frobeniusSq_real_weighted_mixed_trace
#print axioms AudenaertP4.gram_excess_endpoint_family_weighted_values
#print axioms AudenaertP4.gram_excess_psd_weighted_endpoint_optimal
#print axioms AudenaertP4.mixed_frobeniusSq_le_weighted_endpoint_gram_excess_of_psd
