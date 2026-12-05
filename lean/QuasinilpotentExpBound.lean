import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential norm bound in §2 of DOI 10.5281/zenodo.24740511. -/
namespace QuasinilpotentExpBound

-- Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

theorem exp_power_envelope
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : A) (C ε u : ℝ)
    (_hC : 1 ≤ C) (_hε : 0 < ε)
    (hpow : ∀ n : ℕ, ‖S ^ n‖ ≤ C * ε ^ n) :
    ‖NormedSpace.exp (u • S)‖ ≤ C * Real.exp (|u| * ε) := by
  let a : ℝ := |u| * ε

  have hpower (n : ℕ) :
      ‖(u • S) ^ n‖ ≤ C * a ^ n := by
    rw [smul_pow]
    calc
      ‖u ^ n • S ^ n‖ = |u| ^ n * ‖S ^ n‖ := by
        simp [norm_smul, norm_pow, Real.norm_eq_abs]
      _ ≤ |u| ^ n * (C * ε ^ n) :=
        mul_le_mul_of_nonneg_left (hpow n) (by positivity)
      _ = C * a ^ n := by
        dsimp [a]
        rw [mul_pow]
        ring

  have hvector :
      HasSum
        (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (u • S) ^ n)
        (NormedSpace.exp (u • S)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := A) (u • S)

  have hscalar0 :
      HasSum
        (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • a ^ n)
        (NormedSpace.exp a) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) a

  have hscalar :
      HasSum
        (fun n : ℕ => C * (a ^ n / (n.factorial : ℝ)))
        (C * Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]
    have heq : (fun n : ℕ => C * (a ^ n / (n.factorial : ℝ))) =
        (fun n : ℕ => C * (((n.factorial : ℝ)⁻¹) • a ^ n)) := by
      funext n
      simp only [smul_eq_mul, div_eq_mul_inv]
      ring
    rw [heq]
    exact hscalar0.mul_left C

  have hterms (n : ℕ) :
      ‖((n.factorial : ℝ)⁻¹) • (u • S) ^ n‖ ≤
        C * (a ^ n / (n.factorial : ℝ)) := by
    have hfac : 0 ≤ (n.factorial : ℝ)⁻¹ := by positivity
    calc
      ‖((n.factorial : ℝ)⁻¹) • (u • S) ^ n‖ =
          (n.factorial : ℝ)⁻¹ * ‖(u • S) ^ n‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
      _ ≤ (n.factorial : ℝ)⁻¹ * (C * a ^ n) :=
        mul_le_mul_of_nonneg_left (hpower n) hfac
      _ = C * (a ^ n / (n.factorial : ℝ)) := by
        rw [div_eq_mul_inv]
        ring

  have hbound := HasSum.norm_le_of_bounded hvector hscalar hterms
  simpa [a] using hbound

#print axioms exp_power_envelope

end QuasinilpotentExpBound
