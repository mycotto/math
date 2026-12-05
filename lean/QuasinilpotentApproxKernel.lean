import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximate kernel vectors, the spectrum step of DOI 10.5281/zenodo.24740511. -/
namespace QuasinilpotentApproxKernel

open Filter Topology

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem approxKernelVector_of_powerRoot_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    (S : E →L[ℂ] E) (δ : ℝ) (hδ : 0 < δ)
    (hroot :
      Tendsto
        (fun n : ℕ =>
          Real.rpow ‖S ^ n‖ (1 / (n : ℝ)))
        atTop (𝓝 (0 : ℝ))) :
    ∃ v : E, ‖v‖ = 1 ∧ ‖S v‖ < δ := by
  by_contra h
  have hno : ∀ v : E, ‖v‖ = 1 → δ ≤ ‖S v‖ := by
    intro v hv
    by_contra hnot
    exact h ⟨v, hv, lt_of_not_ge hnot⟩

  have hunit (x : E) (hx : x ≠ 0) :
      ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc
      ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖
          = ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ * ‖x‖ := by rw [norm_smul]
      _ = |‖x‖⁻¹| * ‖x‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr hxpos.le)]
        field_simp [ne_of_gt hxpos]

  have hpoint : ∀ x : E, δ * ‖x‖ ≤ ‖S x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnormne : ‖x‖ ≠ 0 := ne_of_gt hxpos
      let v : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hv : ‖v‖ = 1 := by
        exact hunit x hx
      have hvδ : δ ≤ ‖S v‖ := hno v hv
      have hSv : ‖S v‖ = ‖x‖⁻¹ * ‖S x‖ := by
        dsimp [v]
        calc
          ‖S (((‖x‖⁻¹ : ℝ) : ℂ) • x)‖
              = ‖((‖x‖⁻¹ : ℝ) : ℂ) • S x‖ := by rw [map_smul]
          _ = ‖((‖x‖⁻¹ : ℝ) : ℂ)‖ * ‖S x‖ := by rw [norm_smul]
          _ = ‖x‖⁻¹ * ‖S x‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      rw [hSv] at hvδ
      calc
        δ * ‖x‖ ≤ (‖x‖⁻¹ * ‖S x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hvδ (norm_nonneg x)
        _ = ‖S x‖ := by field_simp [hnormne]

  have hpow : ∀ n : ℕ, ∀ x : E, δ ^ n * ‖x‖ ≤ ‖(S ^ n) x‖ := by
    intro n
    induction n with
    | zero =>
        intro x
        simp
    | succ n ih =>
        intro x
        simp only [pow_succ, mul_apply_eq_comp]
        calc
          (δ ^ n * δ) * ‖x‖ = δ ^ n * (δ * ‖x‖) := by ring
          _ ≤ δ ^ n * ‖S x‖ :=
            mul_le_mul_of_nonneg_left (hpoint x) (pow_nonneg hδ.le n)
          _ ≤ ‖(S ^ n) (S x)‖ := ih (S x)

  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let u : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hu : ‖u‖ = 1 := by
    exact hunit x hx
  have hpowOp : ∀ m : ℕ, δ ^ m ≤ ‖S ^ m‖ := by
    intro m
    calc
      δ ^ m = δ ^ m * ‖u‖ := by rw [hu]; ring
      _ ≤ ‖(S ^ m) u‖ := hpow m u
      _ ≤ ‖S ^ m‖ * ‖u‖ := (S ^ m).le_opNorm u
      _ = ‖S ^ m‖ := by rw [hu]; ring

  have hsmall :
      ∀ᶠ n : ℕ in atTop,
        Real.rpow ‖S ^ n‖ (1 / (n : ℝ)) < δ := by
    filter_upwards
        [hroot.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)] with n hn
    have habs :
        |Real.rpow ‖S ^ n‖ (1 / (n : ℝ))| < δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    exact (abs_lt.mp habs).2

  obtain ⟨m, hm, hnsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  have hm0 : m ≠ 0 := by omega
  have hrootδ : Real.rpow (δ ^ m) (1 / (m : ℝ)) = δ := by
    simpa [one_div] using
      (Real.pow_rpow_inv_natCast (x := δ) (n := m) hδ.le hm0)
  have hrootle : δ ≤ Real.rpow ‖S ^ m‖ (1 / (m : ℝ)) := by
    rw [← hrootδ]
    exact Real.rpow_le_rpow (pow_nonneg hδ.le m) (hpowOp m) (by positivity)
  exact (not_lt_of_ge hrootle) hnsmall

#print axioms approxKernelVector_of_powerRoot_tendsto_zero

end QuasinilpotentApproxKernel
