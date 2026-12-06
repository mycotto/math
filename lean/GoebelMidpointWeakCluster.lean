import Mathlib

/-!
# Demiclosedness of I - T at zero for a nonexpansive map

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Independent module: no local project imports are required.
The real inner-product space need not be finite-dimensional or complete.
We use the stated scalar weak convergence, a uniform norm bound, and a
vanishing residual. No strong convergence of u is assumed or proved.
This is not a weak convergence theorem for an entire midpoint orbit.

Validation: independently compiled with the pinned toolchain; audited below.
-/

open Filter
open scoped Topology NNReal RealInnerProductSpace

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The required pointwise comparison, with the actual residual
`ε = ‖x - T x‖`. It does not require any convergence hypothesis. -/
theorem nonexpansive_demiclosedness_sq_gap
    (T : E → E) (hT : LipschitzWith 1 T) (x p : E) (M : ℝ)
    (hM : ‖x - p‖ ≤ M) :
    ‖x - T p‖ ^ 2 - ‖x - p‖ ^ 2 ≤
      2 * M * ‖x - T x‖ + ‖x - T x‖ ^ 2 := by
  have hnonexp : ‖T x - T p‖ ≤ ‖x - p‖ := by
    simpa [dist_eq_norm] using hT.dist_le_mul x p
  have hdecomp : x - T p = (x - T x) + (T x - T p) := by
    abel
  have htri : ‖x - T p‖ ≤ ‖x - T x‖ + ‖T x - T p‖ := by
    rw [hdecomp]
    exact norm_add_le _ _
  have hle : ‖x - T p‖ ≤ ‖x - p‖ + ‖x - T x‖ := by
    linarith only [htri, hnonexp]
  have hsq : ‖x - T p‖ ^ 2 ≤ (‖x - p‖ + ‖x - T x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle
  have hprod : ‖x - p‖ * ‖x - T x‖ ≤ M * ‖x - T x‖ :=
    mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  nlinarith only [hsq, hprod]

/-- Sequential demiclosedness at zero, with weak convergence expressed
explicitly by all real inner products. A uniform bound for `‖u n - p‖`
is an input, but no fixed point, compactness, or strong convergence is an
input. The conclusion concerns the single proposed weak limit `p`. -/
theorem nonexpansive_demiclosedness_of_inner_tendsto_zero
    (T : E → E) (hT : LipschitzWith 1 T) (u : ℕ → E) (p : E)
    (M : ℝ) (hbound : ∀ n : ℕ, ‖u n - p‖ ≤ M)
    (hweak : ∀ z : E, Tendsto (fun n : ℕ => ⟪u n - p, z⟫)
      atTop (𝓝 (0 : ℝ)))
    (hres : Tendsto (fun n : ℕ => ‖u n - T (u n)‖)
      atTop (𝓝 (0 : ℝ))) :
    T p = p := by
  -- The difference of squared distances has an exact inner-product expansion.
  have hgap (n : ℕ) :
      ‖T p - p‖ ^ 2 - 2 * ⟪u n - p, T p - p⟫ ≤
        2 * M * ‖u n - T (u n)‖ + ‖u n - T (u n)‖ ^ 2 := by
    have h := nonexpansive_demiclosedness_sq_gap T hT (u n) p M (hbound n)
    have heq : u n - T p = (u n - p) - (T p - p) := by
      abel
    rw [heq, norm_sub_sq_real] at h
    linarith only [h]

  -- Evaluate weak convergence at the fixed test vector T p - p.
  have hc : Tendsto (fun _ : ℕ => ‖T p - p‖ ^ 2)
      atTop (𝓝 (‖T p - p‖ ^ 2)) := tendsto_const_nhds
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ))
      atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
  have hleft : Tendsto
      (fun n : ℕ => ‖T p - p‖ ^ 2 - 2 * ⟪u n - p, T p - p⟫)
      atTop (𝓝 (‖T p - p‖ ^ 2)) := by
    simpa only [mul_zero, sub_zero] using
      hc.sub (htwo.mul (hweak (T p - p)))

  -- The right-hand side 2 M ε_n + ε_n² tends to zero.
  have hM : Tendsto (fun _ : ℕ => 2 * M)
      atTop (𝓝 (2 * M)) := tendsto_const_nhds
  have hright : Tendsto
      (fun n : ℕ => 2 * M * ‖u n - T (u n)‖ + ‖u n - T (u n)‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using (hM.mul hres).add (hres.pow 2)

  -- Closedness of the real order allows passage to the limit in hgap.
  have hle : ‖T p - p‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' hleft hright hgap
  have hz : ‖T p - p‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  rw [pow_two] at hz
  have hn : ‖T p - p‖ = 0 := by
    rcases mul_eq_zero.mp hz with h | h <;> exact h
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.nonexpansive_demiclosedness_sq_gap
#print axioms GoebelMidpointIteration.nonexpansive_demiclosedness_of_inner_tendsto_zero
