import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-- The midpoint step contracts displacement by at most `K / 2` for a
`K`-Lipschitz involution. This is the midpoint estimate used in the
classical fixed-point argument of Goebel and Takahashi (2004, Section 4).
Lean proof contributed by Gemini and independently kernel-checked. -/
theorem involution_midpoint_displacement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (K : NNReal)
    (hT : Function.Involutive T)
    (hK : LipschitzWith K T) (x : E) :
    let m : E := (1 / 2 : ℝ) • (x + T x)
    dist (T m) m ≤ ((K : ℝ) / 2) * dist (T x) x := by
  intro m
  have h1 : dist (T m) x ≤ (K : ℝ) * dist m (T x) := by
    simpa [hT x] using hK.dist_le_mul m (T x)
  have h2 : dist (T m) (T x) ≤ (K : ℝ) * dist m x :=
    hK.dist_le_mul m x
  have hm_Tx : dist m (T x) = (1 / 2 : ℝ) * dist (T x) x := by
    rw [dist_eq_norm, show m - T x = (1 / 2 : ℝ) • (x - T x) from by dsimp only [m]; module]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]
  have hm_x : dist m x = (1 / 2 : ℝ) * dist (T x) x := by
    rw [dist_eq_norm, show m - x = (1 / 2 : ℝ) • (T x - x) from by dsimp only [m]; module]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), ← dist_eq_norm]
  have h_mid : dist (T m) m ≤ (1 / 2 : ℝ) * (dist (T m) x + dist (T m) (T x)) := by
    rw [dist_eq_norm,
      show T m - m = (1 / 2 : ℝ) • ((T m - x) + (T m - T x)) from by dsimp only [m]; module]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    calc
      (1 / 2 : ℝ) * ‖(T m - x) + (T m - T x)‖
        ≤ (1 / 2 : ℝ) * (‖T m - x‖ + ‖T m - T x‖) := by
          gcongr
          exact norm_add_le _ _
      _ = (1 / 2 : ℝ) * (dist (T m) x + dist (T m) (T x)) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
  calc
    dist (T m) m ≤ (1 / 2 : ℝ) * (dist (T m) x + dist (T m) (T x)) := h_mid
    _ ≤ (1 / 2 : ℝ) * ((K : ℝ) * dist m (T x) + (K : ℝ) * dist m x) := by
        linarith [h1, h2]
    _ = (1 / 2 : ℝ) *
          ((K : ℝ) * ((1 / 2 : ℝ) * dist (T x) x) + (K : ℝ) * ((1 / 2 : ℝ) * dist (T x) x)) := by
        rw [hm_Tx, hm_x]
    _ = ((K : ℝ) / 2) * dist (T x) x := by ring

#print axioms involution_midpoint_displacement

