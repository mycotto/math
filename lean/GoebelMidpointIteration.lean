import Mathlib

/-!
# Goebel midpoint iteration: convergence from residual contraction

Target toolchain: Lean 4.33.1
Target mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

The residual contraction is an explicit input.  No proof of the preceding
squared residual estimate is repeated.  The finite tail estimate is proved
by induction, and the limit is obtained from completeness.

This source has been statically reviewed, but has not been compiled in the
present environment.  The commands at the end request the kernel's axiom
report when the file is checked in the target environment.
-/

open Filter Function
open scoped Topology NNReal

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map x ↦ (x + T x)/2, with scalar multiplication on the real space. -/
def midpointMap (T : E → E) (x : E) : E :=
  (1 / 2 : ℝ) • (x + T x)

/-- A midpoint step is exactly half the current residual. -/
theorem midpointMap_dist (T : E → E) (x : E) :
    dist (midpointMap T x) x = dist (T x) x / 2 := by
  have hv : (1 / 2 : ℝ) • (x + T x) - x =
      (1 / 2 : ℝ) • (T x - x) := by
    module
  calc
    dist (midpointMap T x) x = ‖(1 / 2 : ℝ) • (T x - x)‖ := by
      rw [dist_eq_norm, midpointMap, hv]
    _ = dist (T x) x / 2 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), dist_eq_norm]
      ring

/-- Once the residual contraction is available, no inner-product identity
is needed.  In fact this implication holds on any real Banach space. -/
theorem midpoint_iteration_converges [CompleteSpace E]
    (T : E → E) (hT : Continuous T) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ x : E,
      dist (T (midpointMap T x)) (midpointMap T x) ≤ q * dist (T x) x)
    (x₀ : E) :
    CauchySeq (fun n : ℕ => (midpointMap T)^[n] x₀) ∧
    ∃ xLim : E,
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x₀) atTop (𝓝 xLim) ∧
      T xLim = xLim ∧
      ∀ n : ℕ,
        dist ((midpointMap T)^[n] x₀) xLim ≤
          q ^ n * dist (T x₀) x₀ / (2 * (1 - q)) := by
  let u : ℕ → E := fun n => (midpointMap T)^[n] x₀
  let R : ℝ := dist (T x₀) x₀
  let B : ℕ → ℝ := fun n => q ^ n * R / (2 * (1 - q))
  have hR : 0 ≤ R := dist_nonneg
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hsucc (n : ℕ) : u (n + 1) = midpointMap T (u n) := by
    exact Function.iterate_succ_apply' (midpointMap T) n x₀

  -- First, propagate the residual bound by induction on the iterate.
  have hres (n : ℕ) : dist (T (u n)) (u n) ≤ q ^ n * R := by
    induction n with
    | zero => simp [u, R]
    | succ n ih =>
      change dist (T (u (n + 1))) (u (n + 1)) ≤ q ^ (n + 1) * R
      rw [hsucc n, pow_succ]
      calc
        dist (T (midpointMap T (u n))) (midpointMap T (u n))
            ≤ q * dist (T (u n)) (u n) := hcontract (u n)
        _ ≤ q * (q ^ n * R) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ n * q * R := by ring

  -- The geometric tail budget is nonnegative and has the exact decrement.
  have hB0 (n : ℕ) : 0 ≤ B n := by
    change 0 ≤ q ^ n * R / (2 * (1 - q))
    exact div_nonneg (mul_nonneg (pow_nonneg hq0 n) hR)
      (mul_nonneg (by norm_num) hden.le)
  have hBstep (n : ℕ) : B n - B (n + 1) = q ^ n * R / 2 := by
    dsimp [B]
    rw [pow_succ]
    field_simp [ne_of_gt hden] <;> ring

  have hstep (n : ℕ) : dist (u n) (u (n + 1)) ≤ B n - B (n + 1) := by
    calc
      dist (u n) (u (n + 1)) = dist (T (u n)) (u n) / 2 := by
        rw [hsucc n, dist_comm (u n) (midpointMap T (u n)), midpointMap_dist]
      _ ≤ q ^ n * R / 2 := div_le_div_of_nonneg_right (hres n) (by norm_num)
      _ = B n - B (n + 1) := (hBstep n).symm

  -- Prove the finite telescoping estimate, rather than assume summability.
  have hfinite (n k : ℕ) : dist (u n) (u (n + k)) ≤ B n - B (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      change dist (u n) (u ((n + k) + 1)) ≤ B n - B ((n + k) + 1)
      calc
        dist (u n) (u ((n + k) + 1))
            ≤ dist (u n) (u (n + k)) + dist (u (n + k)) (u ((n + k) + 1)) :=
                dist_triangle _ _ _
        _ ≤ (B n - B (n + k)) + (B (n + k) - B ((n + k) + 1)) :=
              add_le_add ih (hstep (n + k))
        _ = B n - B ((n + k) + 1) := by ring

  have htail (n m : ℕ) (hnm : n ≤ m) : dist (u n) (u m) ≤ B n := by
    have hidx : n + (m - n) = m := by omega
    have hf := hfinite n (m - n)
    rw [hidx] at hf
    exact hf.trans (sub_le_self _ (hB0 m))

  -- The case q = 0 is included in this power-limit theorem.
  have hpow : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hgeom : Tendsto (fun n : ℕ => q ^ n * R) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hpow.mul (tendsto_const_nhds (x := R))
  have hBlim : Tendsto B atTop (𝓝 (0 : ℝ)) := by
    simpa only [B, div_eq_mul_inv, zero_mul] using
      hgeom.mul (tendsto_const_nhds (x := (2 * (1 - q))⁻¹))

  have hc : CauchySeq u := cauchySeq_of_le_tendsto_0' B htail hBlim
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc

  -- Continuity of T and the vanishing residual imply T p = p.
  have hTu : Tendsto (fun n : ℕ => T (u n)) atTop (𝓝 (T p)) :=
    hT.continuousAt.tendsto.comp hp
  have hreslim : Tendsto (fun n : ℕ => dist (T (u n)) (u n))
      atTop (𝓝 (dist (T p) p)) := hTu.dist hp
  have hreszero : Tendsto (fun n : ℕ => dist (T (u n)) (u n)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => dist_nonneg) hres hgeom
  have hfixed : T p = p := dist_eq_zero.mp (tendsto_nhds_unique hreslim hreszero)

  -- For fixed n, pass the finite-tail inequality to the limit in m.
  have herr (n : ℕ) : dist (u n) p ≤ B n := by
    have hdlim : Tendsto (fun m : ℕ => dist (u n) (u m)) atTop (𝓝 (dist (u n) p)) :=
      (tendsto_const_nhds (x := u n)).dist hp
    apply le_of_tendsto hdlim
    filter_upwards [eventually_ge_atTop n] with m hm
    exact htail n m hm

  exact ⟨hc, p, hp, hfixed, herr⟩

/-- The explicit contraction coefficient from the preceding residual bound. -/
def goebelFactor (K : ℝ≥0) : ℝ :=
  Real.sqrt ((K : ℝ) ^ 2 - 1) / 2

/-- The full range 1 ≤ K < √5 gives 0 ≤ q < 1. -/
theorem goebelFactor_bounds (K : ℝ≥0)
    (hK1 : 1 ≤ (K : ℝ)) (hK5 : (K : ℝ) < Real.sqrt 5) :
    0 ≤ goebelFactor K ∧ goebelFactor K < 1 := by
  have harg : 0 ≤ (K : ℝ) ^ 2 - 1 := by
    have hprod : 0 ≤ ((K : ℝ) - 1) * ((K : ℝ) + 1) :=
      mul_nonneg (sub_nonneg.mpr hK1) (by linarith)
    nlinarith only [hprod]
  have hKsq : (K : ℝ) ^ 2 < 5 := by
    have hs5 : (Real.sqrt (5 : ℝ)) ^ 2 = 5 :=
      Real.sq_sqrt (by norm_num)
    have hp : 0 < (Real.sqrt 5 - (K : ℝ)) * (Real.sqrt 5 + (K : ℝ)) :=
      mul_pos (sub_pos.mpr hK5) (by linarith [Real.sqrt_nonneg (5 : ℝ)])
    nlinarith only [hp, hs5]
  have hs0 : 0 ≤ Real.sqrt ((K : ℝ) ^ 2 - 1) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt ((K : ℝ) ^ 2 - 1)) ^ 2 = (K : ℝ) ^ 2 - 1 :=
    Real.sq_sqrt harg
  constructor
  · unfold goebelFactor
    exact div_nonneg hs0 (by norm_num)
  · unfold goebelFactor
    by_contra! hbad
    have hsge : 2 ≤ Real.sqrt ((K : ℝ) ^ 2 - 1) := by linarith only [hbad]
    have hp : 0 ≤ (Real.sqrt ((K : ℝ) ^ 2 - 1) - 2) *
        (Real.sqrt ((K : ℝ) ^ 2 - 1) + 2) :=
      mul_nonneg (sub_nonneg.mpr hsge) (by linarith only [hs0])
    nlinarith only [hp, hs2, hKsq]

/-- Requested Goebel involution result. The involution condition was needed
upstream to establish the residual contraction, not in this implication.
The theorem is stated in the stronger real Banach-space setting; in
particular it applies to every complete real inner-product space. -/
theorem involution_midpoint_iteration_converges [CompleteSpace E]
    (T : E → E) (K : ℝ≥0) (_hInv : Function.Involutive T)
    (hLip : LipschitzWith K T)
    (hK1 : 1 ≤ (K : ℝ)) (hK5 : (K : ℝ) < Real.sqrt 5)
    (hcontract : ∀ x : E,
      dist (T (midpointMap T x)) (midpointMap T x) ≤
        goebelFactor K * dist (T x) x)
    (x₀ : E) :
    CauchySeq (fun n : ℕ => (midpointMap T)^[n] x₀) ∧
    ∃ xLim : E,
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x₀) atTop (𝓝 xLim) ∧
      T xLim = xLim ∧
      ∀ n : ℕ,
        dist ((midpointMap T)^[n] x₀) xLim ≤
          (goebelFactor K) ^ n * dist (T x₀) x₀ / (2 * (1 - goebelFactor K)) := by
  obtain ⟨hq0, hq1⟩ := goebelFactor_bounds K hK1 hK5
  exact midpoint_iteration_converges T hLip.continuous (goebelFactor K)
    hq0 hq1 hcontract x₀

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.midpointMap_dist
#print axioms GoebelMidpointIteration.midpoint_iteration_converges
#print axioms GoebelMidpointIteration.goebelFactor_bounds
#print axioms GoebelMidpointIteration.involution_midpoint_iteration_converges
