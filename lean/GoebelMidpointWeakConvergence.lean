import GoebelMidpointFejer
import GoebelMidpointResidualLittleO
import GoebelMidpointWeakCluster
import GoebelFejerWeakConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Weak convergence of the nonexpansive Goebel midpoint iteration

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The existing midpointMap is imported, not redefined.

Upstream declarations were checked directly against mycotto/math, main:
* lean/GoebelMidpointFejer.lean (blob 04d1d64ebfb81d6011ab84070709129fc7ba0ad0)
* lean/GoebelMidpointResidualLittleO.lean (blob 0a282684550faff5100304c84008bce94dd452ff)
* lean/GoebelMidpointWeakCluster.lean (blob 3cde4c8f461a8e9b621dd7298008c47576a0fdfd)
* lean/GoebelFejerWeakConvergence.lean (blob eff32961fb9658e33b7587702a88e131068dfcb4)

The audit commands at the end report the kernel dependencies.
-/

open Filter Function
open scoped Topology InnerProductSpace

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- Every midpoint orbit of a nonexpansive self-map of a real Hilbert space
with a fixed point converges weakly to a fixed point. No separability or
finite-dimensionality assumption is needed. The initial point is arbitrary.
Weak convergence means convergence of all the indicated real inner products. -/
theorem midpoint_iteration_weak_converges
    (T : E → E) (hT : LipschitzWith 1 T) (x : E)
    (hfixed : ∃ p : E, T p = p) :
    ∃ q : E, T q = q ∧
      ∀ z : E, Tendsto
        (fun n : ℕ => ⟪(midpointMap T)^[n] x - q, z⟫_ℝ)
        atTop (𝓝 (0 : ℝ)) := by
  classical
  obtain ⟨p, hp⟩ := hfixed
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  let F : Set E := {q | T q = q}
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  have hsucc (n : ℕ) : u (n + 1) = midpointMap T (u n) :=
    Function.iterate_succ_apply' (midpointMap T) n x
  have hu0 : u 0 = x := by simp [u]
  -- Derive the Fejer monotonicity, rather than taking it as a hypothesis.
  have hanti (a : E) (ha : T a = a) :
      Antitone (fun n : ℕ => ‖u n - a‖ ^ 2) := by
    apply antitone_nat_of_succ_le
    intro n
    have hstep := midpointMap_fejer T hdist a ha (u n)
    rw [← hsucc n] at hstep
    have hnonneg : 0 ≤ dist (T (u n)) (u n) ^ 2 / 4 := by positivity
    have hstep' : dist (u (n + 1)) a ^ 2 ≤ dist (u n) a ^ 2 := by
      linarith only [hstep, hnonneg]
    simpa only [dist_eq_norm] using hstep'
  -- A single fixed point gives an absolute uniform norm bound on the orbit.
  have hball (n : ℕ) : ‖u n - p‖ ≤ ‖x - p‖ := by
    have hsq := hanti p hp (Nat.zero_le n)
    change ‖u n - p‖ ^ 2 ≤ ‖u 0 - p‖ ^ 2 at hsq
    rw [hu0] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hnorm (n : ℕ) : ‖u n‖ ≤ ‖x - p‖ + ‖p‖ := by
    calc
      ‖u n‖ = ‖(u n - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖u n - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ ‖x - p‖ + ‖p‖ := by linarith only [hball n]
  have hb : ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R :=
    ⟨‖x - p‖ + ‖p‖, hnorm⟩
  -- Each squared distance to a fixed point is antitone and bounded below.
  have hlimits : ∀ a ∈ F, ∃ l : ℝ,
      Tendsto (fun n : ℕ => ‖u n - a‖ ^ 2) atTop (𝓝 l) := by
    intro a ha
    have hfa : T a = a := ha
    let d : ℕ → ℝ := fun n => ‖u n - a‖ ^ 2
    have hbelow : BddBelow (Set.range d) := by
      refine ⟨0, ?_⟩
      rintro y ⟨n, rfl⟩
      exact sq_nonneg _
    have hdanti : Antitone d := hanti a hfa
    exact ⟨⨅ n, d n, tendsto_atTop_ciInf hdanti hbelow⟩
  -- Obtain asymptotic regularity from the imported strict residual rate.
  -- For n ≥ 1, 0 ≤ r(n)^2 ≤ n * r(n)^2, so r(n) tends to zero.
  let r : ℕ → ℝ := fun n => dist (T (u n)) (u n)
  have hr0 (n : ℕ) : 0 ≤ r n := dist_nonneg
  have hrate : Tendsto (fun n : ℕ => (n : ℝ) * r n ^ 2)
      atTop (𝓝 (0 : ℝ)) :=
    midpoint_iteration_residual_sq_little_o T hT x p hp
  have hres : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrate (ε ^ 2) (pow_pos hε 2)
    refine ⟨max N 1, ?_⟩
    intro n hn
    have hNn : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hprod : r n ^ 2 ≤ (n : ℝ) * r n ^ 2 := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hcast (sq_nonneg (r n)))
    have hsmall := hN n hNn
    change dist ((n : ℝ) * r n ^ 2) (0 : ℝ) < ε ^ 2 at hsmall
    have hnonneg : 0 ≤ (n : ℝ) * r n ^ 2 :=
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (r n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hsmall
    have hsq : r n ^ 2 < ε ^ 2 := hprod.trans_lt hsmall
    have hlt : r n < ε := by
      by_contra! hge
      exact (not_lt_of_ge ((sq_le_sq₀ hε.le (hr0 n)).mpr hge)) hsq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr0 n)]
    exact hlt
  -- Any weak limit of a strictly increasing subsequence is fixed, by the
  -- imported demiclosedness theorem applied to that subsequence itself.
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : E,
      (∀ z : E, Tendsto (fun n : ℕ => ⟪u (φ n) - a, z⟫_ℝ)
        atTop (𝓝 (0 : ℝ))) → a ∈ F := by
    intro φ hφ a hweak
    change T a = a
    have hbound (n : ℕ) : ‖u (φ n) - a‖ ≤ (‖x - p‖ + ‖p‖) + ‖a‖ := by
      calc
        ‖u (φ n) - a‖ ≤ ‖u (φ n)‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ (‖x - p‖ + ‖p‖) + ‖a‖ := by linarith only [hnorm (φ n)]
    have hsubres : Tendsto (fun n : ℕ => r (φ n))
        atTop (𝓝 (0 : ℝ)) := hres.comp hφ.tendsto_atTop
    have hrev (n : ℕ) : r (φ n) = ‖u (φ n) - T (u (φ n))‖ := by
      change dist (T (u (φ n))) (u (φ n)) = ‖u (φ n) - T (u (φ n))‖
      rw [dist_comm, dist_eq_norm]
    have hsubres' : Tendsto (fun n : ℕ => ‖u (φ n) - T (u (φ n))‖)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [hrev] using hsubres
    exact nonexpansive_demiclosedness_of_inner_tendsto_zero T hT
      (fun n : ℕ => u (φ n)) a ((‖x - p‖ + ‖p‖) + ‖a‖)
      hbound hweak hsubres'
  -- Apply the existing general weak convergence lemma to the entire orbit.
  obtain ⟨q, hq, hweak⟩ :=
    Goebel.weak_convergence_of_bounded_of_dist_sq_tendsto u F hb hlimits hcluster
  exact ⟨q, hq, hweak⟩

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.midpointMap_fejer
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_sq_little_o
#print axioms GoebelMidpointIteration.nonexpansive_demiclosedness_of_inner_tendsto_zero
#print axioms Goebel.weak_convergence_of_bounded_of_dist_sq_tendsto
#print axioms GoebelMidpointIteration.midpoint_iteration_weak_converges
