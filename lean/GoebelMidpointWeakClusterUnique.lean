import Mathlib

/-!
# Uniqueness of weak subsequential limits from convergent squared distances

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Independent module: no local project imports.

The sequence has convergent squared distances to p and q. Two strictly
increasing subsequences converge weakly to p and q respectively, expressed
by convergence of all real inner products of their differences.
Compare the same squared-distance difference along the two subsequences.
No completeness, finite dimensionality, compactness, or strong convergence
is assumed. No convergence assertion about the full sequence is made.

Validation: independently compiled with the pinned toolchain.
The kernel audit below reported only the three standard Lean axioms.
-/

open Filter
open scoped Topology RealInnerProductSpace

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact expansion of the difference of the two squared distances. -/
private theorem weak_cluster_distance_sq_gap (x p q : E) :
    dist x p ^ 2 - dist x q ^ 2 =
      2 * ⟪x - p, q - p⟫ - ‖q - p‖ ^ 2 := by
  simp only [dist_eq_norm]
  have h : x - q = (x - p) - (q - p) := by abel
  rw [h, norm_sub_sq_real (x - p) (q - p)]
  ring

/-- Along a sequence weakly converging to p, the squared-distance gap
with respect to p and q tends to minus the squared distance between them.
Only the test vector q - p is actually needed. -/
private theorem weak_cluster_distance_sq_gap_tendsto
    (v : ℕ → E) (p q : E)
    (hweak : ∀ z : E,
      Tendsto (fun n : ℕ => ⟪v n - p, z⟫) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n : ℕ => dist (v n) p ^ 2 - dist (v n) q ^ 2)
      atTop (𝓝 (-‖q - p‖ ^ 2)) := by
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ))
      atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
  have hc : Tendsto (fun _ : ℕ => ‖q - p‖ ^ 2)
      atTop (𝓝 (‖q - p‖ ^ 2)) := tendsto_const_nhds
  have hlim : Tendsto
      (fun n : ℕ => 2 * ⟪v n - p, q - p⟫ - ‖q - p‖ ^ 2)
      atTop (𝓝 (-‖q - p‖ ^ 2)) := by
    simpa only [mul_zero, zero_sub] using
      (htwo.mul (hweak (q - p))).sub hc
  have heq :
      (fun n : ℕ => dist (v n) p ^ 2 - dist (v n) q ^ 2) =
        (fun n : ℕ => 2 * ⟪v n - p, q - p⟫ - ‖q - p‖ ^ 2) :=
    funext (fun n => weak_cluster_distance_sq_gap (v n) p q)
  rw [heq]
  exact hlim

/-- Two weak subsequential limits coincide if the full sequence has a
finite limit for its squared distance to each of the proposed limits.
The two squared-distance limits are independent real parameters. -/
theorem weak_cluster_unique_of_dist_sq_tendsto
    (u : ℕ → E) (p q : E) (lp lq : ℝ)
    (hpdist : Tendsto (fun n : ℕ => dist (u n) p ^ 2) atTop (𝓝 lp))
    (hqdist : Tendsto (fun n : ℕ => dist (u n) q ^ 2) atTop (𝓝 lq))
    (φ ψ : ℕ → ℕ) (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hweakp : ∀ z : E,
      Tendsto (fun n : ℕ => ⟪u (φ n) - p, z⟫) atTop (𝓝 (0 : ℝ)))
    (hweakq : ∀ z : E,
      Tendsto (fun n : ℕ => ⟪u (ψ n) - q, z⟫) atTop (𝓝 (0 : ℝ))) :
    p = q := by
  -- The full-sequence squared-distance limits persist on both subsequences.
  have hpφ : Tendsto (fun n : ℕ => dist (u (φ n)) p ^ 2) atTop (𝓝 lp) :=
    hpdist.comp hφ.tendsto_atTop
  have hqφ : Tendsto (fun n : ℕ => dist (u (φ n)) q ^ 2) atTop (𝓝 lq) :=
    hqdist.comp hφ.tendsto_atTop
  have hpψ : Tendsto (fun n : ℕ => dist (u (ψ n)) p ^ 2) atTop (𝓝 lp) :=
    hpdist.comp hψ.tendsto_atTop
  have hqψ : Tendsto (fun n : ℕ => dist (u (ψ n)) q ^ 2) atTop (𝓝 lq) :=
    hqdist.comp hψ.tendsto_atTop

  -- Along φ the gap d(u,p)^2 - d(u,q)^2 has two descriptions of its limit.
  have hgapφ : Tendsto
      (fun n : ℕ => dist (u (φ n)) p ^ 2 - dist (u (φ n)) q ^ 2)
      atTop (𝓝 (lp - lq)) := hpφ.sub hqφ
  have hweakgapφ := weak_cluster_distance_sq_gap_tendsto
    (fun n : ℕ => u (φ n)) p q hweakp
  have heqφ : lp - lq = -‖q - p‖ ^ 2 :=
    tendsto_nhds_unique hgapφ hweakgapφ

  -- Along ψ apply the same identity with q,p swapped, then reverse the sign.
  have hgapψ : Tendsto
      (fun n : ℕ => dist (u (ψ n)) q ^ 2 - dist (u (ψ n)) p ^ 2)
      atTop (𝓝 (lq - lp)) := hqψ.sub hpψ
  have hweakgapψ := weak_cluster_distance_sq_gap_tendsto
    (fun n : ℕ => u (ψ n)) q p hweakq
  have heqψrev : lq - lp = -‖p - q‖ ^ 2 :=
    tendsto_nhds_unique hgapψ hweakgapψ
  have heqψ : lp - lq = ‖p - q‖ ^ 2 := by
    linarith only [heqψrev]

  -- The common gap limit is both nonpositive and nonnegative.
  have hle : ‖p - q‖ ^ 2 ≤ 0 := by
    linarith only [heqφ, heqψ, sq_nonneg ‖q - p‖]
  have hz : ‖p - q‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  rw [pow_two] at hz
  have hn : ‖p - q‖ = 0 := by
    rcases mul_eq_zero.mp hz with h | h <;> exact h
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.weak_cluster_unique_of_dist_sq_tendsto
