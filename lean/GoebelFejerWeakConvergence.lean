import GoebelHilbertWeakSubseq
import GoebelMidpointWeakClusterUnique
import Mathlib

/-!
# Weak convergence from limits of squared distances and weak cluster membership

Target: Lean 4.33.1 / mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This file proves a general Hilbert-space lemma, not convergence of a particular
midpoint iteration. The bounded-subsequence theorem is imported with its
checked source signature, and uniqueness is applied directly using the imported
squared-distance theorem.
The file has not been compiled in the delivery environment.
-/

open Filter Topology
open scoped InnerProductSpace

namespace Goebel

/-- A bounded sequence in a real Hilbert space converges weakly to an element of
`F` if its squared distances to each element of `F` have limits and every weak
limit of a strictly increasing subsequence lies in `F`.

The weak convergence assertion is pointwise convergence of the inner products
of the difference with every test vector. The conclusion does not require `F`
to be closed, convex, or assumed nonempty. -/
theorem weak_convergence_of_bounded_of_dist_sq_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : ℕ → H) (F : Set H)
    (hb : ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R)
    (hdist : ∀ x ∈ F, ∃ l : ℝ,
      Tendsto (fun n : ℕ => ‖u n - x‖ ^ 2) atTop (𝓝 l))
    (hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ p : H,
      (∀ z : H, Tendsto (fun n : ℕ => ⟪u (φ n) - p, z⟫_ℝ)
        atTop (𝓝 0)) → p ∈ F) :
    ∃ p ∈ F, ∀ z : H,
      Tendsto (fun n : ℕ => ⟪u n - p, z⟫_ℝ) atTop (𝓝 0) := by
  classical
  -- First obtain a genuine weak cluster point, hence also nonemptiness of F.
  obtain ⟨p, φ, hφ, hp⟩ :=
    exists_weakly_convergent_subseq_of_bounded_hilbert u hb
  have hpF : p ∈ F := hcluster φ hφ p hp
  -- Every other weak subsequential limit must agree with p.
  have hunique (q : H) (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
      (hq : ∀ z : H, Tendsto (fun n : ℕ => ⟪u (ψ n) - q, z⟫_ℝ)
        atTop (𝓝 0)) : q = p := by
    have hqF : q ∈ F := hcluster ψ hψ q hq
    have hdp := hdist p hpF
    have hdq := hdist q hqF
    obtain ⟨lp, hlp⟩ := hdp
    obtain ⟨lq, hlq⟩ := hdq
    have hdp' :
        Tendsto (fun n : ℕ => dist (u n) p ^ 2) atTop (𝓝 lp) := by
      simpa only [dist_eq_norm] using hlp
    have hdq' :
        Tendsto (fun n : ℕ => dist (u n) q ^ 2) atTop (𝓝 lq) := by
      simpa only [dist_eq_norm] using hlq
    exact GoebelMidpointIteration.weak_cluster_unique_of_dist_sq_tendsto
      u q p lq lp hdq' hdp' ψ φ hψ hφ hq hp
  -- If the original sequence fails to converge weakly to p, one fixed test
  -- vector has a bad subsequence bounded away from zero by a positive epsilon.
  refine ⟨p, hpF, ?_⟩
  intro z
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hfreq : ∃ᶠ n in atTop, ε ≤ dist ⟪u n - p, z⟫_ℝ (0 : ℝ) :=
    Filter.frequently_atTop.mpr hbad
  obtain ⟨ψ, hψ, hψbad⟩ := Filter.extraction_of_frequently_atTop hfreq
  let v : ℕ → H := fun n => u (ψ n)
  have hv : ∃ R : ℝ, ∀ n : ℕ, ‖v n‖ ≤ R := by
    obtain ⟨R, hR⟩ := hb
    exact ⟨R, fun n => hR (ψ n)⟩
  -- Extract a weakly convergent subsequence of the bad subsequence.
  obtain ⟨q, χ, hχ, hq⟩ :=
    exists_weakly_convergent_subseq_of_bounded_hilbert v hv
  let θ : ℕ → ℕ := ψ ∘ χ
  have hθ : StrictMono θ := hψ.comp hχ
  have hθweak : ∀ w : H,
      Tendsto (fun n : ℕ => ⟪u (θ n) - q, w⟫_ℝ) atTop (𝓝 0) := by
    intro w
    simpa only [v, θ, Function.comp_apply] using hq w
  -- The composition is a genuine strictly increasing subsequence of u.
  -- Its weak limit therefore belongs to F and is necessarily p.
  have heq : q = p := hunique q θ hθ hθweak
  have hlim : Tendsto (fun n : ℕ => ⟪u (θ n) - p, z⟫_ℝ) atTop (𝓝 0) := by
    simpa only [heq] using hθweak z
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hlt : dist ⟪u (ψ (χ N)) - p, z⟫_ℝ (0 : ℝ) < ε := hN N le_rfl
  exact (not_lt_of_ge (hψbad (χ N))) hlt

end Goebel

#print axioms Goebel.weak_convergence_of_bounded_of_dist_sq_tendsto
