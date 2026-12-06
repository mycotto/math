import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weakly convergent subsequences in separable real Hilbert spaces

Target: Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Status: independently compiled and axiom-audited with the pinned toolchain.

We use sequential Banach--Alaoglu on the weak dual, followed by the
Fréchet--Riesz isometric equivalence and continuous point evaluations.
-/

open Filter Topology Module Set
open scoped InnerProductSpace

namespace Goebel

/-- Every norm-bounded sequence in a separable real Hilbert space has a
strictly increasing subsequence converging weakly to a point of the space.
The same subsequence works for every test vector. -/
theorem exists_weakly_convergent_subseq_of_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (u : ℕ → H) (hb : ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ (p : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ z : H, Tendsto (fun n : ℕ => ⟪u (φ n) - p, z⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hb
  -- The Riesz representatives, equipped with the weak-star topology.
  let f : ℕ → WeakDual ℝ H := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  have hf : ∀ n : ℕ,
      f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R := by
    intro n
    change dist (WeakDual.toStrongDual (f n)) (0 : StrongDual ℝ H) ≤ R
    rw [dist_zero_right]
    change ‖WeakDual.toStrongDual
      (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n)))‖ ≤ R
    rw [StrongDual.toStrongDual_toWeakDual, (InnerProductSpace.toDual ℝ H).norm_map]
    exact hR n
  -- Sequential Banach--Alaoglu supplies both the subsequence and its limit.
  have hcompact : IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R) :=
    WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) R
  obtain ⟨l, _hl, φ, hφ, hlim⟩ := hcompact hf
  -- Convert the limiting functional back to a vector by Riesz representation.
  let p : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual l)
  refine ⟨p, φ, hφ, ?_⟩
  intro z
  -- Evaluation at any fixed z is continuous in the weak-star topology.
  have heval : Tendsto (fun q : WeakDual ℝ H => q z) (𝓝 l) (𝓝 (l z)) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) z).continuousAt
  have hev : Tendsto (fun n : ℕ => f (φ n) z) atTop (𝓝 (l z)) :=
    heval.comp hlim
  have hpz : ⟪p, z⟫_ℝ = l z := by
    simp only [p, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
  have hpoint : Tendsto (fun n : ℕ => ⟪u (φ n), z⟫_ℝ) atTop (𝓝 ⟪p, z⟫_ℝ) := by
    rw [hpz]
    simpa only [f, StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply] using hev
  have hconst : Tendsto (fun _ : ℕ => ⟪p, z⟫_ℝ) atTop (𝓝 ⟪p, z⟫_ℝ) :=
    tendsto_const_nhds
  simpa only [inner_sub_left, sub_self] using hpoint.sub hconst

end Goebel

#print axioms Goebel.exists_weakly_convergent_subseq_of_bounded
