import GoebelSeparableHilbertWeakSubseq
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Weakly convergent subsequences in arbitrary real Hilbert spaces

Target: Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The only auxiliary project module is GoebelSeparableHilbertWeakSubseq.
This file was independently compiled and axiom-audited with the pinned toolchain.

The closed real linear span of the range of the sequence is separable and
complete. Apply the separable-space theorem there and test its weak limit
against the orthogonal projection of each ambient test vector.
-/

open Filter Topology Set
open scoped InnerProductSpace

namespace Goebel

/-- Every norm-bounded sequence in a real Hilbert space, without a separability
assumption on the ambient space, has a strictly increasing subsequence
converging weakly to a vector of that space. -/
theorem exists_weakly_convergent_subseq_of_bounded_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : ℕ → H)
    (hb : ∃ R : ℝ, ∀ n : ℕ, ‖u n‖ ≤ R) :
    ∃ (p : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ z : H, Tendsto (fun n : ℕ => ⟪u (φ n) - p, z⟫_ℝ) atTop (𝓝 0) := by
  -- Form the closed linear span of precisely the range of u.
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  let K : Submodule ℝ H := S.topologicalClosure
  -- Closedness gives completeness for the inherited metric on the subtype.
  have hclosed : IsClosed (K : Set H) := S.isClosed_topologicalClosure
  letI : CompleteSpace K := hclosed.completeSpace_coe
  -- A countable range is separable. Over the separable scalar field ℝ,
  -- linear span and then topological closure preserve separability.
  have hcount : (Set.range u).Countable := Set.countable_range u
  have hrange : TopologicalSpace.IsSeparable (Set.range u) := hcount.isSeparable
  have hspan : TopologicalSpace.IsSeparable (S : Set H) := hrange.span (R := ℝ)
  have hsep : TopologicalSpace.IsSeparable (K : Set H) := by
    change TopologicalSpace.IsSeparable (S.topologicalClosure : Set H)
    rw [Submodule.topologicalClosure_coe]
    exact hspan.closure
  -- The subspace is metrizable, so separability as a subset implies
  -- separability of its own topological-space instance.
  letI : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  -- Regard the entire original sequence as a sequence in K.
  have hmem (n : ℕ) : u n ∈ K :=
    S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self n))
  let v : ℕ → K := fun n => ⟨u n, hmem n⟩
  have hv : ∃ R : ℝ, ∀ n : ℕ, ‖v n‖ ≤ R := by
    obtain ⟨R, hR⟩ := hb
    refine ⟨R, fun n => ?_⟩
    change ‖u n‖ ≤ R
    exact hR n
  -- Reuse the separable theorem, with all its hypotheses now established.
  obtain ⟨q, φ, hφ, hweak⟩ :=
    exists_weakly_convergent_subseq_of_bounded v hv
  refine ⟨(q : H), φ, hφ, ?_⟩
  -- Completeness of K supplies HasOrthogonalProjection via Mathlib's instance.
  letI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  intro z
  -- For x in K, testing against the projection of z in K is exactly
  -- testing its ambient representative against z. In particular x = v(φ n)-q.
  have hbridge (n : ℕ) :
      ⟪v (φ n) - q, K.orthogonalProjectionOnto z⟫_ℝ =
        ⟪u (φ n) - (q : H), z⟫_ℝ := by
    calc
      _ = ⟪((v (φ n) - q : K) : H), z⟫_ℝ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
          (K := K) (v (φ n) - q) z
      _ = _ := by rfl
  -- The index map and limit are independent of the ambient test vector.
  simpa only [hbridge] using hweak (K.orthogonalProjectionOnto z)

end Goebel

#print axioms Goebel.exists_weakly_convergent_subseq_of_bounded_hilbert
