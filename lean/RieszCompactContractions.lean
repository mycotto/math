import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Order.Lattice

/-! Compact-set uniformization in §2, Lemma 2.3 of DOI 10.5281/zenodo.24368685. -/
namespace RieszCompactContractions

open Filter Topology

open scoped BigOperators

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem tendsto_uniformly_on_compact_of_opNorm_le_one
    {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Filter ι) (K : Set E) (hK : IsCompact K)
    (u : ι → E →L[ℝ] F)
    (hbound : ∀ i, ‖u i‖ ≤ 1)
    (hpoint : ∀ x ∈ K, Tendsto (fun i => u i x) l (𝓝 (0 : F)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, ‖u i x‖ < ε := by
  classical
  let r : ℝ := ε / 2
  have hr : 0 < r := by
    dsimp [r]
    linarith

  let balls : ↥K → Set E := fun k => Metric.ball (k : E) r
  have hballsOpen : ∀ k : ↥K, IsOpen (balls k) := by
    intro k
    exact Metric.isOpen_ball
  have hballsCover : K ⊆ ⋃ k : ↥K, balls k := by
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, by simp [balls, hr]⟩

  obtain ⟨s, hscover⟩ :=
    hK.elim_finite_subcover balls hballsOpen hballsCover

  have hchoose : ∀ x ∈ K, ∃ k ∈ s, x ∈ balls k := by
    intro x hx
    have hxcover := hscover hx
    simpa only [Set.mem_iUnion, exists_prop] using hxcover

  have hsmallCenter : ∀ k : ↥K, ∀ᶠ i in l, ‖u i (k : E)‖ < r := by
    intro k
    have hball :
        ∀ᶠ i in l, u i (k : E) ∈ Metric.ball (0 : F) r :=
      (hpoint (k : E) k.property).eventually
        (Metric.ball_mem_nhds (0 : F) hr)
    filter_upwards [hball] with i hi
    simpa [Metric.mem_ball] using hi

  have hall : ∀ᶠ i in l, ∀ k ∈ s, ‖u i (k : E)‖ < r := by
    clear hscover hchoose
    induction s using Finset.induction with
    | empty =>
        exact Filter.Eventually.of_forall (by
          intro i k hk
          simp at hk)
    | @insert k s hks ih =>
        filter_upwards [hsmallCenter k, ih] with i hik his
        intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact hik
        · exact his z hz

  filter_upwards [hall] with i hi
  intro x hx
  obtain ⟨k, hks, hball⟩ := hchoose x hx
  have hkSmall : ‖u i (k : E)‖ < r := hi k hks
  have hdist : ‖x - (k : E)‖ < r := by
    simpa [balls, Metric.mem_ball, dist_eq_norm] using hball
  have hdecomp : x = (k : E) + (x - (k : E)) := by
    abel
  have htriangle :
      ‖u i x‖ ≤ ‖u i (k : E)‖ + ‖u i (x - (k : E))‖ := by
    calc
      ‖u i x‖ =
          ‖u i ((k : E) + (x - (k : E)))‖ :=
            congrArg (fun z : E => ‖u i z‖) hdecomp
      _ = ‖u i (k : E) + u i (x - (k : E))‖ := by rw [map_add]
      _ ≤ ‖u i (k : E)‖ + ‖u i (x - (k : E))‖ := norm_add_le _ _
  have hdiff : ‖u i (x - (k : E))‖ ≤ ‖x - (k : E)‖ := by
    calc
      ‖u i (x - (k : E))‖ ≤ ‖u i‖ * ‖x - (k : E)‖ :=
        (u i).le_opNorm _
      _ ≤ 1 * ‖x - (k : E)‖ :=
        mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _)
      _ = ‖x - (k : E)‖ := one_mul _
  calc
    ‖u i x‖ ≤ ‖u i (k : E)‖ + ‖u i (x - (k : E))‖ := htriangle
    _ ≤ r + ‖u i (x - (k : E))‖ :=
      by linarith only [hkSmall]
    _ ≤ r + ‖x - (k : E)‖ := by linarith only [hdiff]
    _ < ε := by
      dsimp [r] at hdist ⊢
      linarith

#print axioms tendsto_uniformly_on_compact_of_opNorm_le_one

end RieszCompactContractions

/-! Pointwise convergence on the closed principal ideal in Lemma 2.3 of DOI 10.5281/zenodo.24368685. -/
namespace RieszPrincipalIdeal

open Filter Topology

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem tendsto_on_closure_principal_ideal
    {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
    (l : Filter ι)
    (U : ι → E →L[ℝ] F)
    (hcontract : ∀ i, ‖U i‖ ≤ 1)
    (hmono : ∀ i, Monotone (U i))
    (f : E) (hf : 0 ≤ f)
    (hconv : Tendsto (fun i => U i f) l (𝓝 (0 : F))) :
    ∀ x ∈ closure {y : E | ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • f},
      Tendsto (fun i => U i x) l (𝓝 (0 : F)) := by
  let I : Set E := {y : E | ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • f}

  have hprincipal :
      ∀ y ∈ I, Tendsto (fun i => U i y) l (𝓝 (0 : F)) := by
    intro y hy
    change ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • f at hy
    rcases hy with ⟨c, hc, hdom⟩

    have hscale : Tendsto (fun i => c • U i f) l (𝓝 (0 : F)) := by
      have hcont : Continuous (fun z : F => c • z) :=
        continuous_const.smul continuous_id
      simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hconv

    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmallNorm : ∀ᶠ i in l, ‖c • U i f‖ < ε := by
      have h := (Metric.tendsto_nhds.1 hscale) ε hε
      filter_upwards [h] with i hi
      simpa using hi
    have hsmall : ∀ᶠ i in l, c * ‖U i f‖ < ε := by
      filter_upwards [hsmallNorm] with i hi
      have heq : ‖c • U i f‖ = c * ‖U i f‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc]
      rw [heq] at hi
      exact hi

    filter_upwards [hsmall] with i hi
    have hUf : 0 ≤ U i f := by
      simpa using (hmono i hf)
    have horder : |U i y| ≤ c • U i f := by
      apply abs_le'.mpr
      constructor
      · have h := (hmono i) (le_trans (le_abs_self y) hdom)
        simpa using h
      · have h := (hmono i) (le_trans (neg_le_abs y) hdom)
        simpa using h
    have hpositive : 0 ≤ c • U i f := smul_nonneg hc hUf
    have habs : |U i y| ≤ |c • U i f| := by
      rw [abs_of_nonneg hpositive]
      exact horder
    have hnorm : ‖U i y‖ ≤ c * ‖U i f‖ := by
      calc
        ‖U i y‖ ≤ ‖c • U i f‖ :=
          norm_le_norm_of_abs_le_abs habs
        _ = ‖c‖ * ‖U i f‖ := norm_smul _ _
        _ = c * ‖U i f‖ := by rw [Real.norm_of_nonneg hc]
    simpa using lt_of_le_of_lt hnorm hi

  intro x hx
  change x ∈ closure I at hx
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith

  obtain ⟨y, hy, hxy⟩ :=
    (Metric.mem_closure_iff.mp hx) δ hδ
  have hnear : ‖x - y‖ < δ := by
    simpa [dist_eq_norm] using hxy
  have hcenter : ∀ᶠ i in l, ‖U i y‖ < δ := by
    have h := (Metric.tendsto_nhds.1 (hprincipal y hy)) δ hδ
    filter_upwards [h] with i hi
    simpa using hi

  have hdecomp : x = y + (x - y) := by
    abel
  filter_upwards [hcenter] with i hcenter
  have htriangle : ‖U i x‖ ≤ ‖U i y‖ + ‖U i (x - y)‖ := by
    calc
      ‖U i x‖ = ‖U i (y + (x - y))‖  := congrArg (fun z : E => ‖U i z‖) hdecomp
      _ = ‖U i y + U i (x - y)‖ := by rw [map_add]
      _ ≤ ‖U i y‖ + ‖U i (x - y)‖ := norm_add_le _ _
  have hdiff : ‖U i (x - y)‖ ≤ ‖x - y‖ := by
    calc
      ‖U i (x - y)‖ ≤ ‖U i‖ * ‖x - y‖ := (U i).le_opNorm _
      _ ≤ 1 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (hcontract i) (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  have hdiff' : ‖U i (x - y)‖ < δ := lt_of_le_of_lt hdiff hnear
  have hxnorm : ‖U i x‖ < ε := by
    calc
      ‖U i x‖ ≤ ‖U i y‖ + ‖U i (x - y)‖ := htriangle
      _ < ε := by
        dsimp [δ] at hcenter hdiff'
        linarith
  simpa using hxnorm

#print axioms tendsto_on_closure_principal_ideal

end RieszPrincipalIdeal

namespace RieszCompactContractions

open Filter Topology

/-- The compact-uniform estimate on a subset of the closed principal ideal. -/
theorem tendsto_uniformly_on_compact_subset_of_closed_principal_ideal
    {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
    (l : Filter ι) (K : Set E) (hK : IsCompact K)
    (U : ι → E →L[ℝ] F) (hcontract : ∀ i, ‖U i‖ ≤ 1)
    (hmono : ∀ i, Monotone (U i)) (f : E) (hf : 0 ≤ f)
    (hconv : Tendsto (fun i => U i f) l (𝓝 (0 : F)))
    (hsub : K ⊆ closure {y : E | ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • f})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, ‖U i x‖ < ε :=
  tendsto_uniformly_on_compact_of_opNorm_le_one l K hK U hcontract
    (fun x hx => RieszPrincipalIdeal.tendsto_on_closure_principal_ideal
      l U hcontract hmono f hf hconv x (hsub hx)) hε

#print axioms tendsto_uniformly_on_compact_subset_of_closed_principal_ideal

end RieszCompactContractions
