import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive sequence generator in §2, Lemma 2.3 of DOI 10.5281/zenodo.24368685. -/
namespace RieszPositiveGenerator

open Filter Topology
open scoped BigOperators

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

noncomputable def positiveSequenceWeight
    {E : Type*} [NormedAddCommGroup E] (a : ℕ → E) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) / (1 + ‖a n‖)

noncomputable def positiveSequenceGenerator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ → E) : E :=
  ∑' n, positiveSequenceWeight a n • a n

theorem positive_sequence_generator_properties
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [HasSolidNorm E]
    (a : ℕ → E) (ha : ∀ n, 0 ≤ a n) :
    0 ≤ positiveSequenceGenerator a ∧
      ∀ n, a n ≤ (positiveSequenceWeight a n)⁻¹ • positiveSequenceGenerator a := by
  let w : ℕ → ℝ := positiveSequenceWeight a
  let g : ℕ → E := fun n => w n • a n
  let f : E := ∑' n, g n

  have hw_nonneg (n : ℕ) : 0 ≤ w n := by
    dsimp [w, positiveSequenceWeight]
    positivity

  have hw_pos (n : ℕ) : 0 < w n := by
    dsimp [w, positiveSequenceWeight]
    positivity

  have hterm_nonneg (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    exact smul_nonneg (hw_nonneg n) (ha n)

  have hterm_norm (n : ℕ) : ‖g n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    let q : ℝ := (1 / 2 : ℝ) ^ (n + 1)
    let r : ℝ := ‖a n‖
    have hr : 0 ≤ r := by
      dsimp [r]
      exact norm_nonneg _
    have hq : 0 ≤ q := by
      dsimp [q]
      positivity
    have hden : 0 < 1 + r := by
      linarith
    have hfrac : r / (1 + r) ≤ 1 := by
      apply (div_le_one hden).2
      linarith
    have heq : ‖g n‖ = q * (r / (1 + r)) := by
      calc
        ‖g n‖ = ‖w n‖ * ‖a n‖ := norm_smul _ _
        _ = w n * ‖a n‖ := by rw [Real.norm_of_nonneg (hw_nonneg n)]
        _ = q * (r / (1 + r)) := by
          dsimp [w, positiveSequenceWeight]
          change (q / (1 + r)) * r = q * (r / (1 + r))
          field_simp [ne_of_gt hden]
    calc
      ‖g n‖ = q * (r / (1 + r)) := heq
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hfrac hq
      _ = q := mul_one q

  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hpow : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa using (summable_nat_add_iff 1).2 hgeom
  have hsum : Summable g := Summable.of_norm_bounded hpow hterm_norm

  have hlimit :
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g k) atTop (𝓝 f) := by
    simpa [f] using hsum.tendsto_sum_tsum_nat

  have hclosedPos : IsClosed {x : E | 0 ≤ x} := isClosed_nonneg
  have hclosedLe : IsClosed {p : E × E | p.1 ≤ p.2} :=
    isClosed_le_of_isClosed_nonneg hclosedPos

  have hpartial_nonneg (N : ℕ) :
      0 ≤ ∑ k ∈ Finset.range N, g k := by
    exact Finset.sum_nonneg (fun k hk => hterm_nonneg k)

  have hf_nonneg : 0 ≤ f := by
    have hevent : ∀ᶠ N : ℕ in atTop,
        (∑ k ∈ Finset.range N, g k) ∈ {x : E | 0 ≤ x} :=
      Filter.Eventually.of_forall hpartial_nonneg
    exact hclosedPos.mem_of_tendsto hlimit hevent

  have hpartial_le (n : ℕ) :
      ∀ᶠ N : ℕ in atTop, g n ≤ ∑ k ∈ Finset.range N, g k := by
    have hN : ∀ᶠ N : ℕ in atTop, n < N :=
      eventually_atTop.2
        ⟨n + 1, fun N hN => Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hN⟩
    filter_upwards [hN] with N hN
    exact Finset.single_le_sum
      (fun k hk => hterm_nonneg k)
      (Finset.mem_range.mpr hN)

  have hterm_le (n : ℕ) : g n ≤ f := by
    have hpair :
        Tendsto (fun N : ℕ => (g n, ∑ k ∈ Finset.range N, g k))
          atTop (𝓝 (g n, f)) :=
      tendsto_const_nhds.prodMk_nhds hlimit
    have hevent : ∀ᶠ N : ℕ in atTop,
        (g n, ∑ k ∈ Finset.range N, g k) ∈
          {p : E × E | p.1 ≤ p.2} := by
      filter_upwards [hpartial_le n] with N hN
      exact hN
    exact hclosedLe.mem_of_tendsto hpair hevent

  have hbound (n : ℕ) : a n ≤ (w n)⁻¹ • f := by
    calc
      a n = (w n)⁻¹ • (w n • a n) := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hw_pos n)), one_smul]
      _ = (w n)⁻¹ • g n := rfl
      _ ≤ (w n)⁻¹ • f :=
        smul_le_smul_of_nonneg_left (hterm_le n)
          (inv_nonneg.mpr (le_of_lt (hw_pos n)))

  have hf_eq : f = positiveSequenceGenerator a := by
    simp [f, g, w, positiveSequenceGenerator, positiveSequenceWeight]

  constructor
  · rw [← hf_eq]
    exact hf_nonneg
  · intro n
    simpa [hf_eq, w, positiveSequenceWeight] using hbound n

#print axioms positive_sequence_generator_properties


-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
-- Append after the previous task's declarations:
-- positiveSequenceWeight, positiveSequenceGenerator,
-- positive_sequence_generator_properties.

theorem compact_positive_set_has_generator
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [HasSolidNorm E]
    (K : Set E) (hK : IsCompact K) (hne : K.Nonempty)
    (hpos : ∀ x ∈ K, 0 ≤ x) :
    ∃ f : E, 0 ≤ f ∧
      K ⊆ closure {x : E | ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • f} := by
  classical

  have hsep : TopologicalSpace.SeparableSpace (↥K) :=
    TopologicalSpace.IsSeparable.separableSpace hK.isSeparable
  have : TopologicalSpace.SeparableSpace (↥K) := hsep
  have : Nonempty (↥K) := by
    rcases hne with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩

  let d : ℕ → ↥K := TopologicalSpace.denseSeq (↥K)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq (↥K)
  let a : ℕ → E := fun n => d n
  have ha : ∀ n, 0 ≤ a n := by
    intro n
    exact hpos (d n).val (d n).property

  have hgen := positive_sequence_generator_properties a ha
  let f : E := positiveSequenceGenerator a
  let I : Set E := {x : E | ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • f}

  have hwpos (n : ℕ) : 0 < positiveSequenceWeight a n := by
    dsimp [positiveSequenceWeight]
    positivity

  have hmem (n : ℕ) : a n ∈ I := by
    change ∃ c : ℝ, 0 ≤ c ∧ |a n| ≤ c • f
    refine ⟨(positiveSequenceWeight a n)⁻¹,
      inv_nonneg.mpr (le_of_lt (hwpos n)), ?_⟩
    rw [abs_of_nonneg (ha n)]
    exact hgen.2 n

  have hclosure_range : ∀ x ∈ K, x ∈ closure (Set.range a) := by
    intro x hx
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨n, hdist⟩ := hd.exists_dist_lt (⟨x, hx⟩ : ↥K) hε
    refine ⟨a n, ⟨n, rfl⟩, ?_⟩
    exact hdist

  have hrange : Set.range a ⊆ I := by
    rintro y ⟨n, rfl⟩
    exact hmem n
  have hKclosure : K ⊆ closure I := by
    intro x hx
    exact (closure_mono hrange) (hclosure_range x hx)

  refine ⟨f, hgen.1, ?_⟩
  intro x hx
  exact hKclosure hx

#print axioms compact_positive_set_has_generator

end RieszPositiveGenerator
