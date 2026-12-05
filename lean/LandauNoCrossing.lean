import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-! Fixed-energy sign preservation in §3 of DOI 10.5281/zenodo.24837989. -/
namespace LandauNoCrossing

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem preconnected_continuous_sign_iff
    {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsPreconnected K)
    (f : α → ℝ) (hf : ContinuousOn f K)
    (E : ℝ) (hne : ∀ x ∈ K, f x ≠ E)
    (x₀ : α) (hx₀ : x₀ ∈ K) :
    ∀ x ∈ K,
      (f x < E ↔ f x₀ < E) ∧ (E < f x ↔ E < f x₀) := by
  rcases hK.mapsTo_Ioi_or_Iio hf hne with hpos | hneg
  · intro x hx
    have hxpos : E < f x := by
      simpa only [Set.mem_Ioi] using hpos hx
    have hx₀pos : E < f x₀ := by
      simpa only [Set.mem_Ioi] using hpos hx₀
    constructor
    · constructor
      · intro h
        linarith
      · intro h
        linarith
    · constructor
      · intro _
        exact hx₀pos
      · intro _
        exact hxpos
  · intro x hx
    have hxneg : f x < E := by
      simpa only [Set.mem_Iio] using hneg hx
    have hx₀neg : f x₀ < E := by
      simpa only [Set.mem_Iio] using hneg hx₀
    constructor
    · constructor
      · intro _
        exact hx₀neg
      · intro _
        exact hxneg
    · constructor
      · intro h
        linarith
      · intro h
        linarith

theorem no_energy_crossing_three
    {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsPreconnected K)
    (E : ℝ)
    (lam₁ lam₂ lam₃ : α → ℝ)
    (hlam₁ : ContinuousOn lam₁ K)
    (hlam₂ : ContinuousOn lam₂ K)
    (hlam₃ : ContinuousOn lam₃ K)
    (hnonzero : ∀ x ∈ K,
      (E - lam₁ x) * (E - lam₂ x) * (E - lam₃ x) ≠ 0)
    (x₀ : α) (hx₀ : x₀ ∈ K) :
    (∀ x ∈ K,
      (lam₁ x < E ↔ lam₁ x₀ < E) ∧
      (E < lam₁ x ↔ E < lam₁ x₀)) ∧
    (∀ x ∈ K,
      (lam₂ x < E ↔ lam₂ x₀ < E) ∧
      (E < lam₂ x ↔ E < lam₂ x₀)) ∧
    (∀ x ∈ K,
      (lam₃ x < E ↔ lam₃ x₀ < E) ∧
      (E < lam₃ x ↔ E < lam₃ x₀)) := by
  have hne₁ : ∀ x ∈ K, lam₁ x ≠ E := by
    intro x hx h
    apply hnonzero x hx
    simp [h]
  have hne₂ : ∀ x ∈ K, lam₂ x ≠ E := by
    intro x hx h
    apply hnonzero x hx
    simp [h]
  have hne₃ : ∀ x ∈ K, lam₃ x ≠ E := by
    intro x hx h
    apply hnonzero x hx
    simp [h]

  exact ⟨
    preconnected_continuous_sign_iff hK lam₁ hlam₁ E hne₁ x₀ hx₀,
    preconnected_continuous_sign_iff hK lam₂ hlam₂ E hne₂ x₀ hx₀,
    preconnected_continuous_sign_iff hK lam₃ hlam₃ E hne₃ x₀ hx₀
  ⟩

#print axioms no_energy_crossing_three

end LandauNoCrossing
