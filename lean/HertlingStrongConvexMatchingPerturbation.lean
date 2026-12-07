import HertlingStrongConvexSortedMatchingGap

/-!
# Stability of strongly convex sorted matching under uniform cost perturbations

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The perturbed total cost is a real function on the actual permutations of
`Fin n`. It need not itself be a convex difference cost. The original cost
and its quantitative nonidentity gap are reused without reproving them.
The two uniform error bounds cost at most `2 * ε` in the objective gap.
-/

namespace HertlingStrongConvexMatchingPerturbation

open HertlingConvexSortedDifferenceMatching (finConvexDifferenceCost)
open HertlingStrongConvexSortedMatchingGap (strongConvex_fin_cost_gap_of_ne)

/-- The original gap loses at most twice the uniform absolute error in the
actual total cost. No strict smallness assumption on ε is needed here. -/
theorem strongConvex_perturbed_matching_gap {n : ℕ}
    (φ : ℝ → ℝ) (lam δx δy ε : ℝ)
    (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (perturbed : Equiv.Perm (Fin n) → ℝ)
    (hpert : ∀ τ : Equiv.Perm (Fin n),
      |perturbed τ - finConvexDifferenceCost φ x y τ| ≤ ε)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    2 * lam * δx * δy - 2 * ε ≤
      perturbed σ - perturbed (Equiv.refl (Fin n)) := by
  have hbase := strongConvex_fin_cost_gap_of_ne φ lam δx δy hlam hφ x y
    hδx hδy hx hy σ hσ
  have hσlower := (abs_le.mp (hpert σ)).1
  have hidupper := (abs_le.mp (hpert (Equiv.refl (Fin n)))).2
  linarith only [hbase, hσlower, hidupper]

/-- Every nonidentity permutation has strictly greater perturbed cost if
`2 * ε` is strictly smaller than the certified original gap. -/
theorem strongConvex_perturbed_matching_lt {n : ℕ}
    (φ : ℝ → ℝ) (lam δx δy ε : ℝ)
    (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (perturbed : Equiv.Perm (Fin n) → ℝ)
    (hpert : ∀ τ : Equiv.Perm (Fin n),
      |perturbed τ - finConvexDifferenceCost φ x y τ| ≤ ε)
    (hε : 2 * ε < 2 * lam * δx * δy)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    perturbed (Equiv.refl (Fin n)) < perturbed σ := by
  have hgap := strongConvex_perturbed_matching_gap φ lam δx δy ε hlam hφ x y
    hδx hδy hx hy perturbed hpert σ hσ
  exact sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr hε) hgap)

/-- Full minimizer classification on the actual finite permutation space.
The unique minimizer is the identity, including the vacuous sizes 0 and 1. -/
theorem strongConvex_perturbed_matching_unique {n : ℕ}
    (φ : ℝ → ℝ) (lam δx δy ε : ℝ)
    (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (perturbed : Equiv.Perm (Fin n) → ℝ)
    (hpert : ∀ τ : Equiv.Perm (Fin n),
      |perturbed τ - finConvexDifferenceCost φ x y τ| ≤ ε)
    (hε : 2 * ε < 2 * lam * δx * δy)
    (σ : Equiv.Perm (Fin n)) :
    (∀ τ : Equiv.Perm (Fin n), perturbed σ ≤ perturbed τ) ↔
      σ = Equiv.refl (Fin n) := by
  constructor
  · intro hmin
    by_contra hne
    have hstrict := strongConvex_perturbed_matching_lt φ lam δx δy ε hlam hφ x y
      hδx hδy hx hy perturbed hpert hε σ hne
    exact (not_lt_of_ge (hmin (Equiv.refl (Fin n)))) hstrict
  · intro hσ
    subst σ
    intro τ
    by_cases hτ : τ = Equiv.refl (Fin n)
    · simp [hτ]
    · exact (strongConvex_perturbed_matching_lt φ lam δx δy ε hlam hφ x y
        hδx hδy hx hy perturbed hpert hε τ hτ).le

end HertlingStrongConvexMatchingPerturbation

#print axioms HertlingStrongConvexMatchingPerturbation.strongConvex_perturbed_matching_gap
#print axioms HertlingStrongConvexMatchingPerturbation.strongConvex_perturbed_matching_lt
#print axioms HertlingStrongConvexMatchingPerturbation.strongConvex_perturbed_matching_unique
