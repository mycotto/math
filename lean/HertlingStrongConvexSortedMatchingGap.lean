import HertlingConvexSortedDifferenceMatching
import HertlingMonotoneTransportGap

/-!
# Strongly convex sorted difference matching: quantitative gap

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Use the existing finite convex difference cost and squared matching cost.
The convex remainder `φ(t) - λ * t^2` is minimized at the identity;
the squared part supplies the entire quantitative gap. No exchange chain
or sorting theorem is reproved. The normalization is λ * t^2, not λ * t^2 / 2.
-/

namespace HertlingStrongConvexSortedMatchingGap

open HertlingConvexSortedDifferenceMatching (finConvexDifferenceCost
  monotone_fin_convex_cost_le_permutation)
open HertlingStrictMonotoneTransportEquality (matchingCost matchingCost_eq_sum)
open HertlingMonotoneTransportGap (strictMono_of_positive_gap matchingCost_gap_of_ne)
open scoped BigOperators

/-- Exact decomposition of the original cost for any actual permutation.
No convexity or sign condition is needed for this algebraic identity. -/
theorem finConvexDifferenceCost_decompose {n : ℕ} (φ : ℝ → ℝ) (lam : ℝ)
    (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    finConvexDifferenceCost φ x y σ =
      finConvexDifferenceCost (fun t : ℝ => φ t - lam * t^2) x y σ +
        lam * matchingCost x y σ := by
  rw [matchingCost_eq_sum]
  unfold finConvexDifferenceCost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A nonidentity matching pays at least `2 * lam * δx * δy` more
than the identity. The positive lower bounds apply to all ordered pairs.
The statement includes lam = 0 and the vacuous cases n = 0, 1. -/
theorem strongConvex_fin_cost_gap_of_ne {n : ℕ} (φ : ℝ → ℝ) (lam δx δy : ℝ)
    (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    2 * lam * δx * δy ≤
      finConvexDifferenceCost φ x y σ -
        finConvexDifferenceCost φ x y (Equiv.refl (Fin n)) := by
  have hxmono := (strictMono_of_positive_gap x δx hδx hx).monotone
  have hymono := (strictMono_of_positive_gap y δy hδy hy).monotone
  let ψ : ℝ → ℝ := fun t => φ t - lam * t^2
  have hψ : ConvexOn ℝ Set.univ ψ := hφ
  have hr : finConvexDifferenceCost ψ x y (Equiv.refl (Fin n)) ≤
      finConvexDifferenceCost ψ x y σ := by
    simpa only [finConvexDifferenceCost, Equiv.refl_apply] using
      monotone_fin_convex_cost_le_permutation ψ hψ x y hxmono hymono σ
  have hs := matchingCost_gap_of_ne x y δx δy hδx hδy hx hy σ hσ
  calc
    2 * lam * δx * δy = lam * (2 * δx * δy) := by ring
    _ ≤ lam * (matchingCost x y σ - matchingCost x y (Equiv.refl (Fin n))) :=
      mul_le_mul_of_nonneg_left hs hlam
    _ ≤ (finConvexDifferenceCost ψ x y σ -
          finConvexDifferenceCost ψ x y (Equiv.refl (Fin n))) +
        lam * (matchingCost x y σ - matchingCost x y (Equiv.refl (Fin n))) :=
      le_add_of_nonneg_left (sub_nonneg.mpr hr)
    _ = finConvexDifferenceCost φ x y σ -
        finConvexDifferenceCost φ x y (Equiv.refl (Fin n)) := by
      rw [finConvexDifferenceCost_decompose φ lam x y σ,
        finConvexDifferenceCost_decompose φ lam x y (Equiv.refl (Fin n))]
      dsimp only [ψ]
      ring

/-- The same bound directly in the finite-sum formulation of sorted matching. -/
theorem strongConvex_sorted_matching_gap {n : ℕ} (φ : ℝ → ℝ) (lam δx δy : ℝ)
    (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    (∑ k : Fin n, φ (y k - x k)) + 2 * lam * δx * δy ≤
      ∑ k : Fin n, φ (y (σ k) - x k) := by
  have h := strongConvex_fin_cost_gap_of_ne φ lam δx δy hlam hφ x y
    hδx hδy hx hy σ hσ
  simp only [finConvexDifferenceCost, Equiv.refl_apply] at h
  linarith only [h]

end HertlingStrongConvexSortedMatchingGap

#print axioms HertlingStrongConvexSortedMatchingGap.finConvexDifferenceCost_decompose
#print axioms HertlingStrongConvexSortedMatchingGap.strongConvex_fin_cost_gap_of_ne
#print axioms HertlingStrongConvexSortedMatchingGap.strongConvex_sorted_matching_gap
