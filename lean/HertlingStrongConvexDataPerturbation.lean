import HertlingStrongConvexMatchingPerturbation

/-!
# Stability of strongly convex matching under coordinate data perturbations

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The old and new data use the same actual `Fin n` occurrence positions.
Lipschitz control is needed only on a set containing every old and new
pairwise difference, not globally on the real line. This is compatible
with a positive strong-convexity modulus. The old quantitative matching
perturbation results are used without reproving the gap or sorting.
The modulus is normalized as `φ t - lam * t^2`.
-/

namespace HertlingStrongConvexDataPerturbation

open HertlingConvexSortedDifferenceMatching (finConvexDifferenceCost)
open HertlingStrongConvexMatchingPerturbation
  (strongConvex_perturbed_matching_gap strongConvex_perturbed_matching_unique)
open scoped BigOperators NNReal

/-- Perturbing both endpoints by at most η perturbs their actual
signed difference by at most `2 * η`. -/
theorem pair_difference_data_error (x y x' y' η : ℝ)
    (hx : |x' - x| ≤ η) (hy : |y' - y| ≤ η) :
    |(y' - x') - (y - x)| ≤ 2 * η := by
  have he : (y' - x') - (y - x) = (y' - y) + (x - x') := by ring
  rw [he]
  calc
    |(y' - y) + (x - x')| ≤ |y' - y| + |x - x'| := abs_add_le _ _
    _ = |y' - y| + |x' - x| := by rw [abs_sub_comm x x']
    _ ≤ η + η := add_le_add hy hx
    _ = 2 * η := by ring

/-- A uniform error bound for every actual bijective matching. The
Lipschitz domain contains both old and new differences for all pairs,
so it works simultaneously for every permutation. Empty data are allowed. -/
theorem finConvexDifferenceCost_data_perturbation {n : ℕ}
    (φ : ℝ → ℝ) (S : Set ℝ) (K : ℝ≥0) (η : ℝ)
    (hLip : LipschitzOnWith K φ S)
    (x y x' y' : Fin n → ℝ)
    (hxerr : ∀ i : Fin n, |x' i - x i| ≤ η)
    (hyerr : ∀ i : Fin n, |y' i - y i| ≤ η)
    (hdom : ∀ i j : Fin n, y j - x i ∈ S)
    (hdom' : ∀ i j : Fin n, y' j - x' i ∈ S)
    (σ : Equiv.Perm (Fin n)) :
    |finConvexDifferenceCost φ x' y' σ - finConvexDifferenceCost φ x y σ| ≤
      2 * (n : ℝ) * (K : ℝ) * η := by
  have hK : 0 ≤ (K : ℝ) := by positivity
  have hpoint (i : Fin n) :
      |φ (y' (σ i) - x' i) - φ (y (σ i) - x i)| ≤
        2 * (K : ℝ) * η := by
    have hd := pair_difference_data_error (x i) (y (σ i))
      (x' i) (y' (σ i)) η (hxerr i) (hyerr (σ i))
    have hl : |φ (y' (σ i) - x' i) - φ (y (σ i) - x i)| ≤
        (K : ℝ) * |(y' (σ i) - x' i) - (y (σ i) - x i)| := by
      simpa only [Real.dist_eq] using
        (lipschitzOnWith_iff_dist_le_mul.mp hLip)
          (y' (σ i) - x' i) (hdom' i (σ i))
          (y (σ i) - x i) (hdom i (σ i))
    calc
      |φ (y' (σ i) - x' i) - φ (y (σ i) - x i)| ≤
          (K : ℝ) * |(y' (σ i) - x' i) - (y (σ i) - x i)| := hl
      _ ≤ (K : ℝ) * (2 * η) := mul_le_mul_of_nonneg_left hd hK
      _ = 2 * (K : ℝ) * η := by ring
  unfold finConvexDifferenceCost
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin n, (φ (y' (σ i) - x' i) - φ (y (σ i) - x i))| ≤
        ∑ i : Fin n, |φ (y' (σ i) - x' i) - φ (y (σ i) - x i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 * (K : ℝ) * η) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = 2 * (n : ℝ) * (K : ℝ) * η := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      <;> ring

/-- Quantitative remaining cost gap. The error at the original identity
and that at a competing permutation are both accounted for by the
upstream uniform-total-cost perturbation theorem. -/
theorem strongConvex_data_perturbed_matching_gap {n : ℕ}
    (φ : ℝ → ℝ) (lam δx δy : ℝ)
    (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y x' y' : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (S : Set ℝ) (K : ℝ≥0) (η : ℝ) (hLip : LipschitzOnWith K φ S)
    (hxerr : ∀ i : Fin n, |x' i - x i| ≤ η)
    (hyerr : ∀ i : Fin n, |y' i - y i| ≤ η)
    (hdom : ∀ i j : Fin n, y j - x i ∈ S)
    (hdom' : ∀ i j : Fin n, y' j - x' i ∈ S)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    2 * lam * δx * δy - 4 * (n : ℝ) * (K : ℝ) * η ≤
      finConvexDifferenceCost φ x' y' σ -
        finConvexDifferenceCost φ x' y' (Equiv.refl (Fin n)) := by
  have hpert : ∀ τ : Equiv.Perm (Fin n),
      |finConvexDifferenceCost φ x' y' τ - finConvexDifferenceCost φ x y τ| ≤
        2 * (n : ℝ) * (K : ℝ) * η :=
    finConvexDifferenceCost_data_perturbation φ S K η hLip x y x' y'
      hxerr hyerr hdom hdom'
  calc
    2 * lam * δx * δy - 4 * (n : ℝ) * (K : ℝ) * η =
        2 * lam * δx * δy - 2 * (2 * (n : ℝ) * (K : ℝ) * η) := by ring
    _ ≤ finConvexDifferenceCost φ x' y' σ -
        finConvexDifferenceCost φ x' y' (Equiv.refl (Fin n)) :=
      strongConvex_perturbed_matching_gap φ lam δx δy
        (2 * (n : ℝ) * (K : ℝ) * η) hlam hφ x y hδx hδy hx hy
        (finConvexDifferenceCost φ x' y') hpert σ hσ

/-- The unique minimum on the actual perturbed data is still the original
identity matching of occurrence positions. No re-sorting or assumption
of strict ordering of the perturbed data is made. -/
theorem strongConvex_data_perturbed_matching_unique {n : ℕ}
    (φ : ℝ → ℝ) (lam δx δy : ℝ)
    (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y x' y' : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (S : Set ℝ) (K : ℝ≥0) (η : ℝ) (hLip : LipschitzOnWith K φ S)
    (hxerr : ∀ i : Fin n, |x' i - x i| ≤ η)
    (hyerr : ∀ i : Fin n, |y' i - y i| ≤ η)
    (hdom : ∀ i j : Fin n, y j - x i ∈ S)
    (hdom' : ∀ i j : Fin n, y' j - x' i ∈ S)
    (hsmall : 4 * (n : ℝ) * (K : ℝ) * η < 2 * lam * δx * δy)
    (σ : Equiv.Perm (Fin n)) :
    (∀ τ : Equiv.Perm (Fin n),
      finConvexDifferenceCost φ x' y' σ ≤ finConvexDifferenceCost φ x' y' τ) ↔
      σ = Equiv.refl (Fin n) := by
  have hpert : ∀ τ : Equiv.Perm (Fin n),
      |finConvexDifferenceCost φ x' y' τ - finConvexDifferenceCost φ x y τ| ≤
        2 * (n : ℝ) * (K : ℝ) * η :=
    finConvexDifferenceCost_data_perturbation φ S K η hLip x y x' y'
      hxerr hyerr hdom hdom'
  have hsmall' : 2 * (2 * (n : ℝ) * (K : ℝ) * η) < 2 * lam * δx * δy := by
    rw [show 2 * (2 * (n : ℝ) * (K : ℝ) * η) =
      4 * (n : ℝ) * (K : ℝ) * η by ring]
    exact hsmall
  exact strongConvex_perturbed_matching_unique φ lam δx δy
    (2 * (n : ℝ) * (K : ℝ) * η) hlam hφ x y hδx hδy hx hy
    (finConvexDifferenceCost φ x' y') hpert hsmall' σ

end HertlingStrongConvexDataPerturbation

#print axioms HertlingStrongConvexDataPerturbation.pair_difference_data_error
#print axioms HertlingStrongConvexDataPerturbation.finConvexDifferenceCost_data_perturbation
#print axioms HertlingStrongConvexDataPerturbation.strongConvex_data_perturbed_matching_gap
#print axioms HertlingStrongConvexDataPerturbation.strongConvex_data_perturbed_matching_unique
