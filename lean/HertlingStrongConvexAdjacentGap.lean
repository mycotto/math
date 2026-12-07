import HertlingStrongConvexSortedMatchingGap

/-!
# Strongly convex matching gap from adjacent coordinate gaps

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Only adjacent occurrence positions need to satisfy the positive spacing
bound. A finite telescoping sum gives the bound for every ordered pair,
with the stronger factor equal to the number of intervening steps.
The existing strongly convex matching gap is invoked without reproving
sorting, uncrossing, or the quadratic transport gap.
The modulus is normalized as `φ t - lam * t^2`.
-/

namespace HertlingStrongConvexAdjacentGap

open HertlingConvexSortedDifferenceMatching (finConvexDifferenceCost)
open HertlingStrongConvexSortedMatchingGap
  (strongConvex_fin_cost_gap_of_ne strongConvex_sorted_matching_gap)
open scoped BigOperators

/-- Telescoping over exactly `k` successive differences starting at `i`.
The zero-step sum is included. -/
theorem finite_adjacent_telescope (f : ℕ → ℝ) (i k : ℕ) :
    (∑ r ∈ Finset.range k, (f (i + r + 1) - f (i + r))) =
      f (i + k) - f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    change f (i + k) - f i + (f (i + k + 1) - f (i + k)) =
      f (i + k + 1) - f i
    ring

/-- Adjacent lower bounds add along the actual ordered finite indices.
The auxiliary natural-index function is used only on valid indices in
`Fin n`; its value outside those indices is never used in the sum.
This quantitative statement does not require a sign condition on δ. -/
theorem adjacent_gap_mul_index_distance {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hadj : ∀ ⦃i j : Fin n⦄, j.val = i.val + 1 → δ ≤ x j - x i)
    (i j : Fin n) (hij : i ≤ j) :
    ((j.val - i.val : ℕ) : ℝ) * δ ≤ x j - x i := by
  have hij' : i.val ≤ j.val := hij
  let k : ℕ := j.val - i.val
  have hk : i.val + k = j.val := by
    dsimp [k]
    omega
  let f : ℕ → ℝ := fun r => if hr : r < n then x ⟨r, hr⟩ else 0
  have hf (r : ℕ) (hr : r < n) : f r = x ⟨r, hr⟩ := by
    simp [f, hr]
  have hstep (r : ℕ) (hr : r ∈ Finset.range k) :
      δ ≤ f (i.val + r + 1) - f (i.val + r) := by
    have hr' : r < k := Finset.mem_range.mp hr
    have hj : j.val < n := j.isLt
    have hlow : i.val + r < n := by omega
    have hhigh : i.val + r + 1 < n := by omega
    rw [hf _ hhigh, hf _ hlow]
    exact hadj (i := ⟨i.val + r, hlow⟩)
      (j := ⟨i.val + r + 1, hhigh⟩) rfl
  calc
    ((j.val - i.val : ℕ) : ℝ) * δ =
        ∑ _r ∈ Finset.range k, δ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, k]
    _ ≤ ∑ r ∈ Finset.range k, (f (i.val + r + 1) - f (i.val + r)) :=
      Finset.sum_le_sum hstep
    _ = f (i.val + k) - f i.val := finite_adjacent_telescope f i.val k
    _ = x j - x i := by
      rw [hk, hf _ j.isLt, hf _ i.isLt]

/-- For nonnegative δ, the adjacent lower bound is a lower bound on
all strictly ordered pairs. Empty and singleton coordinate sets are
included, since the pair condition is then vacuous. -/
theorem adjacent_gap_all_ordered {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hadj : ∀ ⦃i j : Fin n⦄, j.val = i.val + 1 → δ ≤ x j - x i) :
    ∀ ⦃i j : Fin n⦄, i < j → δ ≤ x j - x i := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hdistNat : 1 ≤ j.val - i.val := by omega
  have hdist : (1 : ℝ) ≤ ((j.val - i.val : ℕ) : ℝ) := by
    exact_mod_cast hdistNat
  calc
    δ = 1 * δ := (one_mul δ).symm
    _ ≤ ((j.val - i.val : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hdist hδ
    _ ≤ x j - x i := adjacent_gap_mul_index_distance x δ hadj i j hij.le

/-- The original strong-convex matching gap, now requiring lower
bounds only between neighboring coordinate positions. -/
theorem strongConvex_fin_cost_gap_of_adjacent {n : ℕ} (φ : ℝ → ℝ)
    (lam δx δy : ℝ) (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, j.val = i.val + 1 → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, j.val = i.val + 1 → δy ≤ y j - y i)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    2 * lam * δx * δy ≤
      finConvexDifferenceCost φ x y σ -
        finConvexDifferenceCost φ x y (Equiv.refl (Fin n)) := by
  exact strongConvex_fin_cost_gap_of_ne φ lam δx δy hlam hφ x y hδx hδy
    (adjacent_gap_all_ordered x δx hδx.le hx)
    (adjacent_gap_all_ordered y δy hδy.le hy) σ hσ

/-- Equivalent finite-sum formulation, directly using the original
matching theorem with the newly derived all-pairs bounds. -/
theorem strongConvex_sorted_matching_adjacent_gap {n : ℕ} (φ : ℝ → ℝ)
    (lam δx δy : ℝ) (hlam : 0 ≤ lam)
    (hφ : ConvexOn ℝ Set.univ (fun t : ℝ => φ t - lam * t^2))
    (x y : Fin n → ℝ) (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, j.val = i.val + 1 → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, j.val = i.val + 1 → δy ≤ y j - y i)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    (∑ k : Fin n, φ (y k - x k)) + 2 * lam * δx * δy ≤
      ∑ k : Fin n, φ (y (σ k) - x k) := by
  exact strongConvex_sorted_matching_gap φ lam δx δy hlam hφ x y hδx hδy
    (adjacent_gap_all_ordered x δx hδx.le hx)
    (adjacent_gap_all_ordered y δy hδy.le hy) σ hσ

end HertlingStrongConvexAdjacentGap

#print axioms HertlingStrongConvexAdjacentGap.finite_adjacent_telescope
#print axioms HertlingStrongConvexAdjacentGap.adjacent_gap_mul_index_distance
#print axioms HertlingStrongConvexAdjacentGap.adjacent_gap_all_ordered
#print axioms HertlingStrongConvexAdjacentGap.strongConvex_fin_cost_gap_of_adjacent
#print axioms HertlingStrongConvexAdjacentGap.strongConvex_sorted_matching_adjacent_gap
