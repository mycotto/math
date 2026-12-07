import HertlingConvexSortedDifferenceMatching

/-!
# Strict convex sorted difference matching

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Use the existing complementary convex weights, actual finite-position
permutations, and the existing terminating inversion-swap chain.
Only the strict improvement needs a new proof. The function is genuinely
strictly convex on the real line; no square-cost specialization is used.
-/

namespace HertlingStrictConvexSortedMatching

open HertlingConvexDifferenceUncrossing (outer_interval_complementary_weights
  convexDifferenceCost)
open HertlingConvexSortedDifferenceMatching
open HertlingStrictMonotoneTransportEquality (nonidentity_perm_has_strict_inversion)
open scoped BigOperators

/-- Strict version of the outer-interval pair inequality. The upstream
weights are positive because p lies strictly between the outer endpoints. -/
theorem strictConvex_outer_interval_pair_sum_lt (φ : ℝ → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ φ) (u v p q : ℝ)
    (hp : u < p ∧ p < v) (hsum : p + q = u + v) :
    φ p + φ q < φ u + φ v := by
  obtain ⟨s, t, hs, ht, hst, hpw, hqw⟩ :=
    outer_interval_complementary_weights u v p q ⟨hp.1.le, hp.2.le⟩ hsum
  have hspos : 0 < s := by
    by_contra! hn
    have he : s = 0 := le_antisymm hn hs
    have ht1 : t = 1 := by linarith only [hst, he]
    rw [he, ht1, zero_mul, one_mul, zero_add] at hpw
    exact hp.2.ne hpw.symm
  have htpos : 0 < t := by
    by_contra! hn
    have he : t = 0 := le_antisymm hn ht
    have hs1 : s = 1 := by linarith only [hst, he]
    rw [hs1, he, one_mul, zero_mul, add_zero] at hpw
    exact hp.1.ne hpw
  have huv : u ≠ v := (hp.1.trans hp.2).ne
  have hts : t + s = 1 := by simpa only [add_comm] using hst
  have hpφ : φ p < s * φ u + t * φ v := by
    simpa only [smul_eq_mul, hpw] using
      (hφ.2 (Set.mem_univ u) (Set.mem_univ v) huv hspos htpos hst)
  have hqφ : φ q < t * φ u + s * φ v := by
    simpa only [smul_eq_mul, hqw] using
      (hφ.2 (Set.mem_univ u) (Set.mem_univ v) huv htpos hspos hts)
  calc
    φ p + φ q < (s * φ u + t * φ v) + (t * φ u + s * φ v) :=
      add_lt_add hpφ hqφ
    _ = (s + t) * (φ u + φ v) := by ring
    _ = φ u + φ v := by rw [hst, one_mul]

/-- When both pairs of coordinates are strictly ordered, removing the
crossing is a strict improvement for every strictly convex difference cost. -/
theorem strictConvex_difference_uncrossing (φ : ℝ → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ φ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ < x₂) (hy : y₁ < y₂) :
    φ (y₁ - x₁) + φ (y₂ - x₂) <
      φ (y₂ - x₁) + φ (y₁ - x₂) := by
  have hp : y₁ - x₂ < y₁ - x₁ ∧ y₁ - x₁ < y₂ - x₁ :=
    ⟨by linarith only [hx], by linarith only [hy]⟩
  have hsum : (y₁ - x₁) + (y₂ - x₂) = (y₁ - x₂) + (y₂ - x₁) := by
    ring
  calc
    φ (y₁ - x₁) + φ (y₂ - x₂) < φ (y₁ - x₂) + φ (y₂ - x₁) :=
      strictConvex_outer_interval_pair_sum_lt φ hφ
        (y₁ - x₂) (y₂ - x₁) (y₁ - x₁) (y₂ - x₂) hp hsum
    _ = φ (y₂ - x₁) + φ (y₁ - x₂) := add_comm _ _

/-- A single actual inversion swap strictly decreases the original finite
convex difference cost. All other occurrence positions retain their costs.
The small sum decomposition is local since the upstream helper is private. -/
theorem fin_strict_inversion_swap_cost_lt {n : ℕ} (φ : ℝ → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) (hinv : σ j < σ i) :
    finConvexDifferenceCost φ x y ((Equiv.swap i j).trans σ) <
      finConvexDifferenceCost φ x y σ := by
  let c : Fin n → ℝ := fun k => φ (y (σ k) - x k)
  let d : Fin n → ℝ := fun k => φ (y (((Equiv.swap i j).trans σ) k) - x k)
  let s := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij.ne, Finset.mem_univ j⟩
  have hsplit (w : Fin n → ℝ) :
      (∑ k : Fin n, w k) = (∑ k ∈ s, w k) + w j + w i := by
    calc
      (∑ k : Fin n, w k) =
          (∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, w k) + w i :=
        (Finset.sum_erase_add _ w hi).symm
      _ = _ := by
        dsimp [s]
        rw [Finset.sum_erase_add _ w hj]
  have hrest : (∑ k ∈ s, d k) = ∑ k ∈ s, c k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j := hk
    have hj' := Finset.mem_erase.mp hk'
    have hi' := Finset.mem_erase.mp hj'.2
    simp only [c, d, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi'.1 hj'.1]
  have hpair := strictConvex_difference_uncrossing φ hφ
    (x i) (x j) (y (σ j)) (y (σ i)) (hx hij) (hy hinv)
  change (∑ k : Fin n, d k) < (∑ k : Fin n, c k)
  rw [hsplit d, hsplit c, hrest]
  simp only [c, d, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linarith only [hpair]

/-- Every nonidentity matching has strictly larger cost than identity.
Find one strict inversion, improve it strictly, and then use the existing
convex nonincrease theorem along a terminating swap chain for the tail. -/
theorem strictConvex_fin_cost_lt_of_ne {n : ℕ} (φ : ℝ → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (σ : Equiv.Perm (Fin n))
    (hσ : σ ≠ Equiv.refl (Fin n)) :
    finConvexDifferenceCost φ x y (Equiv.refl (Fin n)) <
      finConvexDifferenceCost φ x y σ := by
  obtain ⟨i, j, hij, hinv⟩ := nonidentity_perm_has_strict_inversion σ hσ
  let τ : Equiv.Perm (Fin n) := (Equiv.swap i j).trans σ
  have hstep : finConvexDifferenceCost φ x y τ <
      finConvexDifferenceCost φ x y σ :=
    fin_strict_inversion_swap_cost_lt φ hφ x y hx hy σ hij hinv
  obtain ⟨k, ht, _⟩ := inversion_swap_chain_to_identity τ
  exact lt_of_le_of_lt
    (inversion_swap_chain_cost_le φ hφ.convexOn x y hx.monotone hy.monotone ht) hstep

/-- Equality in the existing optimality bound characterizes exactly the
identity permutation of actual occurrence positions, including n = 0,1. -/
theorem strictConvex_sorted_matching_unique {n : ℕ} (φ : ℝ → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (σ : Equiv.Perm (Fin n)) :
    finConvexDifferenceCost φ x y σ =
      finConvexDifferenceCost φ x y (Equiv.refl (Fin n)) ↔
      σ = Equiv.refl (Fin n) := by
  constructor
  · intro he
    by_contra hn
    exact (strictConvex_fin_cost_lt_of_ne φ hφ x y hx hy σ hn).ne he.symm
  · intro he
    subst σ
    rfl

/-- The same strict result for the actual upstream zipped-list cost, with
all n coordinates retained (no truncation or change of matching). -/
theorem strictConvex_sorted_list_matching_lt {n : ℕ} (φ : ℝ → ℝ)
    (hφ : StrictConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (σ : Equiv.Perm (Fin n))
    (hσ : σ ≠ Equiv.refl (Fin n)) :
    convexDifferenceCost φ (List.ofFn x) (List.ofFn y) <
      convexDifferenceCost φ (List.ofFn x) (List.ofFn (fun i => y (σ i))) := by
  rw [convexDifferenceCost_ofFn, convexDifferenceCost_ofFn]
  simpa only [finConvexDifferenceCost, Equiv.refl_apply] using
    strictConvex_fin_cost_lt_of_ne φ hφ x y hx hy σ hσ

end HertlingStrictConvexSortedMatching

#print axioms HertlingStrictConvexSortedMatching.strictConvex_outer_interval_pair_sum_lt
#print axioms HertlingStrictConvexSortedMatching.strictConvex_difference_uncrossing
#print axioms HertlingStrictConvexSortedMatching.fin_strict_inversion_swap_cost_lt
#print axioms HertlingStrictConvexSortedMatching.strictConvex_fin_cost_lt_of_ne
#print axioms HertlingStrictConvexSortedMatching.strictConvex_sorted_matching_unique
#print axioms HertlingStrictConvexSortedMatching.strictConvex_sorted_list_matching_lt
