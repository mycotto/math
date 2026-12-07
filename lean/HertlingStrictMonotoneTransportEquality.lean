import HertlingMonotoneSquaredTransport

/-!
# Strict monotone squared transport: uniqueness

Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The cost is the original squared coordinate cost of the actual lists of
finite coordinates. A strict inversion is removed by a single swap of
positions (not of values). The original crossing identity yields the exact
improvement. The existing monotone matching bound then proves uniqueness.
No spectral realization or novelty is asserted.
-/

namespace HertlingStrictMonotoneTransportEquality

open HertlingEndpointPathL2Coupling (coordinateL2Sq)
open HertlingMonotoneSquaredTransport
open scoped BigOperators

/-- An actual matching of the occurrence positions of two finite tuples. -/
noncomputable def matchingCost {n : ℕ} (x y : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  coordinateL2Sq (List.ofFn x) (List.ofFn (fun k => y (σ k)))

theorem matchingCost_eq_sum {n : ℕ} (x y : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    matchingCost x y σ = ∑ k : Fin n, (y (σ k) - x k)^2 := by
  exact coordinateL2Sq_ofFn x (fun k => y (σ k))

/-- Every nonidentity permutation of a finite chain has a strict inversion.
This also covers the vacuous cases `n = 0` and `n = 1`. -/
theorem nonidentity_perm_has_strict_inversion {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    ∃ i j : Fin n, i < j ∧ σ j < σ i := by
  by_contra h
  have hm : Monotone (σ : Fin n → Fin n) := by
    intro i j hij
    by_cases he : i = j
    · subst j
      exact le_rfl
    · have hij' : i < j := lt_of_le_of_ne hij he
      exact le_of_not_gt (fun hn => h ⟨i, j, hij', hn⟩)
  have hs : Tuple.sort (σ : Fin n → Fin n) = Equiv.refl (Fin n) :=
    Tuple.sort_eq_refl_iff_monotone.mpr hm
  have hi : σ⁻¹ = Equiv.refl (Fin n) := (Tuple.sort_perm σ).symm.trans hs
  apply hσ
  apply Equiv.ext
  intro i
  have he := congrArg (fun ρ : Equiv.Perm (Fin n) => ρ (σ i)) hi
  change σ.symm (σ i) = σ i at he
  rw [σ.symm_apply_apply] at he
  exact he.symm

/-- Isolate two distinct coordinates; the other coordinates are unchanged. -/
private theorem sum_split_two {n : ℕ} (c : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    (∑ k : Fin n, c k) =
      (∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, c k) +
        c j + c i := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  calc
    (∑ k : Fin n, c k) =
        (∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, c k) + c i :=
      (Finset.sum_erase_add _ c hi).symm
    _ = _ := by rw [Finset.sum_erase_add _ c hj]

/-- Exact cost reduction from exchanging the assignments at `i` and `j`.
`(Equiv.swap i j).trans σ` acts as `σ ∘ swap i j` on positions. -/
theorem matching_swap_cost_difference {n : ℕ} (x y : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    matchingCost x y σ - matchingCost x y ((Equiv.swap i j).trans σ) =
      2 * (x j - x i) * (y (σ i) - y (σ j)) := by
  simp only [matchingCost_eq_sum]
  let C : Fin n → ℝ := fun k => (y (σ k) - x k)^2
  let C' : Fin n → ℝ := fun k => (y (((Equiv.swap i j).trans σ) k) - x k)^2
  change (∑ k : Fin n, C k) - (∑ k : Fin n, C' k) = _
  have hrest :
      (∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, C k) =
        ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, C' k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_erase.mp hk
    have hk_i : k ≠ i := (Finset.mem_erase.mp hk'.2).1
    have hk_j : k ≠ j := hk'.1
    simp only [C, C', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hk_i hk_j]
  rw [sum_split_two C hij, sum_split_two C' hij, hrest]
  simp only [C, C', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [← crossing_cost_difference (x i) (x j) (y (σ j)) (y (σ i))]
  ring

/-- A strict inversion strictly decreases the actual matching cost after
swapping exactly the two indicated positions. -/
theorem strict_inversion_swap_lt {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) (hinv : σ j < σ i) :
    matchingCost x y ((Equiv.swap i j).trans σ) < matchingCost x y σ := by
  apply sub_pos.mp
  rw [matching_swap_cost_difference x y σ hij.ne]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hx hij)))
    (sub_pos.mpr (hy hinv))

/-- The earlier global optimality theorem, for the same actual list cost. -/
theorem matchingCost_identity_le {n : ℕ} (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) (σ : Equiv.Perm (Fin n)) :
    matchingCost x y (Equiv.refl (Fin n)) ≤ matchingCost x y σ := by
  simp only [matchingCost_eq_sum, Equiv.refl_apply]
  exact monotone_fin_cost_le_permutation x y hx hy σ

/-- Strictly increasing tuples have a strictly cheaper identity matching
than any other permutation. No assumption of nonempty tuples is needed. -/
theorem strictly_monotone_transport_lt_of_ne {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (σ : Equiv.Perm (Fin n))
    (hσ : σ ≠ Equiv.refl (Fin n)) :
    matchingCost x y (Equiv.refl (Fin n)) < matchingCost x y σ := by
  obtain ⟨i, j, hij, hinv⟩ := nonidentity_perm_has_strict_inversion σ hσ
  exact lt_of_le_of_lt
    (matchingCost_identity_le x y hx.monotone hy.monotone ((Equiv.swap i j).trans σ))
    (strict_inversion_swap_lt x y hx hy σ hij hinv)

/-- Complete equality classification for the optimal matching cost. -/
theorem strictly_monotone_transport_eq_iff {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (σ : Equiv.Perm (Fin n)) :
    matchingCost x y σ = matchingCost x y (Equiv.refl (Fin n)) ↔
      σ = Equiv.refl (Fin n) := by
  constructor
  · intro he
    by_contra hn
    exact (ne_of_gt (strictly_monotone_transport_lt_of_ne x y hx hy σ hn)) he
  · intro he
    subst σ
    rfl

/-- Direct formulation of the strict result in the original coordinate sum. -/
theorem strictly_monotone_squared_transport_unique {n : ℕ} (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    (∀ σ : Equiv.Perm (Fin n),
      (∑ k : Fin n, (y k - x k)^2) ≤ ∑ k : Fin n, (y (σ k) - x k)^2) ∧
    (∀ σ : Equiv.Perm (Fin n),
      (∑ k : Fin n, (y (σ k) - x k)^2) = (∑ k : Fin n, (y k - x k)^2) ↔
        σ = Equiv.refl (Fin n)) := by
  refine ⟨fun σ => monotone_fin_cost_le_permutation x y hx.monotone hy.monotone σ, ?_⟩
  intro σ
  simpa only [matchingCost_eq_sum, Equiv.refl_apply] using
    strictly_monotone_transport_eq_iff x y hx hy σ

end HertlingStrictMonotoneTransportEquality

#print axioms HertlingStrictMonotoneTransportEquality.matchingCost_eq_sum
#print axioms HertlingStrictMonotoneTransportEquality.nonidentity_perm_has_strict_inversion
#print axioms HertlingStrictMonotoneTransportEquality.matching_swap_cost_difference
#print axioms HertlingStrictMonotoneTransportEquality.strict_inversion_swap_lt
#print axioms HertlingStrictMonotoneTransportEquality.matchingCost_identity_le
#print axioms HertlingStrictMonotoneTransportEquality.strictly_monotone_transport_lt_of_ne
#print axioms HertlingStrictMonotoneTransportEquality.strictly_monotone_transport_eq_iff
#print axioms HertlingStrictMonotoneTransportEquality.strictly_monotone_squared_transport_unique
