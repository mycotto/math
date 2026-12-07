import HertlingConvexDifferenceUncrossing
import HertlingStrictMonotoneTransportEquality

/-!
# Sorted matching for arbitrary convex difference costs

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The actual convex Monge inequality from HertlingConvexDifferenceUncrossing
is used at each inversion swap of occurrence positions. The termination
measure is a natural-number rank weight, independent of the real values
and the convex function. No strict convexity or strict ordering is needed.
The list cost and sorted list are the existing upstream definitions.
-/

namespace HertlingConvexSortedDifferenceMatching

open HertlingConvexDifferenceUncrossing
open HertlingMonotoneSquaredTransport (sortedCoordinates sortedCoordinates_perm
  sortedCoordinates_sorted sortedCoordinates_eq_of_perm)
open HertlingStrictMonotoneTransportEquality (nonidentity_perm_has_strict_inversion)
open scoped BigOperators

/-- Cost of the actual bijective matching of finite occurrence positions. -/
noncomputable def finConvexDifferenceCost {n : ℕ} (φ : ℝ → ℝ)
    (f g : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, φ (g (σ k) - f k)

/-- Isolate two distinct occurrence positions in a finite sum. -/
private theorem sum_split_two {n : ℕ} {M : Type*} [AddCommMonoid M]
    (c : Fin n → M) {i j : Fin n} (hij : i ≠ j) :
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

/-- The same remainder is present before and after an actual swap of
assignments at positions i and j. Works for both real costs and Nat ranks. -/
private theorem swap_sum_decomposition {n : ℕ} {M : Type*} [AddCommMonoid M]
    (c : Fin n → Fin n → M) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    ∃ r : M,
      (∑ k : Fin n, c k (σ k)) = r + c j (σ j) + c i (σ i) ∧
      (∑ k : Fin n, c k (((Equiv.swap i j).trans σ) k)) =
        r + c j (σ i) + c i (σ j) := by
  let s := ((Finset.univ : Finset (Fin n)).erase i).erase j
  refine ⟨∑ k ∈ s, c k (σ k), sum_split_two (fun k => c k (σ k)) hij, ?_⟩
  have hrest :
      (∑ k ∈ s, c k (((Equiv.swap i j).trans σ) k)) =
        ∑ k ∈ s, c k (σ k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j := hk
    have hj := Finset.mem_erase.mp hk'
    have hi := Finset.mem_erase.mp hj.2
    simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi.1 hj.1]
  calc
    (∑ k : Fin n, c k (((Equiv.swap i j).trans σ) k)) =
        (∑ k ∈ s, c k (((Equiv.swap i j).trans σ) k)) +
          c j (((Equiv.swap i j).trans σ) j) +
          c i (((Equiv.swap i j).trans σ) i) :=
      sum_split_two (fun k => c k (((Equiv.swap i j).trans σ) k)) hij
    _ = _ := by
      rw [hrest]
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- One inversion swap cannot increase any actual convex difference
cost when the two reference tuples are nondecreasing. Ties are allowed. -/
theorem fin_inversion_swap_cost_le {n : ℕ} (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) (hinv : σ j < σ i) :
    finConvexDifferenceCost φ x y ((Equiv.swap i j).trans σ) ≤
      finConvexDifferenceCost φ x y σ := by
  obtain ⟨r, hbefore, hafter⟩ :=
    swap_sum_decomposition (fun k l => φ (y l - x k)) σ hij.ne
  have hpair := convex_difference_uncrossing φ hφ
    (x i) (x j) (y (σ j)) (y (σ i)) (hx hij.le) (hy hinv.le)
  unfold finConvexDifferenceCost
  rw [hafter, hbefore]
  linarith only [hpair]

/-- A purely combinatorial Nat-valued weight. Removing any strict
inversion decreases it, even when the convex cost stays constant. -/
def permutationRankWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ k : Fin n, (n - k.val) * (σ k).val

private theorem nat_crossed_rank_lt (a b c d : ℕ) (hab : a < b) (hcd : c < d) :
    a * d + b * c < a * c + b * d := by
  let u : ℕ := b - a
  let v : ℕ := d - c
  have hb : b = a + u := by dsimp [u]; omega
  have hd : d = c + v := by dsimp [v]; omega
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have huv : 0 < u * v := Nat.mul_pos hu hv
  calc
    a * d + b * c < a * d + b * c + u * v := by omega
    _ = a * c + b * d := by rw [hb, hd]; ring

/-- Every permitted swap decreases the natural-number rank weight. -/
theorem inversion_swap_rank_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) (hinv : σ j < σ i) :
    permutationRankWeight ((Equiv.swap i j).trans σ) < permutationRankWeight σ := by
  obtain ⟨r, hbefore, hafter⟩ := swap_sum_decomposition
    (fun (k l : Fin n) => (n - k.val) * l.val) σ hij.ne
  have hval : i.val < j.val := hij
  have hjn : j.val < n := j.isLt
  have hw : n - j.val < n - i.val := by omega
  have hv : (σ j).val < (σ i).val := hinv
  have hp := nat_crossed_rank_lt (n - j.val) (n - i.val)
    (σ j).val (σ i).val hw hv
  unfold permutationRankWeight
  rw [hafter, hbefore]
  omega

/-- An actual finite chain of precisely k position transpositions,
each eliminating a strict inversion of the current permutation. -/
inductive InversionSwapChain {n : ℕ} :
    ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop where
  | done (σ : Equiv.Perm (Fin n)) : InversionSwapChain 0 σ σ
  | more {k : ℕ} {σ τ : Equiv.Perm (Fin n)} (i j : Fin n)
      (hij : i < j) (hinv : σ j < σ i)
      (ht : InversionSwapChain k ((Equiv.swap i j).trans σ) τ) :
      InversionSwapChain (k + 1) σ τ

/-- Every finite chain consumes at least one rank unit per swap. -/
theorem inversion_swap_chain_rank_bound {n : ℕ} {k : ℕ}
    {σ τ : Equiv.Perm (Fin n)} (hp : InversionSwapChain k σ τ) :
    permutationRankWeight τ + k ≤ permutationRankWeight σ := by
  induction hp with
  | done σ => simp
  | @more k σ τ i j hij hinv ht ih =>
    have hd := inversion_swap_rank_lt σ hij hinv
    omega

private theorem inversion_swap_chain_aux {n : ℕ} (r : ℕ) :
    ∀ σ : Equiv.Perm (Fin n), permutationRankWeight σ ≤ r →
      ∃ k : ℕ, InversionSwapChain k σ (Equiv.refl (Fin n)) := by
  induction r with
  | zero =>
    intro σ hr
    have he : σ = Equiv.refl (Fin n) := by
      by_contra hn
      obtain ⟨i, j, hij, hinv⟩ := nonidentity_perm_has_strict_inversion σ hn
      have hd := inversion_swap_rank_lt σ hij hinv
      omega
    subst σ
    exact ⟨0, InversionSwapChain.done _⟩
  | succ r ih =>
    intro σ hr
    by_cases he : σ = Equiv.refl (Fin n)
    · subst σ
      exact ⟨0, InversionSwapChain.done _⟩
    · obtain ⟨i, j, hij, hinv⟩ := nonidentity_perm_has_strict_inversion σ he
      have hd := inversion_swap_rank_lt σ hij hinv
      have hsmall : permutationRankWeight ((Equiv.swap i j).trans σ) ≤ r := by omega
      obtain ⟨k, ht⟩ := ih ((Equiv.swap i j).trans σ) hsmall
      exact ⟨k + 1, InversionSwapChain.more i j hij hinv ht⟩

/-- A terminating exchange chain exists for every actual permutation.
Its choice does not depend on x, y, or the convex function. -/
theorem inversion_swap_chain_to_identity {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ k : ℕ, InversionSwapChain k σ (Equiv.refl (Fin n)) ∧
      k ≤ permutationRankWeight σ := by
  obtain ⟨k, ht⟩ := inversion_swap_chain_aux (permutationRankWeight σ) σ le_rfl
  have hb := inversion_swap_chain_rank_bound ht
  exact ⟨k, ht, by omega⟩

/-- All convex difference costs are nonincreasing along the SAME chain. -/
theorem inversion_swap_chain_cost_le {n : ℕ} (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) {k : ℕ}
    {σ τ : Equiv.Perm (Fin n)} (hp : InversionSwapChain k σ τ) :
    finConvexDifferenceCost φ x y τ ≤ finConvexDifferenceCost φ x y σ := by
  induction hp with
  | done σ => exact le_rfl
  | @more k σ τ i j hij hinv ht ih =>
    exact ih.trans (fin_inversion_swap_cost_le φ hφ x y hx hy σ hij hinv)

/-- Global optimality of the identity matching of nondecreasing tuples. -/
theorem monotone_fin_convex_cost_le_permutation {n : ℕ} (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, φ (y i - x i)) ≤ ∑ i : Fin n, φ (y (σ i) - x i) := by
  obtain ⟨k, ht, _⟩ := inversion_swap_chain_to_identity σ
  simpa only [finConvexDifferenceCost, Equiv.refl_apply] using
    inversion_swap_chain_cost_le φ hφ x y hx hy ht

/-- Sort both actual tuples, using the existing Mathlib sorting
permutations. Reindexing the original paired sum does not change it. -/
theorem sorted_fin_convex_cost_le {n : ℕ} (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (x y : Fin n → ℝ) :
    (∑ i : Fin n, φ ((y ∘ Tuple.sort y) i - (x ∘ Tuple.sort x) i)) ≤
      ∑ i : Fin n, φ (y i - x i) := by
  let σ : Equiv.Perm (Fin n) := (Tuple.sort x).trans (Tuple.sort y).symm
  have hmatch (i : Fin n) :
      (y ∘ Tuple.sort y) (σ i) = y (Tuple.sort x i) := by
    simp [σ]
  calc
    (∑ i : Fin n, φ ((y ∘ Tuple.sort y) i - (x ∘ Tuple.sort x) i)) ≤
        ∑ i : Fin n, φ ((y ∘ Tuple.sort y) (σ i) - (x ∘ Tuple.sort x) i) :=
      monotone_fin_convex_cost_le_permutation φ hφ _ _
        (Tuple.monotone_sort x) (Tuple.monotone_sort y) σ
    _ = ∑ i : Fin n, φ (y (Tuple.sort x i) - x (Tuple.sort x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hmatch]
      rfl
    _ = _ := Equiv.sum_comp (Tuple.sort x) (fun i : Fin n => φ (y i - x i))

/-- Bridge the actual upstream zipped list cost to the finite sum. -/
theorem convexDifferenceCost_ofFn {n : ℕ} (φ : ℝ → ℝ) (x y : Fin n → ℝ) :
    convexDifferenceCost φ (List.ofFn x) (List.ofFn y) =
      ∑ i : Fin n, φ (y i - x i) := by
  induction n with
  | zero => simp [convexDifferenceCost, List.ofFn_zero]
  | succ n ih =>
    calc
      convexDifferenceCost φ (List.ofFn x) (List.ofFn y) =
          φ (y 0 - x 0) + convexDifferenceCost φ
            (List.ofFn (fun i : Fin n => x i.succ))
            (List.ofFn (fun i : Fin n => y i.succ)) := by
        simp only [List.ofFn_succ, convexDifferenceCost, List.zipWith_cons_cons, List.sum_cons]
      _ = _ := by rw [ih, Fin.sum_univ_succ]

/-- Representation compatibility only: use the already defined list sort. -/
private theorem sortedCoordinates_ofFn' {n : ℕ} (x : Fin n → ℝ) :
    sortedCoordinates (List.ofFn x) = List.ofFn (x ∘ Tuple.sort x) := by
  apply List.Perm.eq_of_sortedLE (sortedCoordinates_sorted _)
    (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort x))
  exact (sortedCoordinates_perm _).trans ((Tuple.sort x).ofFn_comp_perm x).symm

/-- For every two equal-length lists, their sorted same-order convex
matching costs no more than the original position matching. -/
theorem sorted_convex_difference_cost_le (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (xs ys : List ℝ)
    (hlen : xs.length = ys.length) :
    convexDifferenceCost φ (sortedCoordinates xs) (sortedCoordinates ys) ≤
      convexDifferenceCost φ xs ys := by
  let x : Fin xs.length → ℝ := xs.get
  let y : Fin xs.length → ℝ := fun i => ys.get (Fin.cast hlen i)
  have hx : List.ofFn x = xs := List.ofFn_get xs
  have hy : List.ofFn y = ys := by
    calc
      List.ofFn y = List.ofFn ys.get := (List.ofFn_congr hlen.symm ys.get).symm
      _ = ys := List.ofFn_get ys
  have hxsort : sortedCoordinates xs = List.ofFn (x ∘ Tuple.sort x) :=
    (congrArg sortedCoordinates hx).symm.trans (sortedCoordinates_ofFn' x)
  have hysort : sortedCoordinates ys = List.ofFn (y ∘ Tuple.sort y) :=
    (congrArg sortedCoordinates hy).symm.trans (sortedCoordinates_ofFn' y)
  calc
    convexDifferenceCost φ (sortedCoordinates xs) (sortedCoordinates ys) =
        convexDifferenceCost φ (List.ofFn (x ∘ Tuple.sort x))
          (List.ofFn (y ∘ Tuple.sort y)) := by rw [hxsort, hysort]
    _ ≤ convexDifferenceCost φ (List.ofFn x) (List.ofFn y) := by
      rw [convexDifferenceCost_ofFn, convexDifferenceCost_ofFn]
      exact sorted_fin_convex_cost_le φ hφ x y
    _ = _ := by rw [hx, hy]

/-- The precise attained global minimum over all permutations of the two
actual lists. Equal length excludes truncation by zipWith throughout. -/
theorem convex_sorted_difference_matching_isLeast (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (xs ys : List ℝ)
    (hlen : xs.length = ys.length) :
    IsLeast {c : ℝ | ∃ us vs : List ℝ, us.Perm xs ∧ vs.Perm ys ∧
      c = convexDifferenceCost φ us vs}
      (convexDifferenceCost φ (sortedCoordinates xs) (sortedCoordinates ys)) := by
  constructor
  · exact ⟨sortedCoordinates xs, sortedCoordinates ys, sortedCoordinates_perm xs,
      sortedCoordinates_perm ys, rfl⟩
  · intro c hc
    obtain ⟨us, vs, hu, hv, rfl⟩ := hc
    have hlen' := hu.length_eq.trans (hlen.trans hv.length_eq.symm)
    have h := sorted_convex_difference_cost_le φ hφ us vs hlen'
    rw [sortedCoordinates_eq_of_perm hu, sortedCoordinates_eq_of_perm hv] at h
    exact h

end HertlingConvexSortedDifferenceMatching

#print axioms HertlingConvexSortedDifferenceMatching.fin_inversion_swap_cost_le
#print axioms HertlingConvexSortedDifferenceMatching.inversion_swap_rank_lt
#print axioms HertlingConvexSortedDifferenceMatching.inversion_swap_chain_rank_bound
#print axioms HertlingConvexSortedDifferenceMatching.inversion_swap_chain_to_identity
#print axioms HertlingConvexSortedDifferenceMatching.inversion_swap_chain_cost_le
#print axioms HertlingConvexSortedDifferenceMatching.monotone_fin_convex_cost_le_permutation
#print axioms HertlingConvexSortedDifferenceMatching.sorted_fin_convex_cost_le
#print axioms HertlingConvexSortedDifferenceMatching.convexDifferenceCost_ofFn
#print axioms HertlingConvexSortedDifferenceMatching.sorted_convex_difference_cost_le
#print axioms HertlingConvexSortedDifferenceMatching.convex_sorted_difference_matching_isLeast
