import HertlingEndpointPathL2Coupling
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange

/-!
# Monotone squared transport for actual finite lists

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The same coordinate cost `coordinateL2Sq` is used throughout. First prove
an exact crossing identity and an exchange of two actual occurrences
with aligned prefixes and middle segments. For the global statement,
use Mathlib's rearrangement inequality for monotone finite tuples;
`List.ofFn` and `Tuple.sort` retain every occurrence, including ties.
The resulting sorted cost inherits the original movement-trace bound.
No spectral realization, novelty, or new endpoint path is asserted.
Finite-sample context: J. L. Ellis, DOI 10.1080/00029890.2026.2708352.
-/

namespace HertlingMonotoneSquaredTransport

open HertlingOptimalPairSpread (twoOccurrences)
open HertlingEndpointPathL2Coupling
open HertlingStrongConvexPathMovementCost (EndpointMovementTrace)
open scoped BigOperators

/-- Crossed cost minus monotone cost. -/
theorem crossing_cost_difference (x₁ x₂ y₁ y₂ : ℝ) :
    ((y₂ - x₁)^2 + (y₁ - x₂)^2) -
      ((y₁ - x₁)^2 + (y₂ - x₂)^2) =
      2 * (x₂ - x₁) * (y₂ - y₁) := by
  ring

/-- Removing a crossing does not increase the cost, also for ties. -/
theorem uncrossing_cost_le (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    (y₁ - x₁)^2 + (y₂ - x₂)^2 ≤ (y₂ - x₁)^2 + (y₁ - x₂)^2 := by
  have h := crossing_cost_difference x₁ x₂ y₁ y₂
  have hp : 0 ≤ 2 * (x₂ - x₁) * (y₂ - y₁) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)
  linarith only [h, hp]

private theorem cost_cons (x y : ℝ) (xs ys : List ℝ) :
    coordinateL2Sq (x :: xs) (y :: ys) = (y - x)^2 + coordinateL2Sq xs ys := by
  simp only [coordinateL2Sq, List.zipWith_cons_cons, List.sum_cons]

/-- Aligned segments can be separated without truncating any coordinate. -/
theorem coordinateL2Sq_append (xs ys us vs : List ℝ)
    (hlen : xs.length = ys.length) :
    coordinateL2Sq (xs ++ us) (ys ++ vs) =
      coordinateL2Sq xs ys + coordinateL2Sq us vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [coordinateL2Sq]
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      simp only [List.cons_append, cost_cons, ih ys ht]
      ring

/-- Two distinguished occurrence positions in each list, with the same
prefix and middle lengths on both sides; their values need not differ. -/
private theorem cost_two_occurrences (xp xm xq yp ym yq : List ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) (hp : xp.length = yp.length)
    (hm : xm.length = ym.length) :
    coordinateL2Sq (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₁ y₂) =
    coordinateL2Sq xp yp + (y₁ - x₁)^2 + coordinateL2Sq xm ym +
      (y₂ - x₂)^2 + coordinateL2Sq xq yq := by
  unfold twoOccurrences
  rw [coordinateL2Sq_append xp yp _ _ hp, cost_cons,
    coordinateL2Sq_append xm ym _ _ hm, cost_cons]
  ring

/-- Exact exchange cost at two arbitrary, genuinely different positions.
All other matched coordinates are unchanged. -/
theorem finite_crossing_exchange (xp xm xq yp ym yq : List ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) (hp : xp.length = yp.length)
    (hm : xm.length = ym.length) :
    coordinateL2Sq (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₂ y₁) -
    coordinateL2Sq (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₁ y₂) =
      2 * (x₂ - x₁) * (y₂ - y₁) := by
  rw [cost_two_occurrences xp xm xq yp ym yq x₁ x₂ y₂ y₁ hp hm,
    cost_two_occurrences xp xm xq yp ym yq x₁ x₂ y₁ y₂ hp hm]
  ring

/-- The finite uncrossing is a permutation of the actual second list. -/
theorem exchange_two_occurrences_perm (pre mid post : List ℝ) (y₁ y₂ : ℝ) :
    (twoOccurrences pre mid post y₂ y₁).Perm
      (twoOccurrences pre mid post y₁ y₂) := by
  unfold twoOccurrences
  apply List.Perm.append_left
  have h₁ : (y₂ :: (mid ++ y₁ :: post)).Perm
      (y₂ :: y₁ :: (mid ++ post)) := List.Perm.cons y₂ List.perm_middle
  have h₂ : (y₂ :: y₁ :: (mid ++ post)).Perm
      (y₁ :: y₂ :: (mid ++ post)) := List.Perm.swap _ _ _
  have h₃ : (y₁ :: y₂ :: (mid ++ post)).Perm
      (y₁ :: (mid ++ y₂ :: post)) := (List.Perm.cons y₁ List.perm_middle).symm
  exact h₁.trans (h₂.trans h₃)

/-- In the actual equal-length lists, the uncrossed matching is no more
expensive and is obtained by exchanging only the two displayed positions. -/
theorem finite_uncrossing (xp xm xq yp ym yq : List ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) (hp : xp.length = yp.length)
    (hm : xm.length = ym.length) (hq : xq.length = yq.length)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    (twoOccurrences xp xm xq x₁ x₂).length =
      (twoOccurrences yp ym yq y₂ y₁).length ∧
    (twoOccurrences yp ym yq y₂ y₁).Perm
      (twoOccurrences yp ym yq y₁ y₂) ∧
    coordinateL2Sq (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₁ y₂) ≤
    coordinateL2Sq (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₂ y₁) := by
  refine ⟨?_, exchange_two_occurrences_perm yp ym yq y₁ y₂, ?_⟩
  · simp only [twoOccurrences, List.length_append, List.length_cons, hp, hm, hq]
  · have hd := finite_crossing_exchange xp xm xq yp ym yq x₁ x₂ y₁ y₂ hp hm
    have hp' : 0 ≤ 2 * (x₂ - x₁) * (y₂ - y₁) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)
    linarith only [hd, hp']

/-! Global monotone matching, using the library rearrangement inequality. -/

/-- Actual zipped list cost agrees with the finite sum of its coordinates. -/
theorem coordinateL2Sq_ofFn {n : ℕ} (f g : Fin n → ℝ) :
    coordinateL2Sq (List.ofFn f) (List.ofFn g) = ∑ i : Fin n, (g i - f i)^2 := by
  induction n with
  | zero => simp [coordinateL2Sq, List.ofFn_zero]
  | succ n ih =>
    calc
      coordinateL2Sq (List.ofFn f) (List.ofFn g) =
          (g 0 - f 0)^2 +
          coordinateL2Sq (List.ofFn (fun i : Fin n => f i.succ))
            (List.ofFn (fun i : Fin n => g i.succ)) := by
        simp only [List.ofFn_succ, cost_cons]
      _ = _ := by
        rw [ih, Fin.sum_univ_succ]

private theorem finite_cost_expansion {n : ℕ} (f g : Fin n → ℝ) :
    (∑ i : Fin n, (g i - f i)^2) =
      (∑ i : Fin n, g i ^ 2) + (∑ i : Fin n, f i ^ 2) -
        2 * (∑ i : Fin n, f i * g i) := by
  calc
    (∑ i : Fin n, (g i - f i)^2) =
        ∑ i : Fin n, (g i ^ 2 + f i ^ 2 - 2 * (f i * g i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The two square marginals are invariant under reindexing. The
rearrangement inequality maximizes the mixed product for monotone tuples. -/
theorem monotone_fin_cost_le_permutation {n : ℕ} (f g : Fin n → ℝ)
    (hf : Monotone f) (hg : Monotone g) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, (g i - f i)^2) ≤ ∑ i : Fin n, (g (σ i) - f i)^2 := by
  have hmul : (∑ i : Fin n, f i * g (σ i)) ≤ ∑ i : Fin n, f i * g i :=
    (hf.monovary hg).sum_mul_comp_perm_le_sum_mul (σ := σ)
  have hgs : (∑ i : Fin n, g (σ i)^2) = ∑ i : Fin n, g i^2 :=
    Equiv.sum_comp σ (fun i : Fin n => g i ^ 2)
  have h₀ := finite_cost_expansion f g
  have h₁ := finite_cost_expansion f (fun i : Fin n => g (σ i))
  linarith only [h₀, h₁, hgs, hmul]

/-- Sorting both tuples separately never increases their original cost. -/
theorem sorted_fin_cost_le {n : ℕ} (f g : Fin n → ℝ) :
    (∑ i : Fin n, ((g ∘ Tuple.sort g) i - (f ∘ Tuple.sort f) i)^2) ≤
      ∑ i : Fin n, (g i - f i)^2 := by
  let σ : Equiv.Perm (Fin n) := (Tuple.sort f).trans (Tuple.sort g).symm
  have hmatch (i : Fin n) :
      (g ∘ Tuple.sort g) (σ i) = g (Tuple.sort f i) := by
    simp [σ, Function.comp_def]
  calc
    (∑ i : Fin n, ((g ∘ Tuple.sort g) i - (f ∘ Tuple.sort f) i)^2) ≤
        ∑ i : Fin n, ((g ∘ Tuple.sort g) (σ i) - (f ∘ Tuple.sort f) i)^2 :=
      monotone_fin_cost_le_permutation _ _ (Tuple.monotone_sort f) (Tuple.monotone_sort g) σ
    _ = ∑ i : Fin n, (g (Tuple.sort f i) - f (Tuple.sort f i))^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hmatch]
      rfl
    _ = _ := Equiv.sum_comp (Tuple.sort f) (fun i : Fin n => (g i - f i)^2)

/-- Use Mathlib's actual insertion-sorted list, retaining all repetitions. -/
noncomputable def sortedCoordinates (xs : List ℝ) : List ℝ :=
  List.insertionSort (fun x y : ℝ => x ≤ y) xs

theorem sortedCoordinates_perm (xs : List ℝ) : (sortedCoordinates xs).Perm xs :=
  List.perm_insertionSort (fun x y : ℝ => x ≤ y) xs

theorem sortedCoordinates_sorted (xs : List ℝ) : (sortedCoordinates xs).SortedLE :=
  (List.pairwise_insertionSort (fun x y : ℝ => x ≤ y) xs).sortedLE

private theorem sortedCoordinates_ofFn {n : ℕ} (f : Fin n → ℝ) :
    sortedCoordinates (List.ofFn f) = List.ofFn (f ∘ Tuple.sort f) := by
  apply List.Perm.eq_of_sortedLE (sortedCoordinates_sorted _)
    (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort f))
  exact (sortedCoordinates_perm _).trans ((Tuple.sort f).ofFn_comp_perm f).symm

/-- The cost of sorted same-order matching is at most the original
cost, for every pair of equal-length real lists. -/
theorem sorted_coordinate_cost_le (xs ys : List ℝ) (hlen : xs.length = ys.length) :
    coordinateL2Sq (sortedCoordinates xs) (sortedCoordinates ys) ≤ coordinateL2Sq xs ys := by
  let f : Fin xs.length → ℝ := xs.get
  let g : Fin xs.length → ℝ := fun i => ys.get (Fin.cast hlen i)
  have hx : List.ofFn f = xs := List.ofFn_get xs
  have hy : List.ofFn g = ys := by
    calc
      List.ofFn g = List.ofFn ys.get := (List.ofFn_congr hlen.symm ys.get).symm
      _ = ys := List.ofFn_get ys
  have hxsort : sortedCoordinates xs = List.ofFn (f ∘ Tuple.sort f) :=
    (congrArg sortedCoordinates hx).symm.trans (sortedCoordinates_ofFn f)
  have hysort : sortedCoordinates ys = List.ofFn (g ∘ Tuple.sort g) :=
    (congrArg sortedCoordinates hy).symm.trans (sortedCoordinates_ofFn g)
  calc
    coordinateL2Sq (sortedCoordinates xs) (sortedCoordinates ys) =
        coordinateL2Sq (List.ofFn (f ∘ Tuple.sort f)) (List.ofFn (g ∘ Tuple.sort g)) := by
      rw [hxsort, hysort]
    _ ≤ coordinateL2Sq (List.ofFn f) (List.ofFn g) := by
      rw [coordinateL2Sq_ofFn, coordinateL2Sq_ofFn]
      exact sorted_fin_cost_le f g
    _ = _ := by rw [hx, hy]

/-- A permutation of a list has exactly the same sorted list. -/
theorem sortedCoordinates_eq_of_perm {xs ys : List ℝ} (h : xs.Perm ys) :
    sortedCoordinates xs = sortedCoordinates ys := by
  apply List.Perm.eq_of_sortedLE (sortedCoordinates_sorted _) (sortedCoordinates_sorted _)
  exact (sortedCoordinates_perm _).trans (h.trans (sortedCoordinates_perm _).symm)

/-- Global minimum over all permutations of both lists. In particular,
this covers every bijective matching of the two occurrence sets. -/
theorem monotone_squared_transport_isLeast (xs ys : List ℝ)
    (hlen : xs.length = ys.length) :
    IsLeast {c : ℝ | ∃ us vs : List ℝ, us.Perm xs ∧ vs.Perm ys ∧
      c = coordinateL2Sq us vs}
      (coordinateL2Sq (sortedCoordinates xs) (sortedCoordinates ys)) := by
  constructor
  · exact ⟨sortedCoordinates xs, sortedCoordinates ys, sortedCoordinates_perm xs,
      sortedCoordinates_perm ys, rfl⟩
  · intro c hc
    obtain ⟨us, vs, hu, hv, rfl⟩ := hc
    have hlen' := hu.length_eq.trans (hlen.trans hv.length_eq.symm)
    have h := sorted_coordinate_cost_le us vs hlen'
    rw [sortedCoordinates_eq_of_perm hu, sortedCoordinates_eq_of_perm hv] at h
    exact h

/-- Keep the original trace; sorting is only a matching at its endpoints. -/
theorem endpoint_movement_trace_sorted_l2_bound (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys) :
    (sortedCoordinates xs).length = (sortedCoordinates ys).length ∧
    coordinateL2Sq (sortedCoordinates xs) (sortedCoordinates ys) ≤ 2 * ts.sum^2 := by
  obtain ⟨hlen, _, hcost⟩ := endpoint_movement_trace_l2_coupling a b htrace
  exact ⟨(sortedCoordinates_perm xs).length_eq.trans
      (hlen.trans (sortedCoordinates_perm ys).length_eq.symm),
    (sorted_coordinate_cost_le xs ys hlen).trans hcost⟩

/-- Transfer the original strong-convexity energy bound to the optimal
sorted matching. No new movement path or nonzero step count is needed. -/
theorem endpoint_movement_trace_strongConvex_sorted_l2_bound (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2)) :
    m * coordinateL2Sq (sortedCoordinates xs) (sortedCoordinates ys) ≤
      2 * (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum) := by
  have hlen := (endpoint_movement_trace_l2_coupling a b htrace).1
  exact (mul_le_mul_of_nonneg_left (sorted_coordinate_cost_le xs ys hlen) hm).trans
    (endpoint_movement_trace_strongConvex_l2_stability a b htrace f m hm hf)

end HertlingMonotoneSquaredTransport

#print axioms HertlingMonotoneSquaredTransport.crossing_cost_difference
#print axioms HertlingMonotoneSquaredTransport.uncrossing_cost_le
#print axioms HertlingMonotoneSquaredTransport.finite_crossing_exchange
#print axioms HertlingMonotoneSquaredTransport.finite_uncrossing
#print axioms HertlingMonotoneSquaredTransport.coordinateL2Sq_ofFn
#print axioms HertlingMonotoneSquaredTransport.monotone_fin_cost_le_permutation
#print axioms HertlingMonotoneSquaredTransport.sorted_coordinate_cost_le
#print axioms HertlingMonotoneSquaredTransport.monotone_squared_transport_isLeast
#print axioms HertlingMonotoneSquaredTransport.endpoint_movement_trace_sorted_l2_bound
#print axioms HertlingMonotoneSquaredTransport.endpoint_movement_trace_strongConvex_sorted_l2_bound
