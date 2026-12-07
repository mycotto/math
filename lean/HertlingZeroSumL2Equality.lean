import HertlingEndpointPathL2Coupling

/-!
# Equality in the sharp zero-sum coordinate L2 bound

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

This is an equality classification for the original same-position
coordinate inequality, not a new proof of the path estimate. Counts
refer to actual list occurrences, with multiplicity. No permutation,
nonempty-list assumption or spectral realization claim is made.
The signed-part masses in the imported file are private, so we use
explicit mapped positive and negative parts for the equality argument.
-/

namespace HertlingZeroSumL2Equality

open HertlingEndpointPathCoordinateCoupling
open HertlingEndpointPathL2Coupling

noncomputable section

/-- Count strictly positive occurrences (zero is not counted). -/
def positiveCount (ds : List ℝ) : ℕ :=
  (ds.filter (fun z : ℝ => decide (0 < z))).length

/-- Count strictly negative occurrences (including repeated values). -/
def negativeCount (ds : List ℝ) : ℕ :=
  (ds.filter (fun z : ℝ => decide (z < 0))).length

private theorem positiveCount_cons (x : ℝ) (xs : List ℝ) :
    positiveCount (x :: xs) = positiveCount xs + (if 0 < x then 1 else 0) := by
  by_cases h : 0 < x <;> simp [positiveCount, List.filter_cons, h]

private theorem negativeCount_cons (x : ℝ) (xs : List ℝ) :
    negativeCount (x :: xs) = negativeCount xs + (if x < 0 then 1 else 0) := by
  by_cases h : x < 0 <;> simp [negativeCount, List.filter_cons, h]

/-- Simultaneous elementary facts for a nonnegative finite list. The
head-tail cross term is the obstruction to equality when both contain
positive mass. The empty list is part of the induction. -/
private theorem nonnegative_square_spec (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ xs.sum ∧
    (xs.sum = 0 ↔ positiveCount xs = 0) ∧
    (xs.map (fun x : ℝ => x^2)).sum ≤ xs.sum^2 ∧
    ((xs.map (fun x : ℝ => x^2)).sum = xs.sum^2 ↔ positiveCount xs ≤ 1) := by
  induction xs with
  | nil => simp [positiveCount]
  | cons x xs ih =>
    have hx : 0 ≤ x := hxs x (by simp)
    have htail : ∀ y ∈ xs, 0 ≤ y := fun y hy => hxs y (by simp [hy])
    obtain ⟨hsn, hzero, hbound, heq⟩ := ih htail
    by_cases hxp : 0 < x
    · have hc : positiveCount (x :: xs) = positiveCount xs + 1 := by
        rw [positiveCount_cons, if_pos hxp]
      simp only [List.map_cons, List.sum_cons, hc]
      refine ⟨add_nonneg hx hsn, ?_, ?_, ?_⟩
      · constructor
        · intro h
          linarith only [h, hxp, hsn]
        · intro h
          omega
      · nlinarith only [hbound, mul_nonneg hx hsn]
      · constructor
        · intro h
          have hprod : x * xs.sum = 0 := by
            nlinarith only [h, hbound, mul_nonneg hx hsn]
          have hs0 : xs.sum = 0 := (mul_eq_zero.mp hprod).resolve_left hxp.ne'
          have hc0 := hzero.mp hs0
          omega
        · intro h
          have hc0 : positiveCount xs = 0 := by omega
          have hs0 := hzero.mpr hc0
          have hq := heq.mpr (by omega)
          rw [hq, hs0]
          ring
    · have hx0 : x = 0 := le_antisymm (le_of_not_gt hxp) hx
      subst x
      simpa [positiveCount, List.filter_cons] using
        (And.intro hsn (And.intro hzero (And.intro hbound heq)))

/-- Equality in sum-of-squares ≤ square-of-sum for a nonnegative list
holds exactly when there is at most one positive occurrence. -/
theorem nonnegative_list_square_sum_eq_sum_sq_iff (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map (fun x : ℝ => x^2)).sum = xs.sum^2 ↔ positiveCount xs ≤ 1 :=
  (nonnegative_square_spec xs hxs).2.2.2

private def posPart (ds : List ℝ) : List ℝ :=
  ds.map (fun z : ℝ => max z 0)

private def negPart (ds : List ℝ) : List ℝ :=
  ds.map (fun z : ℝ => max (-z) 0)

private theorem posPart_cons (z : ℝ) (ds : List ℝ) :
    posPart (z :: ds) = max z 0 :: posPart ds := rfl

private theorem negPart_cons (z : ℝ) (ds : List ℝ) :
    negPart (z :: ds) = max (-z) 0 :: negPart ds := rfl

private theorem signed_parts_nonnegative (ds : List ℝ) :
    (∀ x ∈ posPart ds, 0 ≤ x) ∧ (∀ x ∈ negPart ds, 0 ≤ x) := by
  constructor
  · intro x hx
    change x ∈ ds.map (fun z : ℝ => max z 0) at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact le_max_right z 0
  · intro x hx
    change x ∈ ds.map (fun z : ℝ => max (-z) 0) at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact le_max_right (-z) 0

/-- Exact decomposition of the signed, absolute and square sums,
including identification of the sign counts with positive occurrences
of the corresponding mapped lists. -/
private theorem signed_parts_identities (ds : List ℝ) :
    ds.sum = (posPart ds).sum - (negPart ds).sum ∧
    (ds.map (fun z : ℝ => |z|)).sum = (posPart ds).sum + (negPart ds).sum ∧
    (ds.map (fun z : ℝ => z^2)).sum =
      ((posPart ds).map (fun z : ℝ => z^2)).sum +
      ((negPart ds).map (fun z : ℝ => z^2)).sum ∧
    positiveCount (posPart ds) = positiveCount ds ∧
    positiveCount (negPart ds) = negativeCount ds := by
  induction ds with
  | nil => simp [posPart, negPart, positiveCount, negativeCount]
  | cons z ds ih =>
    obtain ⟨hs, ha, hq, hp, hn⟩ := ih
    simp only [posPart_cons, negPart_cons, List.map_cons, List.sum_cons,
      positiveCount_cons, negativeCount_cons]
    by_cases hz : 0 ≤ z
    · have hnz : -z ≤ 0 := by linarith only [hz]
      simp only [max_eq_left hz, max_eq_right hnz, abs_of_nonneg hz]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · linarith only [hs]
      · linarith only [ha]
      · nlinarith only [hq]
      · rw [hp]
      · simp [hn, not_lt_of_ge hz]
    · have hzlt : z < 0 := lt_of_not_ge hz
      have hzle : z ≤ 0 := hzlt.le
      have hnz : 0 ≤ -z := by linarith only [hzlt]
      simp only [max_eq_right hzle, max_eq_left hnz, abs_of_nonpos hzle]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · linarith only [hs]
      · linarith only [ha]
      · nlinarith only [hq]
      · simp [hp, not_lt_of_ge hzle]
      · simp [hn, hzlt, neg_pos.mpr hzlt]

/-- The exact equality case in the existing zero-sum list inequality.
Both signs can occur at most once; zero entries are unrestricted. -/
theorem list_zero_sum_square_eq_half_abs_sum_sq_iff (ds : List ℝ)
    (hzero : ds.sum = 0) :
    ((ds.map (fun z : ℝ => z^2)).sum =
      ((ds.map (fun z : ℝ => |z|)).sum)^2 / 2) ↔
      positiveCount ds ≤ 1 ∧ negativeCount ds ≤ 1 := by
  obtain ⟨hs, ha, hq, hpc, hnc⟩ := signed_parts_identities ds
  obtain ⟨hpnonneg, hnnonneg⟩ := signed_parts_nonnegative ds
  obtain ⟨_, _, hple, hpiff⟩ := nonnegative_square_spec (posPart ds) hpnonneg
  obtain ⟨_, _, hnle, hniff⟩ := nonnegative_square_spec (negPart ds) hnnonneg
  have hmass : (posPart ds).sum = (negPart ds).sum := by
    linarith only [hs, hzero]
  have hcost : (posPart ds).sum^2 + (negPart ds).sum^2 =
      ((ds.map (fun z : ℝ => |z|)).sum)^2 / 2 := by
    rw [ha, hmass]
    ring
  constructor
  · intro he
    have hparts : ((posPart ds).map (fun z : ℝ => z^2)).sum +
        ((negPart ds).map (fun z : ℝ => z^2)).sum =
        (posPart ds).sum^2 + (negPart ds).sum^2 := by
      linarith only [he, hq, hcost]
    have hpeq : ((posPart ds).map (fun z : ℝ => z^2)).sum = (posPart ds).sum^2 := by
      linarith only [hparts, hple, hnle]
    have hneq : ((negPart ds).map (fun z : ℝ => z^2)).sum = (negPart ds).sum^2 := by
      linarith only [hparts, hple, hnle]
    constructor
    · rw [← hpc]
      exact hpiff.mp hpeq
    · rw [← hnc]
      exact hniff.mp hneq
  · rintro ⟨hp, hn⟩
    have hp' := hpiff.mpr (by simpa only [hpc] using hp)
    have hn' := hniff.mpr (by simpa only [hnc] using hn)
    rw [hq, hp', hn', hcost]

/-- Map the actual difference list without changing its positions. The
corresponding helper of the imported module is private. -/
private theorem map_zipWith_sub (f : ℝ → ℝ) (xs ys : List ℝ) :
    (List.zipWith (fun x y : ℝ => y - x) xs ys).map f =
      List.zipWith (fun x y : ℝ => f (y - x)) xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, ih ys]

/-- Equality for the original same-position distances, with equal length
and equal total sum. Counts are of the actual signed zipWith differences.
Identical and empty lists are included. -/
theorem coordinateL2Sq_eq_half_coordinateL1_sq_iff (xs ys : List ℝ)
    (hlen : xs.length = ys.length) (hsum : xs.sum = ys.sum) :
    coordinateL2Sq xs ys = (coordinateL1 xs ys)^2 / 2 ↔
      positiveCount (List.zipWith (fun x y : ℝ => y - x) xs ys) ≤ 1 ∧
      negativeCount (List.zipWith (fun x y : ℝ => y - x) xs ys) ≤ 1 := by
  have hz : (List.zipWith (fun x y : ℝ => y - x) xs ys).sum = 0 := by
    rw [zipWith_sub_sum xs ys hlen, hsum, sub_self]
  simpa only [coordinateL2Sq, coordinateL1, map_zipWith_sub] using
    list_zero_sum_square_eq_half_abs_sum_sq_iff _ hz

/-- A nonzero two-coordinate sharp witness: [t,t] is moved to [0,2t].
The real lists have equal length and total, and the signed differences
are [-t,t]. In particular, the coefficient 1/2 is attained at positive
squared distance, not just on the zero list. -/
theorem coordinate_two_point_sharp (t : ℝ) (ht : 0 < t) :
    ([t, t] : List ℝ).length = ([0, 2*t] : List ℝ).length ∧
    ([t, t] : List ℝ).sum = ([0, 2*t] : List ℝ).sum ∧
    coordinateL1 [t, t] [0, 2*t] = 2*t ∧
    coordinateL2Sq [t, t] [0, 2*t] = 2*t^2 ∧
    coordinateL2Sq [t, t] [0, 2*t] = (coordinateL1 [t, t] [0, 2*t])^2 / 2 ∧
    0 < coordinateL2Sq [t, t] [0, 2*t] := by
  have hd : 2*t - t = t := by ring
  have hL1 : coordinateL1 [t, t] [0, 2*t] = 2*t := by
    simp [coordinateL1, hd, abs_of_nonneg ht.le] <;> ring
  have hL2 : coordinateL2Sq [t, t] [0, 2*t] = 2*t^2 := by
    simp [coordinateL2Sq, hd] <;> ring
  refine ⟨by simp, by simp <;> ring, hL1, hL2, ?_, ?_⟩
  · rw [hL2, hL1]
    ring
  · rw [hL2]
    positivity

end

end HertlingZeroSumL2Equality

#print axioms HertlingZeroSumL2Equality.nonnegative_list_square_sum_eq_sum_sq_iff
#print axioms HertlingZeroSumL2Equality.list_zero_sum_square_eq_half_abs_sum_sq_iff
#print axioms HertlingZeroSumL2Equality.coordinateL2Sq_eq_half_coordinateL1_sq_iff
#print axioms HertlingZeroSumL2Equality.coordinate_two_point_sharp
