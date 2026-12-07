import HertlingEndpointPathCoordinateCoupling

/-!
# Squared same-position coordinate distance along actual endpoint paths

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

The zero-sum difference list is decomposed into its positive and negative
parts. Their masses coincide, and the sum of squared differences is at
most half the square of their combined mass. This is applied to the
original coordinateL1 bound and the very same EndpointMovementTrace.
No permutation matching, alternative path, termination, or spectral
realization assumption is used. Empty lists and empty traces are included.
-/

namespace HertlingEndpointPathL2Coupling

open HertlingOptimalPairSpread
open HertlingStrongConvexPathMovementCost
open HertlingStrongConvexPathTotalMovement
open HertlingEndpointPathCoordinateCoupling

/-- Squared Euclidean distance in the original coordinate order.
The comparison theorems below establish equal lengths before using it. -/
noncomputable def coordinateL2Sq (xs ys : List ℝ) : ℝ :=
  (List.zipWith (fun x y : ℝ => (y - x)^2) xs ys).sum

private noncomputable def positiveMass (ds : List ℝ) : ℝ :=
  (ds.map (fun z : ℝ => max z 0)).sum

private noncomputable def negativeMass (ds : List ℝ) : ℝ :=
  (ds.map (fun z : ℝ => max (-z) 0)).sum

/-- Positive and negative masses are nonnegative; their difference
is the signed sum and their sum is the absolute sum. The squared sum
is at most the sum of the two squared masses. -/
private theorem signed_mass_estimates (ds : List ℝ) :
    0 ≤ positiveMass ds ∧ 0 ≤ negativeMass ds ∧
    ds.sum = positiveMass ds - negativeMass ds ∧
    (ds.map (fun z : ℝ => |z|)).sum = positiveMass ds + negativeMass ds ∧
    (ds.map (fun z : ℝ => z^2)).sum ≤ positiveMass ds ^ 2 + negativeMass ds ^ 2 := by
  induction ds with
  | nil => simp [positiveMass, negativeMass]
  | cons z ds ih =>
    obtain ⟨hp, hn, hsum, habs, hsq⟩ := ih
    have hP : positiveMass (z :: ds) = max z 0 + positiveMass ds := by
      simp only [positiveMass, List.map_cons, List.sum_cons]
    have hN : negativeMass (z :: ds) = max (-z) 0 + negativeMass ds := by
      simp only [negativeMass, List.map_cons, List.sum_cons]
    rw [hP, hN]
    simp only [List.map_cons, List.sum_cons]
    by_cases hz : 0 ≤ z
    · have hzneg : -z ≤ 0 := by linarith only [hz]
      simp only [max_eq_left hz, max_eq_right hzneg, abs_of_nonneg hz, zero_add]
      refine ⟨add_nonneg hz hp, hn, ?_, ?_, ?_⟩
      · linarith only [hsum]
      · linarith only [habs]
      · nlinarith only [hsq, mul_nonneg hz hp]
    · have hzle : z ≤ 0 := (lt_of_not_ge hz).le
      have hnz : 0 ≤ -z := by linarith only [hzle]
      simp only [max_eq_right hzle, max_eq_left hnz, abs_of_nonpos hzle, zero_add]
      refine ⟨hp, add_nonneg hnz hn, ?_, ?_, ?_⟩
      · linarith only [hsum]
      · linarith only [habs]
      · nlinarith only [hsq, mul_nonneg hnz hn]

/-- Sharp factor 1/2 for a zero-sum real list. There is no length or
nonemptiness requirement, and the real entries may repeat. -/
theorem list_zero_sum_square_le_half_abs_sum_sq (ds : List ℝ)
    (hzero : ds.sum = 0) :
    (ds.map (fun z : ℝ => z^2)).sum ≤
      ((ds.map (fun z : ℝ => |z|)).sum)^2 / 2 := by
  obtain ⟨_, _, hsum, habs, hsq⟩ := signed_mass_estimates ds
  have hmass : positiveMass ds = negativeMass ds := by
    linarith only [hsum, hzero]
  calc
    (ds.map (fun z : ℝ => z^2)).sum ≤ positiveMass ds ^ 2 + negativeMass ds ^ 2 := hsq
    _ = ((ds.map (fun z : ℝ => |z|)).sum)^2 / 2 := by
      rw [habs, hmass]
      ring

/-- The actual zipped signed differences sum to the difference of the
original sums; equal lengths rule out truncating an unmatched entry. -/
theorem zipWith_sub_sum (xs ys : List ℝ) (hlen : xs.length = ys.length) :
    (List.zipWith (fun x y : ℝ => y - x) xs ys).sum = ys.sum - xs.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have htail : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [ih ys htail]
      ring

/-- Mapping the difference list acts on exactly the original zipped
positions. This is a list identity, not a matching or rearrangement. -/
private theorem map_zipWith_diff (h : ℝ → ℝ) (xs ys : List ℝ) :
    (List.zipWith (fun x y : ℝ => y - x) xs ys).map h =
      List.zipWith (fun x y : ℝ => h (y - x)) xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.map_cons, ih ys]

/-- Same-length, same-total coordinate lists obey the zero-sum bound. -/
theorem coordinateL2Sq_le_half_coordinateL1_sq (xs ys : List ℝ)
    (hlen : xs.length = ys.length) (hsum : xs.sum = ys.sum) :
    coordinateL2Sq xs ys ≤ (coordinateL1 xs ys)^2 / 2 := by
  have hz : (List.zipWith (fun x y : ℝ => y - x) xs ys).sum = 0 := by
    rw [zipWith_sub_sum xs ys hlen, hsum, sub_self]
  have h := list_zero_sum_square_le_half_abs_sum_sq _ hz
  simpa only [coordinateL2Sq, coordinateL1, map_zipWith_diff] using h

/-- Sum conservation follows from the actual two recorded occurrences;
it does not require that the untouched entries lie in the interval. -/
theorem movement_witness_preserves_sum (a b : ℝ)
    {xs ys : List ℝ} {t : ℝ} (hw : EndpointMovementWitness a b xs ys t) :
    xs.sum = ys.sum := by
  obtain ⟨pre, mid, post, x, y, u, v, hxs, hys, _, _, _, _, hmoves⟩ := hw
  have hpair : u + v = x + y := by
    rcases hmoves with ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩
    · rw [hu, hv]
      ring
    · rw [hu, hv]
      ring
  rw [hxs, hys]
  simp only [twoOccurrences, List.sum_append, List.sum_cons]
  linarith only [hpair]

/-- The same original annotated path preserves the total sum. -/
theorem endpoint_movement_trace_preserves_sum (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys) :
    xs.sum = ys.sum := by
  induction htrace with
  | done xs => rfl
  | @more t ts xs ys zs hw ht ih =>
    exact (movement_witness_preserves_sum a b hw).trans ih

/-- Reuse the original coordinateL1 path bound, not a new path or an
optimal permutation. Both lengths and sums of the actual lists agree. -/
theorem endpoint_movement_trace_l2_coupling (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys) :
    xs.length = ys.length ∧ xs.sum = ys.sum ∧
    coordinateL2Sq xs ys ≤ 2 * ts.sum^2 := by
  obtain ⟨hlen, hL1⟩ := endpoint_movement_trace_coordinate_coupling a b htrace
  have hsum := endpoint_movement_trace_preserves_sum a b htrace
  have hsq : (coordinateL1 xs ys)^2 ≤ (2 * ts.sum)^2 :=
    pow_le_pow_left₀ (coordinateL1_nonneg xs ys) hL1 2
  refine ⟨hlen, hsum, ?_⟩
  calc
    coordinateL2Sq xs ys ≤ (coordinateL1 xs ys)^2 / 2 :=
      coordinateL2Sq_le_half_coordinateL1_sq xs ys hlen hsum
    _ ≤ (2 * ts.sum)^2 / 2 := div_le_div_of_nonneg_right hsq (by norm_num)
    _ = 2 * ts.sum^2 := by ring

/-- Strong-convexity gain controls the squared Euclidean coordinate
distance with coefficient 2 times the actual number of steps. This
undivided inequality includes zero modulus and the empty path. -/
theorem endpoint_movement_trace_strongConvex_l2_stability (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2)) :
    m * coordinateL2Sq xs ys ≤
      2 * (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum) := by
  have hL2 := (endpoint_movement_trace_l2_coupling a b htrace).2.2
  have hcost := endpoint_movement_trace_strongConvex_total_movement a b htrace f m hm hf
  calc
    m * coordinateL2Sq xs ys ≤ m * (2 * ts.sum^2) :=
      mul_le_mul_of_nonneg_left hL2 hm
    _ = 2 * (m * ts.sum^2) := by ring
    _ ≤ 2 * ((ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum)) :=
      mul_le_mul_of_nonneg_left hcost (by norm_num)
    _ = _ := by ring

end HertlingEndpointPathL2Coupling

#print axioms HertlingEndpointPathL2Coupling.list_zero_sum_square_le_half_abs_sum_sq
#print axioms HertlingEndpointPathL2Coupling.zipWith_sub_sum
#print axioms HertlingEndpointPathL2Coupling.coordinateL2Sq_le_half_coordinateL1_sq
#print axioms HertlingEndpointPathL2Coupling.movement_witness_preserves_sum
#print axioms HertlingEndpointPathL2Coupling.endpoint_movement_trace_preserves_sum
#print axioms HertlingEndpointPathL2Coupling.endpoint_movement_trace_l2_coupling
#print axioms HertlingEndpointPathL2Coupling.endpoint_movement_trace_strongConvex_l2_stability
