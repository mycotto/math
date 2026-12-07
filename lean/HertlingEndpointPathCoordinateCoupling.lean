import HertlingEndpointPathObservableStability

/-!
# Same-position coordinate coupling along actual endpoint movement paths

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

The distance below uses `List.zipWith` on the given lists in their actual
order. Every movement witness changes precisely the two displayed
occurrences, keeping the common prefix, middle and suffix. The exact
one-step distance and equal lengths are proved on these occurrences.
The triangle inequality is only used on equal-length lists, so no
unmatched coordinate is discarded. The original annotated trace and its
strong-convexity total-movement bound are reused, including zero steps.
No permutation, new path or spectral realization is asserted.
-/

namespace HertlingEndpointPathCoordinateCoupling

open HertlingOptimalPairSpread
open HertlingStrongConvexPathMovementCost
open HertlingStrongConvexPathTotalMovement
open HertlingEndpointPathObservableStability (occurrence_displacements_eq_slack)

/-- The sum of absolute differences at corresponding positions.
It is used as a coordinate distance on lists of the same length. -/
noncomputable def coordinateL1 (xs ys : List ℝ) : ℝ :=
  (List.zipWith (fun x y : ℝ => |y - x|) xs ys).sum

/-- The defining recursion for the same-position distance. -/
theorem coordinateL1_cons (x y : ℝ) (xs ys : List ℝ) :
    coordinateL1 (x :: xs) (y :: ys) = |y - x| + coordinateL1 xs ys := by
  simp only [coordinateL1, List.zipWith_cons_cons, List.sum_cons]

/-- The distance is nonnegative, without any length assumption. -/
theorem coordinateL1_nonneg (xs ys : List ℝ) : 0 ≤ coordinateL1 xs ys := by
  induction xs generalizing ys with
  | nil => simp [coordinateL1]
  | cons x xs ih =>
    cases ys with
    | nil => simp [coordinateL1]
    | cons y ys =>
      rw [coordinateL1_cons]
      exact add_nonneg (abs_nonneg _) (ih ys)

/-- The identical list has zero coordinate distance. -/
theorem coordinateL1_self (xs : List ℝ) : coordinateL1 xs xs = 0 := by
  induction xs with
  | nil => simp [coordinateL1]
  | cons x xs ih =>
    simp only [coordinateL1_cons, sub_self, abs_zero, zero_add, ih]

/-- A common prefix contributes zero and does not change the pairing
of the remaining coordinates. -/
theorem coordinateL1_common_prefix (pre xs ys : List ℝ) :
    coordinateL1 (pre ++ xs) (pre ++ ys) = coordinateL1 xs ys := by
  induction pre with
  | nil => simp
  | cons z pre ih =>
    simp only [List.cons_append, coordinateL1_cons, sub_self, abs_zero, zero_add, ih]

/-- The triangle inequality for three lists of the same length.
Both length equalities are essential to use the same intermediate
coordinate in the two distances. -/
theorem coordinateL1_triangle (xs ys zs : List ℝ)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    coordinateL1 xs zs ≤ coordinateL1 xs ys + coordinateL1 ys zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil =>
      cases zs with
      | nil => simp [coordinateL1]
      | cons z zs => simp at hyz
    | cons y ys => simp at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      cases zs with
      | nil => simp at hyz
      | cons z zs =>
        have hxy' : xs.length = ys.length := by
          simp only [List.length_cons] at hxy
          omega
        have hyz' : ys.length = zs.length := by
          simp only [List.length_cons] at hyz
          omega
        have hhead : |z - x| ≤ |y - x| + |z - y| := by
          rw [show z - x = (y - x) + (z - y) by ring]
          exact abs_add_le _ _
        have htail := ih ys zs hxy' hyz'
        simp only [coordinateL1_cons]
        linarith only [hhead, htail]

/-- The two actual occurrences, and only those occurrences, contribute
to the coordinate distance; the common surrounding lists contribute zero. -/
theorem coordinateL1_two_occurrences (pre mid post : List ℝ) (x y u v : ℝ) :
    coordinateL1 (twoOccurrences pre mid post x y)
      (twoOccurrences pre mid post u v) = |u - x| + |v - y| := by
  simp only [twoOccurrences, coordinateL1_common_prefix, coordinateL1_cons,
    coordinateL1_self, add_zero]

/-- The recorded single step preserves length and moves exactly two
positions by the recorded slack. This uses the particular witness,
including both orders and repeated original values. -/
theorem movement_witness_coordinateL1 (a b : ℝ)
    {xs ys : List ℝ} {t : ℝ} (hw : EndpointMovementWitness a b xs ys t) :
    xs.length = ys.length ∧ coordinateL1 xs ys = 2 * t := by
  obtain ⟨pre, mid, post, x, y, u, v, hxs, hys, _, _, _, ht, hmoves⟩ := hw
  obtain ⟨hu, hv⟩ := occurrence_displacements_eq_slack x y u v t ht hmoves
  constructor
  · rw [hxs, hys]
    simp [twoOccurrences]
  · rw [hxs, hys, coordinateL1_two_occurrences, hu, hv]
    ring

/-- The actual initial and final lists are equal in length, and their
same-position distance is bounded by twice the sum of the recorded
movement sizes. No terminal-list or nonempty-path assumption is used. -/
theorem endpoint_movement_trace_coordinate_coupling (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys) :
    xs.length = ys.length ∧ coordinateL1 xs ys ≤ 2 * ts.sum := by
  induction htrace with
  | done xs =>
    refine ⟨rfl, ?_⟩
    simp [coordinateL1_self]
  | @more t ts xs ys zs hw ht ih =>
    obtain ⟨hlen, hstep⟩ := movement_witness_coordinateL1 a b hw
    obtain ⟨hlen', htail⟩ := ih
    refine ⟨hlen.trans hlen', ?_⟩
    calc
      coordinateL1 xs zs ≤ coordinateL1 xs ys + coordinateL1 ys zs :=
        coordinateL1_triangle xs ys zs hlen hlen'
      _ ≤ 2 * t + 2 * ts.sum := add_le_add hstep.le htail
      _ = 2 * (t :: ts).sum := by rw [List.sum_cons]; ring

/-- Strong-convexity energy controls the square of the actual
same-position distance. In particular, there is no division by the
modulus or by the number of steps, and the empty path is included. -/
theorem endpoint_movement_trace_strongConvex_coordinate_stability (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2)) :
    m * (coordinateL1 xs ys)^2 ≤
      4 * (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum) := by
  have hbound := (endpoint_movement_trace_coordinate_coupling a b htrace).2
  have hsq : (coordinateL1 xs ys)^2 ≤ (2 * ts.sum)^2 :=
    pow_le_pow_left₀ (coordinateL1_nonneg xs ys) hbound 2
  have hcost := endpoint_movement_trace_strongConvex_total_movement a b htrace f m hm hf
  calc
    m * (coordinateL1 xs ys)^2 ≤ m * (2 * ts.sum)^2 :=
      mul_le_mul_of_nonneg_left hsq hm
    _ = 4 * (m * ts.sum^2) := by ring
    _ ≤ 4 * ((ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum)) :=
      mul_le_mul_of_nonneg_left hcost (by norm_num)
    _ = _ := by ring

end HertlingEndpointPathCoordinateCoupling

#print axioms HertlingEndpointPathCoordinateCoupling.coordinateL1_triangle
#print axioms HertlingEndpointPathCoordinateCoupling.coordinateL1_two_occurrences
#print axioms HertlingEndpointPathCoordinateCoupling.movement_witness_coordinateL1
#print axioms HertlingEndpointPathCoordinateCoupling.endpoint_movement_trace_coordinate_coupling
#print axioms HertlingEndpointPathCoordinateCoupling.endpoint_movement_trace_strongConvex_coordinate_stability
