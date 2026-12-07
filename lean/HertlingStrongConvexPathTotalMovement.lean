import HertlingStrongConvexPathMovementCost

/-!
# Total movement cost along actual endpoint-pair paths

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

Use the original movement trace and its cumulative squared-cost estimate.
A finite-list Cauchy–Schwarz inequality bounds the square of the sum of
its actual slacks, including the empty trace. No termination hypothesis,
new perturbation relation, or spectral realization claim is used.
-/

namespace HertlingStrongConvexPathTotalMovement

open HertlingEndpointPairTermination
open HertlingStrongConvexPathMovementCost

/-- Nonnegativity of the expanded sum of squared distances from `r`.
This elementary list induction also covers the empty list. -/
private theorem centered_square_sum_nonneg (ts : List ℝ) (r : ℝ) :
    0 ≤ (ts.length : ℝ) * r^2 - 2 * r * ts.sum +
      (ts.map (fun t : ℝ => t^2)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.length_cons, Nat.cast_succ, Nat.cast_add, Nat.cast_one,
      List.sum_cons, List.map_cons]
    nlinarith only [ih, sq_nonneg (r - t)]

/-- Cauchy–Schwarz for a real list and the list of ones. The induction
uses the sum of squared distances from the new head; no division by
length, nonemptiness, or sign restriction on the entries is needed. -/
theorem list_sum_sq_le_length_mul_sum_sq (ts : List ℝ) :
    ts.sum^2 ≤ (ts.length : ℝ) * (ts.map (fun t : ℝ => t^2)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h := centered_square_sum_nonneg ts t
    simp only [List.length_cons, Nat.cast_succ, Nat.cast_add, Nat.cast_one,
      List.sum_cons, List.map_cons]
    nlinarith only [ih, h]

/-- The total movement inequality for the particular recorded trace.
The trace (hence each actual slack) is unchanged. -/
theorem endpoint_movement_trace_strongConvex_total_movement (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys)
    (f : ℝ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2)) :
    m * ts.sum^2 ≤ (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum) := by
  have hcs := list_sum_sq_le_length_mul_sum_sq ts
  have hcost := (endpoint_movement_trace_cost a b htrace).2.2 f m hm hf
  have hlen : 0 ≤ (ts.length : ℝ) := by positivity
  calc
    m * ts.sum^2 ≤ m * ((ts.length : ℝ) * (ts.map (fun t : ℝ => t^2)).sum) :=
      mul_le_mul_of_nonneg_left hcs hm
    _ = (ts.length : ℝ) * (m * (ts.map (fun t : ℝ => t^2)).sum) := by ring
    _ ≤ (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum) :=
      mul_le_mul_of_nonneg_left hcost hlen

/-- An empty actual trace changes neither the list nor any function sum.
The main inequality needs no separate positive-length assumption. -/
theorem empty_movement_trace_eq (a b : ℝ) {xs ys : List ℝ}
    (htrace : EndpointMovementTrace a b [] xs ys) : ys = xs := by
  cases htrace
  rfl

/-- Recover the bound for an original path, with a single actual witness
list chosen independently of the function and modulus. No terminal
condition is imposed, and the zero-step case is included. -/
theorem endpoint_pair_steps_strongConvex_total_movement (a b : ℝ)
    {k : ℕ} {xs ys : List ℝ} (hp : EndpointPairSteps a b k xs ys) :
    ∃ ts : List ℝ, ts.length = k ∧ EndpointMovementTrace a b ts xs ys ∧
      (∀ t ∈ ts, 0 ≤ t) ∧
      (∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
        ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2) →
        m * ts.sum^2 ≤ (ts.length : ℝ) * ((ys.map f).sum - (xs.map f).sum)) := by
  obtain ⟨ts, hlen, htrace⟩ := endpoint_pair_steps_has_movement_trace a b hp
  refine ⟨ts, hlen, htrace, (endpoint_movement_trace_cost a b htrace).1, ?_⟩
  intro f m hm hf
  exact endpoint_movement_trace_strongConvex_total_movement a b htrace f m hm hf

end HertlingStrongConvexPathTotalMovement

#print axioms HertlingStrongConvexPathTotalMovement.list_sum_sq_le_length_mul_sum_sq
#print axioms HertlingStrongConvexPathTotalMovement.endpoint_movement_trace_strongConvex_total_movement
#print axioms HertlingStrongConvexPathTotalMovement.empty_movement_trace_eq
#print axioms HertlingStrongConvexPathTotalMovement.endpoint_pair_steps_strongConvex_total_movement
