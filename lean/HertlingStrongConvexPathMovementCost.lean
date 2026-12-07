import HertlingStrongConvexPairMovementCost

/-!
# Cumulative movement cost along actual maximal endpoint-pair paths

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

An annotated path records the actual two occurrences and the original
maximal slack of each step. Forgetting the annotations gives an
`EndpointPairSteps` path. The annotations are chosen independently of the
function and strong-convexity modulus. All comparisons use the existing
single-step movement-cost theorems. No termination hypothesis, new
perturbation rule, spectral realization or novelty claim is used.
-/

namespace HertlingStrongConvexPathMovementCost

open HertlingOptimalPairSpread
open HertlingEndpointPairTermination
open HertlingStrongConvexPairMovementCost

/-- A witness of the existing step, recording its actual movement size.
The identical prefix, middle and suffix locate two distinct occurrences,
even when the two original values agree. -/
def EndpointMovementWitness (a b : ℝ) (xs ys : List ℝ) (t : ℝ) : Prop :=
  ∃ (pre mid post : List ℝ) (x y u v : ℝ),
    xs = twoOccurrences pre mid post x y ∧
    ys = twoOccurrences pre mid post u v ∧
    (a < x ∧ x < b) ∧ (a < y ∧ y < b) ∧
    t = pairSlack a b x y ∧ 0 ≤ t ∧
    ((x ≤ y ∧ u = x - t ∧ v = y + t) ∨
     (y ≤ x ∧ u = x + t ∧ v = y - t))

/-- Extract one annotation from the already established single-step
witness theorem, without choosing a different movement size. -/
theorem endpoint_pair_step_has_movement_witness (a b : ℝ)
    (xs ys : List ℝ) (hs : EndpointPairStep a b xs ys) :
    ∃ t : ℝ, EndpointMovementWitness a b xs ys t := by
  obtain ⟨pre, mid, post, x, y, u, v, t, hxs, hys, hx, hy, he, ht,
    hmoves, _, _⟩ := endpoint_pair_step_movement_cost a b xs ys hs
  exact ⟨t, pre, mid, post, x, y, u, v, hxs, hys, hx, hy, he, ht, hmoves⟩

/-- Forgetting the annotation recovers exactly the original step. -/
theorem movement_witness_is_step (a b : ℝ) {xs ys : List ℝ} {t : ℝ}
    (hw : EndpointMovementWitness a b xs ys t) : EndpointPairStep a b xs ys := by
  obtain ⟨pre, mid, post, x, y, u, v, hxs, hys, hx, hy, he, _, hmoves⟩ := hw
  subst t
  exact ⟨pre, mid, post, x, y, u, v, hxs, hys, hx, hy, hmoves⟩

/-- The bounds apply to the particular recorded witness, not merely
some witness with a possibly different slack. Reuse the two existing
occurrence-specific movement-cost theorems. -/
theorem movement_witness_cost (a b : ℝ) {xs ys : List ℝ} {t : ℝ}
    (hw : EndpointMovementWitness a b xs ys t) :
    0 ≤ t ∧
    2 * t^2 ≤ (ys.map (fun z : ℝ => z^2)).sum -
      (xs.map (fun z : ℝ => z^2)).sum ∧
    (∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
      ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2) →
      m * t^2 ≤ (ys.map f).sum - (xs.map f).sum) := by
  obtain ⟨pre, mid, post, x, y, u, v, hxs, hys, hx, hy, he, ht, hmoves⟩ := hw
  subst xs
  subst ys
  subst t
  refine ⟨ht, two_occurrences_square_gain_ge_movement_cost a b x y u v
    pre mid post hx hy hmoves, ?_⟩
  intro f m hm hf
  exact two_occurrences_strongConvex_movement_cost a b x y u v
    pre mid post hx hy hmoves f m hm hf

/-- An annotated refinement of the existing path relation. Each head
slack is tied to the actual step between consecutive lists, not just to
an abstract sequence of real numbers. -/
inductive EndpointMovementTrace (a b : ℝ) : List ℝ → List ℝ → List ℝ → Prop where
  | done (xs : List ℝ) : EndpointMovementTrace a b [] xs xs
  | more {t : ℝ} {ts : List ℝ} {xs ys zs : List ℝ}
      (hw : EndpointMovementWitness a b xs ys t)
      (ht : EndpointMovementTrace a b ts ys zs) :
      EndpointMovementTrace a b (t :: ts) xs zs

/-- Annotate an arbitrary actual finite path, including zero steps.
The extracted list has precisely one movement size per original step. -/
theorem endpoint_pair_steps_has_movement_trace (a b : ℝ)
    {k : ℕ} {xs ys : List ℝ} (hp : EndpointPairSteps a b k xs ys) :
    ∃ ts : List ℝ, ts.length = k ∧ EndpointMovementTrace a b ts xs ys := by
  induction hp with
  | done xs => exact ⟨[], rfl, EndpointMovementTrace.done xs⟩
  | @more k xs ys zs hs ht ih =>
    obtain ⟨t, hw⟩ := endpoint_pair_step_has_movement_witness a b xs ys hs
    obtain ⟨ts, hlen, htrace⟩ := ih
    refine ⟨t :: ts, ?_, EndpointMovementTrace.more hw htrace⟩
    change ts.length + 1 = k + 1
    rw [hlen]

/-- Erasing the movement annotations yields an existing actual path,
with the number of steps determined by the length of the annotations. -/
theorem endpoint_movement_trace_is_path (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys) :
    EndpointPairSteps a b ts.length xs ys := by
  induction htrace with
  | done xs => exact EndpointPairSteps.done xs
  | @more t ts xs ys zs hw ht ih =>
    exact EndpointPairSteps.more (movement_witness_is_step a b hw) ih

/-- All movements are nonnegative, and their squared costs telescope
along the very same annotated path. The estimates hold simultaneously
for all admissible functions and moduli. The empty trace has zero cost. -/
theorem endpoint_movement_trace_cost (a b : ℝ)
    {ts xs ys : List ℝ} (htrace : EndpointMovementTrace a b ts xs ys) :
    (∀ t ∈ ts, 0 ≤ t) ∧
    2 * (ts.map (fun t : ℝ => t^2)).sum ≤
      (ys.map (fun z : ℝ => z^2)).sum - (xs.map (fun z : ℝ => z^2)).sum ∧
    (∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
      ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2) →
      m * (ts.map (fun t : ℝ => t^2)).sum ≤
        (ys.map f).sum - (xs.map f).sum) := by
  induction htrace with
  | done xs =>
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp
    · intro f m hm hf
      simp
  | @more t ts xs ys zs hw ht ih =>
    obtain ⟨ht0, hsq, hfun⟩ := movement_witness_cost a b hw
    obtain ⟨hts0, hsq', hfun'⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr]
        exact ht0
      · exact hts0 r hr
    · simp only [List.map_cons, List.sum_cons, mul_add]
      calc
        2 * t^2 + 2 * (ts.map (fun r : ℝ => r^2)).sum ≤
            ((ys.map (fun z : ℝ => z^2)).sum - (xs.map (fun z : ℝ => z^2)).sum) +
            ((zs.map (fun z : ℝ => z^2)).sum - (ys.map (fun z : ℝ => z^2)).sum) :=
          add_le_add hsq hsq'
        _ = _ := by ring
    · intro f m hm hf
      simp only [List.map_cons, List.sum_cons, mul_add]
      calc
        m * t^2 + m * (ts.map (fun r : ℝ => r^2)).sum ≤
            ((ys.map f).sum - (xs.map f).sum) +
            ((zs.map f).sum - (ys.map f).sum) :=
          add_le_add (hfun f m hm hf) (hfun' f m hm hf)
        _ = _ := by ring

/-- Main result for an existing actual path, not necessarily terminal.
One witness trace records all actual slacks, independently of `f` and `m`.
In particular the cumulative strongly convex function-sum gain is at
least `m` times the sum of the squared actual movement sizes. -/
theorem endpoint_pair_steps_strongConvex_movement_cost (a b : ℝ)
    {k : ℕ} {xs ys : List ℝ} (hp : EndpointPairSteps a b k xs ys) :
    ∃ ts : List ℝ, ts.length = k ∧ EndpointMovementTrace a b ts xs ys ∧
      (∀ t ∈ ts, 0 ≤ t) ∧
      2 * (ts.map (fun t : ℝ => t^2)).sum ≤
        (ys.map (fun z : ℝ => z^2)).sum - (xs.map (fun z : ℝ => z^2)).sum ∧
      (∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
        ConvexOn ℝ (Set.Icc a b) (fun z : ℝ => f z - m * z^2 / 2) →
        m * (ts.map (fun t : ℝ => t^2)).sum ≤
          (ys.map f).sum - (xs.map f).sum) := by
  obtain ⟨ts, hlen, htrace⟩ := endpoint_pair_steps_has_movement_trace a b hp
  exact ⟨ts, hlen, htrace, endpoint_movement_trace_cost a b htrace⟩

end HertlingStrongConvexPathMovementCost

#print axioms HertlingStrongConvexPathMovementCost.endpoint_pair_step_has_movement_witness
#print axioms HertlingStrongConvexPathMovementCost.movement_witness_is_step
#print axioms HertlingStrongConvexPathMovementCost.movement_witness_cost
#print axioms HertlingStrongConvexPathMovementCost.endpoint_pair_steps_has_movement_trace
#print axioms HertlingStrongConvexPathMovementCost.endpoint_movement_trace_is_path
#print axioms HertlingStrongConvexPathMovementCost.endpoint_movement_trace_cost
#print axioms HertlingStrongConvexPathMovementCost.endpoint_pair_steps_strongConvex_movement_cost
