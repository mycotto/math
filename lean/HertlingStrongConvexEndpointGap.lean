import HertlingConvexEndpointPath

/-!
# Strong convexity gains along actual maximal endpoint-pair steps

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

We retain the actual `EndpointPairStep` and `EndpointPairSteps` relations,
including distinct occurrences with equal values. Applying the established
convex-sum monotonicity to `f - m * x^2 / 2` yields a quantitative gain
in terms of the actual (unnormalized) sum of squares. No new perturbation
or variance definition is introduced. Only finite-list results are claimed.
-/

namespace HertlingStrongConvexEndpointGap

open HertlingEndpointPairTermination
open HertlingEndpointPairConvexMonotonicity
open HertlingConvexEndpointPath
open HertlingTwoGroupExtremizerRigidity (interiorCount)

/-- Exact decomposition of a quadratically shifted function's list sum.
This includes the empty list and retains all multiplicities. -/
theorem quadratic_shift_sum (f : ℝ → ℝ) (m : ℝ) (xs : List ℝ) :
    (xs.map (fun x : ℝ => f x - m * x^2 / 2)).sum =
      (xs.map f).sum - (m / 2) * (xs.map (fun x : ℝ => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- Algebraic transfer from the shifted-function sum to the quantitative
function-sum gain. This is just the exact list-sum identity above. -/
private theorem gap_of_quadratic_shift_sum_le (f : ℝ → ℝ) (m : ℝ)
    (xs ys : List ℝ)
    (hg : (xs.map (fun x : ℝ => f x - m * x^2 / 2)).sum ≤
      (ys.map (fun x : ℝ => f x - m * x^2 / 2)).sum) :
    (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
        (xs.map (fun x : ℝ => x^2)).sum) ≤
      (ys.map f).sum - (xs.map f).sum := by
  calc
    (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
        (xs.map (fun x : ℝ => x^2)).sum) ≤
        (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
          (xs.map (fun x : ℝ => x^2)).sum) +
        ((ys.map (fun x : ℝ => f x - m * x^2 / 2)).sum -
          (xs.map (fun x : ℝ => f x - m * x^2 / 2)).sum) :=
      le_add_of_nonneg_right (sub_nonneg.mpr hg)
    _ = (ys.map f).sum - (xs.map f).sum := by
      rw [quadratic_shift_sum f m ys, quadratic_shift_sum f m xs]
      ring

/-- A single actual maximal outward step: the increase in the sum of
an `m`-strongly convex function is at least `m / 2` times the actual
square-sum increase. The transfer inequality itself does not need the
sign of `m`; we retain the usual nonnegative modulus in the statement. -/
theorem endpoint_pair_step_strongConvex_gap (a b : ℝ) (f : ℝ → ℝ)
    (m : ℝ) (hm : 0 ≤ m) (xs ys : List ℝ)
    (hs : EndpointPairStep a b xs ys)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2)) :
    (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
        (xs.map (fun x : ℝ => x^2)).sum) ≤
      (ys.map f).sum - (xs.map f).sum := by
  exact gap_of_quadratic_shift_sum_le f m xs ys
    (endpoint_pair_step_convex_sum_le a b (fun x : ℝ => f x - m * x^2 / 2)
      xs ys hs hf)

/-- With positive modulus the original strict square-sum gain makes the
function-sum gain strictly positive. No inequality between the original
two selected values is assumed. -/
theorem endpoint_pair_step_strongConvex_sum_lt (a b : ℝ) (f : ℝ → ℝ)
    (m : ℝ) (hm : 0 < m) (xs ys : List ℝ)
    (hs : EndpointPairStep a b xs ys)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2)) :
    (xs.map f).sum < (ys.map f).sum := by
  obtain ⟨_, _, _, hsq, _⟩ := endpoint_pair_step_properties a b xs ys hs hxs
  have hpos : 0 < (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
      (xs.map (fun x : ℝ => x^2)).sum) :=
    mul_pos (div_pos hm (by norm_num)) (sub_pos.mpr hsq)
  exact sub_pos.mp (hpos.trans_le
    (endpoint_pair_step_strongConvex_gap a b f m hm.le xs ys hs hf))

/-- The same quantitative inequality holds along any actual finite path,
including a zero-step path. The established path monotonicity provides the
whole telescoping comparison without a new path definition. -/
theorem endpoint_pair_steps_strongConvex_gap (a b : ℝ) (f : ℝ → ℝ)
    (m : ℝ) (hm : 0 ≤ m) {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys)
    (hf : ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2)) :
    (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
        (xs.map (fun x : ℝ => x^2)).sum) ≤
      (ys.map f).sum - (xs.map f).sum := by
  exact gap_of_quadratic_shift_sum_le f m xs ys
    (endpoint_pair_steps_convex_sum_le a b (fun x : ℝ => f x - m * x^2 / 2)
      hp hf)

/-- Reuse the established termination path. The same terminal list and
path, independently of the function and modulus, satisfy the quantitative
inequality for every admissible pair `(f,m)`. -/
theorem strongConvex_endpoint_path (a b : ℝ) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    ∃ k : ℕ, ∃ ys : List ℝ,
      EndpointPairSteps a b k xs ys ∧
      k ≤ interiorCount a b xs ∧
      interiorCount a b ys ≤ 1 ∧
      (¬ ∃ zs : List ℝ, EndpointPairStep a b ys zs) ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ x ∈ ys, a ≤ x ∧ x ≤ b) ∧
      (∀ (f : ℝ → ℝ) (m : ℝ), 0 ≤ m →
        ConvexOn ℝ (Set.Icc a b) (fun x : ℝ => f x - m * x^2 / 2) →
        (m / 2) * ((ys.map (fun x : ℝ => x^2)).sum -
          (xs.map (fun x : ℝ => x^2)).sum) ≤
          (ys.map f).sum - (xs.map f).sum) := by
  obtain ⟨k, ys, hp, hk, hc, hstop, hlen, hsum, hys, _⟩ :=
    endpoint_pair_termination a b xs hxs
  refine ⟨k, ys, hp, hk, hc, hstop, hlen, hsum, hys, ?_⟩
  intro f m hm hf
  exact endpoint_pair_steps_strongConvex_gap a b f m hm hp hf

end HertlingStrongConvexEndpointGap

#print axioms HertlingStrongConvexEndpointGap.quadratic_shift_sum
#print axioms HertlingStrongConvexEndpointGap.endpoint_pair_step_strongConvex_gap
#print axioms HertlingStrongConvexEndpointGap.endpoint_pair_step_strongConvex_sum_lt
#print axioms HertlingStrongConvexEndpointGap.endpoint_pair_steps_strongConvex_gap
#print axioms HertlingStrongConvexEndpointGap.strongConvex_endpoint_path
