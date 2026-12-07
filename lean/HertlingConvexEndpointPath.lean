import HertlingEndpointPairConvexMonotonicity

/-!
# Convex sums along finite endpoint-pair paths

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Finite-sample context: J. L. Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, 2026,
DOI: 10.1080/00029890.2026.2708352.

The actual `EndpointPairSteps` relation, its termination theorem, and
both one-step convex-sum inequalities are reused without modification.
The path need not depend on the convex function being evaluated.
These are finite-list statements only; no spectral realization or
novelty claim is made.
-/

namespace HertlingConvexEndpointPath

open HertlingEndpointPairTermination
open HertlingEndpointPairConvexMonotonicity
open HertlingTwoGroupExtremizerRigidity (interiorCount)

/-- Every actual finite path is monotone for the sum of any convex
function on the original interval. In particular this applies to every
prefix or subpath which is itself an `EndpointPairSteps` certificate.
The zero-step case is equality. -/
theorem endpoint_pair_steps_convex_sum_le (a b : ℝ) (f : ℝ → ℝ)
    {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys)
    (hf : ConvexOn ℝ (Set.Icc a b) f) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction hp with
  | done xs => exact le_rfl
  | @more k xs ys zs hs ht ih =>
    exact (endpoint_pair_step_convex_sum_le a b f xs ys hs hf).trans ih

/-- Every nonempty actual path strictly increases the sum of a strictly
convex function. The first step is strict, and the remainder is weakly
monotone by the convexity implied by strict convexity. -/
theorem endpoint_pair_steps_strictConvex_sum_lt (a b : ℝ) (f : ℝ → ℝ)
    {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys) (hk : 0 < k)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) :
    (xs.map f).sum < (ys.map f).sum := by
  cases hp with
  | done xs => omega
  | @more k xs ys zs hs ht =>
    exact (endpoint_pair_step_strictConvex_sum_lt a b f xs ys hs hf).trans_le
      (endpoint_pair_steps_convex_sum_le a b f ht hf.convexOn)

/-- A path of zero length cannot change its list. This also makes the
strict conclusion available whenever the two endpoint lists differ. -/
theorem endpoint_pair_steps_zero_eq (a b : ℝ) {xs ys : List ℝ}
    (hp : EndpointPairSteps a b 0 xs ys) : ys = xs := by
  cases hp
  rfl

/-- If the terminal list has at most one interior entry but the original
list had at least two, the actual path must contain at least one step. -/
theorem terminal_path_pos_of_two_interior (a b : ℝ)
    {k : ℕ} {xs ys : List ℝ}
    (hp : EndpointPairSteps a b k xs ys)
    (hx : 1 < interiorCount a b xs)
    (hy : interiorCount a b ys ≤ 1) : 0 < k := by
  by_contra hn
  have hk : k = 0 := by omega
  subst k
  have he := endpoint_pair_steps_zero_eq a b hp
  rw [he] at hy
  omega

/-- One actual endpointization path, chosen independently of `f`, works
simultaneously for all convex functions. The output is feasible, has the
original length and sum, and has at most one strict interior occurrence.
A nonzero-length path improves every strictly convex sum strictly. -/
theorem convex_endpoint_path (a b : ℝ) (xs : List ℝ)
    (hxs : ∀ z ∈ xs, a ≤ z ∧ z ≤ b) :
    ∃ k : ℕ, ∃ ys : List ℝ,
      EndpointPairSteps a b k xs ys ∧
      k ≤ interiorCount a b xs ∧
      interiorCount a b ys ≤ 1 ∧
      (¬ ∃ zs : List ℝ, EndpointPairStep a b ys zs) ∧
      ys.length = xs.length ∧ ys.sum = xs.sum ∧
      (∀ z ∈ ys, a ≤ z ∧ z ≤ b) ∧
      (∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc a b) f →
        (xs.map f).sum ≤ (ys.map f).sum) ∧
      (∀ f : ℝ → ℝ, StrictConvexOn ℝ (Set.Icc a b) f →
        0 < k → (xs.map f).sum < (ys.map f).sum) ∧
      (1 < interiorCount a b xs → 0 < k) := by
  obtain ⟨k, ys, hp, hk, hc, hstop, hlen, hsum, hys, _⟩ :=
    endpoint_pair_termination a b xs hxs
  refine ⟨k, ys, hp, hk, hc, hstop, hlen, hsum, hys, ?_, ?_, ?_⟩
  · intro f hf
    exact endpoint_pair_steps_convex_sum_le a b f hp hf
  · intro f hf hkpos
    exact endpoint_pair_steps_strictConvex_sum_lt a b f hp hkpos hf
  · intro hx
    exact terminal_path_pos_of_two_interior a b hp hx hc

end HertlingConvexEndpointPath

#print axioms HertlingConvexEndpointPath.endpoint_pair_steps_convex_sum_le
#print axioms HertlingConvexEndpointPath.endpoint_pair_steps_strictConvex_sum_lt
#print axioms HertlingConvexEndpointPath.endpoint_pair_steps_zero_eq
#print axioms HertlingConvexEndpointPath.terminal_path_pos_of_two_interior
#print axioms HertlingConvexEndpointPath.convex_endpoint_path
