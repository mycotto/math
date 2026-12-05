import GoebelMidpointIteration

/-!
# Fejér descent for the Goebel midpoint iteration

Target Lean: 4.33.1
Target Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

Place this file alongside GoebelMidpointIteration.lean on the Lean module
search path. The existing midpointMap is imported, not redefined.
The metric nonexpansiveness assumption is stated directly.
Completeness is not needed for these finite inequalities.

Static source review only; not compiled in the delivery environment.
The commands below request the kernel's axiom reports upon compilation.
-/

open Function
open scoped BigOperators

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact midpoint energy identity, without any assumption on `T` or `p`. -/
theorem midpointMap_energy_identity (T : E → E) (x p : E) :
    dist (midpointMap T x) p ^ 2 + dist (T x) x ^ 2 / 4 =
      (dist x p ^ 2 + dist (T x) p ^ 2) / 2 := by
  have hmid : midpointMap T x - p =
      (1 / 2 : ℝ) • ((T x - p) + (x - p)) := by
    unfold midpointMap
    module
  have hdiff : (T x - p) - (x - p) = T x - x := by
    abel
  have hpar := parallelogram_law_with_norm ℝ (T x - p) (x - p)
  rw [hdiff] at hpar
  simp only [dist_eq_norm]
  rw [hmid, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  nlinarith only [hpar]

/-- One midpoint step decreases the squared distance to every fixed point,
by at least one quarter of the squared residual. -/
theorem midpointMap_fejer (T : E → E)
    (hT : ∀ a b : E, dist (T a) (T b) ≤ dist a b)
    (p : E) (hp : T p = p) (x : E) :
    dist (midpointMap T x) p ^ 2 + dist (T x) x ^ 2 / 4 ≤
      dist x p ^ 2 := by
  have h := hT x p
  rw [hp] at h
  have h0 : 0 ≤ dist (T x) p := dist_nonneg
  have hsq : dist (T x) p ^ 2 ≤ dist x p ^ 2 := by
    simpa only [pow_two] using (mul_le_mul h h h0 (h0.trans h))
  rw [midpointMap_energy_identity T x p]
  linarith only [hsq]

/-- Finite telescoping inequality, retaining the terminal energy.
The sum includes residuals at iterates 0 through N-1, including N=0. -/
theorem midpoint_residual_sq_sum_add_dist (T : E → E)
    (hT : ∀ a b : E, dist (T a) (T b) ≤ dist a b)
    (p : E) (hp : T p = p) (x : E) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      dist (T ((midpointMap T)^[n] x)) ((midpointMap T)^[n] x) ^ 2) +
      4 * dist ((midpointMap T)^[N] x) p ^ 2 ≤ 4 * dist x p ^ 2 := by
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  change (∑ n ∈ Finset.range N, dist (T (u n)) (u n) ^ 2) +
    4 * dist (u N) p ^ 2 ≤ 4 * dist x p ^ 2
  have hsucc (n : ℕ) : u (n + 1) = midpointMap T (u n) := by
    exact Function.iterate_succ_apply' (midpointMap T) n x
  have hstep (n : ℕ) :
      dist (T (u n)) (u n) ^ 2 + 4 * dist (u (n + 1)) p ^ 2 ≤
        4 * dist (u n) p ^ 2 := by
    rw [hsucc n]
    have hf := midpointMap_fejer T hT p hp (u n)
    linarith only [hf]
  induction N with
  | zero => simp [u]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ k ∈ Finset.range n, dist (T (u k)) (u k) ^ 2) +
          dist (T (u n)) (u n) ^ 2 + 4 * dist (u (n + 1)) p ^ 2 =
        (∑ k ∈ Finset.range n, dist (T (u k)) (u k) ^ 2) +
          (dist (T (u n)) (u n) ^ 2 + 4 * dist (u (n + 1)) p ^ 2) := by ring
      _ ≤ (∑ k ∈ Finset.range n, dist (T (u k)) (u k) ^ 2) +
          4 * dist (u n) p ^ 2 := add_le_add_right (hstep n) _
      _ ≤ 4 * dist x p ^ 2 := ih

/-- Requested uniform bound for any finite number of midpoint residuals. -/
theorem midpoint_residual_sq_sum (T : E → E)
    (hT : ∀ a b : E, dist (T a) (T b) ≤ dist a b)
    (p : E) (hp : T p = p) (x : E) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      dist (T ((midpointMap T)^[n] x)) ((midpointMap T)^[n] x) ^ 2) ≤
      4 * dist x p ^ 2 := by
  have hf := midpoint_residual_sq_sum_add_dist T hT p hp x N
  have h0 : 0 ≤ 4 * dist ((midpointMap T)^[N] x) p ^ 2 := by positivity
  exact (le_add_of_nonneg_right h0).trans hf

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.midpointMap_energy_identity
#print axioms GoebelMidpointIteration.midpointMap_fejer
#print axioms GoebelMidpointIteration.midpoint_residual_sq_sum_add_dist
#print axioms GoebelMidpointIteration.midpoint_residual_sq_sum
