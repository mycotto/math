import GoebelMidpointIteration

/-!
# Goebel midpoint iteration: invariance of the limit under iteration

Upstream: mycotto/math, commit a78402ad5008f770c6af0ea9155ed56f13737dc0,
`lean/GoebelMidpointIteration.lean`.
Target: Lean 4.33.1; mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The original midpointMap and its distance identity are imported, not
redefined. Convergence of every orbit to the chosen map R is an input;
no contraction estimate, continuity argument, or convergence proof is repeated.

Status: statically reviewed, not compiled in the present environment.
The commands below request axiom reports when checked in the target toolchain.
-/

open Filter Function
open scoped Topology

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifting an orbit by k leaves its limit unchanged. -/
theorem midpoint_limit_iterate_invariant
    (T R : E → E)
    (hR : ∀ x : E,
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 (R x)))
    (x : E) (k : ℕ) :
    R ((midpointMap T)^[k] x) = R x := by
  have hshift : Tendsto (fun n : ℕ => n + k) atTop atTop :=
    tendsto_add_atTop_nat k
  have htail : Tendsto (fun n : ℕ => (midpointMap T)^[n + k] x)
      atTop (𝓝 (R x)) := (hR x).comp hshift
  have htail' : Tendsto
      (fun n : ℕ => (midpointMap T)^[n] ((midpointMap T)^[k] x))
      atTop (𝓝 (R x)) := by
    simpa only [Function.iterate_add_apply] using htail
  exact tendsto_nhds_unique (hR ((midpointMap T)^[k] x)) htail'

/-- A fixed point of T is a fixed point of every midpoint iterate. -/
theorem midpoint_iterates_of_fixed
    (T : E → E) (p : E) (hp : T p = p) (k : ℕ) :
    (midpointMap T)^[k] p = p := by
  have hm : midpointMap T p = p := by
    apply dist_eq_zero.mp
    rw [midpointMap_dist, hp, dist_self, zero_div]
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hm]

/-- In particular, a limit fixed by T is fixed by every midpoint iterate. -/
theorem midpoint_limit_iterate_fixed
    (T R : E → E) (x : E) (hfixed : T (R x) = R x) (k : ℕ) :
    (midpointMap T)^[k] (R x) = R x :=
  midpoint_iterates_of_fixed T (R x) hfixed k

/-- The chosen limit map is idempotent at x whenever T fixes R x. -/
theorem midpoint_limit_idempotent_at
    (T R : E → E)
    (hR : ∀ x : E,
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 (R x)))
    (x : E) (hfixed : T (R x) = R x) :
    R (R x) = R x := by
  have hconst : (fun n : ℕ => (midpointMap T)^[n] (R x)) =
      (fun _ : ℕ => R x) :=
    funext (midpoint_limit_iterate_fixed T R x hfixed)
  have hc : Tendsto (fun n : ℕ => (midpointMap T)^[n] (R x))
      atTop (𝓝 (R x)) := by
    rw [hconst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hR (R x)) hc

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.midpoint_limit_iterate_invariant
#print axioms GoebelMidpointIteration.midpoint_iterates_of_fixed
#print axioms GoebelMidpointIteration.midpoint_limit_iterate_fixed
#print axioms GoebelMidpointIteration.midpoint_limit_idempotent_at
