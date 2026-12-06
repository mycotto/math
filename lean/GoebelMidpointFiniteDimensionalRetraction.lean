import GoebelMidpointFiniteDimensionalConvergence
import GoebelMidpointLimitInvariance

/-!
# Nonexpansive fixed-point retraction by midpoint iteration

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream mycotto/math:
* GoebelMidpointFiniteDimensionalConvergence.lean (blob
  755064271539e1bab827d7c155bfaae37265168a)
* GoebelMidpointLimitInvariance.lean (blob
  3f2fd7eccf1bed9a03d303fbd15be1290d687428)

Reuse the established finite-dimensional convergence theorem and the
constant-orbit lemma at fixed points. The only additional estimate is
nonexpansiveness of the midpoint map, passed to the limit through its
nonexpansive iterates. No contraction factor is assumed or introduced.

Validation: compiled with pinned Lean and Mathlib. The kernel audits
below report only standard Lean axioms.
Build the original imports first in the pinned project.
-/

open Filter Function
open scoped Topology NNReal

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The midpoint of the identity and a nonexpansive map is nonexpansive.
This elementary estimate requires no finite-dimensional assumption. -/
private theorem midpointMap_lipschitz_one_retraction
    (T : E → E) (hT : LipschitzWith 1 T) :
    LipschitzWith 1 (midpointMap T) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy : dist (T x) (T y) ≤ dist x y := by
    simpa using hT.dist_le_mul x y
  have hsub : midpointMap T x - midpointMap T y =
      (1 / 2 : ℝ) • ((x - y) + (T x - T y)) := by
    unfold midpointMap
    module
  have hbound : dist (midpointMap T x) (midpointMap T y) ≤ dist x y := by
    calc
      dist (midpointMap T x) (midpointMap T y) =
          ‖(x - y) + (T x - T y)‖ / 2 := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        ring
      _ ≤ (‖x - y‖ + ‖T x - T y‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ = (dist x y + dist (T x) (T y)) / 2 := by
        simp only [dist_eq_norm]
      _ ≤ dist x y := by linarith only [hxy]
  simpa using hbound

/-- All midpoint orbits converge to a single nonexpansive retraction onto
`{p | T p = p}`. The four conclusions assert nonexpansiveness, fixed-point
image, identity on fixed points, and convergence from every initial point.
The last two fixed-point properties together give the exact range of `r`. -/
theorem exists_midpoint_nonexpansive_retraction_finiteDimensional
    [FiniteDimensional ℝ E]
    (T : E → E) (hT : LipschitzWith 1 T) (q : E) (hq : T q = q) :
    ∃ r : E → E,
      LipschitzWith 1 r ∧
      (∀ x : E, T (r x) = r x) ∧
      (∀ p : E, T p = p → r p = p) ∧
      (∀ x : E,
        Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 (r x))) := by
  classical
  -- Select the limits provided by the already established theorem.
  have hdata (x : E) : ∃ p : E, T p = p ∧
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 p) :=
    midpoint_iteration_converges_finiteDimensional_of_fixed T hT x q hq
  let r : E → E := fun x => Classical.choose (hdata x)
  have hspec (x : E) : T (r x) = r x ∧
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 (r x)) :=
    Classical.choose_spec (hdata x)
  have hfix (x : E) : T (r x) = r x := (hspec x).1
  have hlim (x : E) :
      Tendsto (fun n : ℕ => (midpointMap T)^[n] x) atTop (𝓝 (r x)) :=
    (hspec x).2

  -- Each iterate is 1-Lipschitz. Pass its distance bound to the limit.
  have hM := midpointMap_lipschitz_one_retraction T hT
  have hLip : LipschitzWith 1 r := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hdlim : Tendsto
        (fun n : ℕ => dist ((midpointMap T)^[n] x) ((midpointMap T)^[n] y))
        atTop (𝓝 (dist (r x) (r y))) := (hlim x).dist (hlim y)
    have hdist : dist (r x) (r y) ≤ dist x y := by
      apply le_of_tendsto hdlim
      exact Filter.Eventually.of_forall (fun n : ℕ => by
        simpa using (hM.iterate n).dist_le_mul x y)
    simpa using hdist

  -- On the fixed-point set, the imported constant-orbit lemma applies.
  -- Uniqueness of the limit gives the identity restriction of r.
  have hself (p : E) (hp : T p = p) : r p = p := by
    have hconst : (fun n : ℕ => (midpointMap T)^[n] p) =
        (fun _ : ℕ => p) :=
      funext (midpoint_iterates_of_fixed T p hp)
    have hpLim : Tendsto (fun n : ℕ => (midpointMap T)^[n] p)
        atTop (𝓝 p) := by
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hlim p) hpLim

  exact ⟨r, hLip, hfix, hself, hlim⟩

end GoebelMidpointIteration

#print axioms GoebelMidpointIteration.midpoint_iteration_converges_finiteDimensional_of_fixed
#print axioms GoebelMidpointIteration.midpoint_iterates_of_fixed
#print axioms GoebelMidpointIteration.exists_midpoint_nonexpansive_retraction_finiteDimensional
