import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Logic.Function.Iterate

/-! Antipodal iteration lemma from Section 3 of
*A Common First-Order Asymptotic for Minimal Displacement on Hilbert Balls*.
The statements concern only the closed ball and positive iterates. -/

namespace UnitBallIteration

variable {E : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- Iterates of a map that sends the closed unit ball to the sphere and
acts by negation on the sphere. The equality is in the ambient space `E`. -/
theorem iterate_sign_formula
    (T : E → E)
    (h_sphere : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ = 1)
    (h_boundary : ∀ x, ‖x‖ = 1 → T x = -x)
    (x : E) (hx : ‖x‖ ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    T^[n] x = (-1 : ℝ) ^ (n - 1) • T x := by
  have hform : ∀ k : ℕ, T^[k + 1] x = (-1 : ℝ) ^ k • T x := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        have hnorm : ‖T^[k + 1] x‖ = 1 := by
          calc
            ‖T^[k + 1] x‖ = ‖(-1 : ℝ) ^ k • T x‖ := by rw [ih]
            _ = ‖(-1 : ℝ) ^ k‖ * ‖T x‖ := norm_smul _ _
            _ = 1 := by
              rw [norm_pow, norm_neg, norm_one, h_sphere x hx]
              simp
        have hp : (-1 : ℝ) ^ k.succ = (-1 : ℝ) * (-1 : ℝ) ^ k := by
          rw [pow_succ]
          exact mul_comm _ _
        calc
          T^[k.succ + 1] x = T (T^[k + 1] x) := by
            change T^[((k + 1).succ)] x = _
            exact Function.iterate_succ_apply' T (k + 1) x
          _ = - T^[k + 1] x := h_boundary _ hnorm
          _ = (-1 : ℝ) ^ k.succ • T x := by
            rw [ih, hp]
            calc
              - ((-1 : ℝ) ^ k • T x) =
                  (-1 : ℝ) • ((-1 : ℝ) ^ k • T x) := by
                    rw [← neg_one_smul ℝ ((-1 : ℝ) ^ k • T x)]
              _ = ((-1 : ℝ) * (-1 : ℝ) ^ k) • T x := by
                    rw [mul_smul]
  cases n with
  | zero =>
      omega
  | succ n =>
      simpa using hform n

/-- If `T` is K-Lipschitz on the closed unit ball, its positive iterates
have the same Lipschitz bound there. -/
theorem iterate_lipschitz_on_closed_unit_ball
    (T : E → E) (K : ℝ)
    (h_sphere : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ = 1)
    (h_boundary : ∀ x, ‖x‖ = 1 → T x = -x)
    (h_lip : ∀ ⦃u v : E⦄, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      dist (T u) (T v) ≤ K * dist u v)
    (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    dist (T^[n] x) (T^[n] y) ≤ K * dist x y := by
  let c : ℝ := (-1 : ℝ) ^ (n - 1)
  have hc : ‖c‖ = 1 := by
    change |(-1 : ℝ) ^ (n - 1)| = 1
    simp [abs_pow]
  have hx_iter : T^[n] x = c • T x := by
    simpa [c] using iterate_sign_formula T h_sphere h_boundary x hx n hn
  have hy_iter : T^[n] y = c • T y := by
    simpa [c] using iterate_sign_formula T h_sphere h_boundary y hy n hn
  have hdist : dist (c • T x) (c • T y) = dist (T x) (T y) := by
    calc
      dist (c • T x) (c • T y) = ‖c • T x - c • T y‖ := dist_eq_norm _ _
      _ = ‖c • (T x - T y)‖ := by rw [← smul_sub]
      _ = ‖c‖ * ‖T x - T y‖ := norm_smul _ _
      _ = ‖T x - T y‖ := by rw [hc]; simp
      _ = dist (T x) (T y) := (dist_eq_norm _ _).symm
  calc
    dist (T^[n] x) (T^[n] y) = dist (c • T x) (c • T y) := by
      rw [hx_iter, hy_iter]
    _ = dist (T x) (T y) := hdist
    _ ≤ K * dist x y := h_lip hx hy

end UnitBallIteration

/-
Axiom audit: this file introduces no `axiom` declarations or proof
placeholders. These commands print the axiom dependencies of both results.
They are intended for the pinned kernel audit.
-/
#print axioms UnitBallIteration.iterate_sign_formula
#print axioms UnitBallIteration.iterate_lipschitz_on_closed_unit_ball
