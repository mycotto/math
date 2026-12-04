import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Norm identity for the ball transformation in DOI 10.5281/zenodo.24813915,
using the definitions and hypotheses supplied in the request.
No completeness or finite-dimensionality hypothesis is used.
-/

set_option autoImplicit false

noncomputable section

namespace BallNorm24813915

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- s = √(1 - ‖c‖²). -/
def ballS (c : E) : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)

/-- B_c v, with exactly the coefficient from the requested identity. -/
def ballB (c v : E) : E :=
  ballS c • v + (inner ℝ c v / (1 + ballS c)) • c

/-- h_c(v), defined by the requested inverse scalar multiplication. -/
def ballH (c v : E) : E :=
  (1 + inner ℝ c v)⁻¹ • (c + ballB c v)

/-- Squaring a scalar multiple, proved via real bilinearity. -/
theorem real_smul_norm_sq (r : ℝ) (x : E) :
    ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (r • x), real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Positivity of the argument of the square root. -/
theorem sqrt_arg_pos (c : E) (hc : ‖c‖ < 1) :
    0 < 1 - ‖c‖ ^ 2 := by
  have hp : 0 < 1 + ‖c‖ := by positivity
  have hm : 0 < 1 - ‖c‖ := sub_pos.mpr hc
  nlinarith [mul_pos hm hp]

/-- The square root is strictly positive, including when c = 0. -/
theorem ballS_pos (c : E) (hc : ‖c‖ < 1) : 0 < ballS c := by
  exact Real.sqrt_pos.2 (sqrt_arg_pos c hc)

/-- Exact square-root identity, not a hypothesis. -/
theorem ballS_sq (c : E) (hc : ‖c‖ < 1) :
    ballS c ^ 2 = 1 - ‖c‖ ^ 2 := by
  exact Real.sq_sqrt (le_of_lt (sqrt_arg_pos c hc))

/-- The denominator of the coefficient in B_c is positive. -/
theorem ballB_denom_pos (c : E) (hc : ‖c‖ < 1) :
    0 < 1 + ballS c := by
  have hs := ballS_pos c hc
  linarith

/-- The denominator in h_c is strictly positive on the closed unit ball. -/
theorem ballH_denom_pos (c v : E) (hc : ‖c‖ < 1) (hv : ‖v‖ ≤ 1) :
    0 < 1 + inner ℝ c v := by
  have hcs : |inner ℝ c v| ≤ ‖c‖ * ‖v‖ := abs_real_inner_le_norm c v
  have hm : ‖c‖ * ‖v‖ ≤ ‖c‖ := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hv (norm_nonneg c))
  have hn : -|inner ℝ c v| ≤ inner ℝ c v := neg_abs_le _
  linarith

/-- Two intermediate identities: inner(c,B_c v)=inner(c,v), and the
squared norm of B_c v. They hold for all v, without a bound on ‖v‖. -/
theorem ballB_identities (c v : E) (hc : ‖c‖ < 1) :
    inner ℝ c (ballB c v) = inner ℝ c v ∧
    ‖ballB c v‖ ^ 2 = ballS c ^ 2 * ‖v‖ ^ 2 + (inner ℝ c v) ^ 2 := by
  let s : ℝ := ballS c
  let d : ℝ := inner ℝ c v
  let a : ℝ := d / (1 + s)
  have hs : 0 < 1 + s := ballB_denom_pos c hc
  have hsq : s ^ 2 = 1 - ‖c‖ ^ 2 := ballS_sq c hc
  have hq : ‖c‖ ^ 2 = 1 - s ^ 2 := by linarith
  have ha : a * (1 + s) = d := by
    change (d / (1 + s)) * (1 + s) = d
    exact div_mul_cancel₀ d (ne_of_gt hs)
  constructor
  · change inner ℝ c (s • v + a • c) = d
    calc
      inner ℝ c (s • v + a • c) = s * d + a * ‖c‖ ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
      _ = d := by
        rw [← ha, hq]
        ring
  · change ‖s • v + a • c‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 + d ^ 2
    calc
      ‖s • v + a • c‖ ^ 2 =
          s ^ 2 * ‖v‖ ^ 2 + 2 * s * a * d + a ^ 2 * ‖c‖ ^ 2 := by
        rw [norm_add_sq_real, real_smul_norm_sq, real_smul_norm_sq,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm c v]
        change s ^ 2 * ‖v‖ ^ 2 + 2 * (s * (a * d)) + a ^ 2 * ‖c‖ ^ 2 = _
        ring
      _ = s ^ 2 * ‖v‖ ^ 2 + d ^ 2 := by
        rw [← ha, hq]
        ring

/-- The exact squared norm of the numerator, before division. -/
theorem ballH_numerator_sq (c v : E) (hc : ‖c‖ < 1) :
    ‖c + ballB c v‖ ^ 2 =
      (1 + inner ℝ c v) ^ 2 - ballS c ^ 2 * (1 - ‖v‖ ^ 2) := by
  obtain ⟨hi, hn⟩ := ballB_identities c v hc
  have hsq := ballS_sq c hc
  have hq : ‖c‖ ^ 2 = 1 - ballS c ^ 2 := by linarith
  rw [norm_add_sq_real, hi, hn, hq]
  ring

/-- The requested statement: both denominators are positive, and the
exact norm identity holds on the entire closed unit ball. -/
theorem ball_norm_identity (c v : E) (hc : ‖c‖ < 1) (hv : ‖v‖ ≤ 1) :
    0 < 1 + ballS c ∧
    0 < 1 + inner ℝ c v ∧
    1 - ‖ballH c v‖ ^ 2 =
      ballS c ^ 2 * (1 - ‖v‖ ^ 2) / (1 + inner ℝ c v) ^ 2 := by
  have hd := ballH_denom_pos c v hc hv
  refine ⟨ballB_denom_pos c hc, hd, ?_⟩
  have hscale : ‖ballH c v‖ ^ 2 =
      ‖c + ballB c v‖ ^ 2 / (1 + inner ℝ c v) ^ 2 := by
    unfold ballH
    rw [real_smul_norm_sq, inv_pow, div_eq_mul_inv, mul_comm]
  rw [hscale, ballH_numerator_sq c v hc]
  field_simp [ne_of_gt hd] <;> ring

end BallNorm24813915

-- These commands request Lean's transitive axiom-dependency audit.
#print axioms BallNorm24813915.ballS
#print axioms BallNorm24813915.ballB
#print axioms BallNorm24813915.ballH
#print axioms BallNorm24813915.real_smul_norm_sq
#print axioms BallNorm24813915.sqrt_arg_pos
#print axioms BallNorm24813915.ballS_pos
#print axioms BallNorm24813915.ballS_sq
#print axioms BallNorm24813915.ballB_denom_pos
#print axioms BallNorm24813915.ballH_denom_pos
#print axioms BallNorm24813915.ballB_identities
#print axioms BallNorm24813915.ballH_numerator_sq
#print axioms BallNorm24813915.ball_norm_identity
