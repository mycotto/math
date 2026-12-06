import DouaiSylvesterArithmetic
import Mathlib.Order.Monotone.Basic

/-!
# Rational lower envelope of the Sylvester model excess

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Upstream: mycotto/math, DouaiSylvesterArithmetic.lean
(blob c7cf79c7efbae4e52bce1d9c1de865f83d7150c5).

Use the original zero-based prefixProduct : ℕ → ℕ and modelExcess : ℕ → ℚ.
Write P_m = prefixProduct m, A_m = modelExcess m and
L_m = A_m - 1/(6 P_m^2). All divisions here are in ℚ.
Only the new lower-envelope arithmetic is proved: the model formula,
reciprocal-prefix identity and geometric minimization are not reproved.

Validation: compiled on the pinned versions above; the audit at the end
reports only the standard Lean axioms. Build the upstream imports first.
-/

namespace DouaiSylvesterArithmetic

/-- The rational lower envelope L_m of the model excess A_m. -/
def modelLowerEnvelope (m : ℕ) : ℚ :=
  modelExcess m - 1 / (6 * (prefixProduct m : ℚ)^2)

/-- Exact adjacent difference, for every m including m = 0. -/
theorem modelLowerEnvelope_succ_sub (m : ℕ) :
    modelLowerEnvelope (m + 1) - modelLowerEnvelope m =
      1 / (6 * (prefixProduct m : ℚ) * ((prefixProduct m : ℚ) + 1)^2) := by
  have hp : 0 < (prefixProduct m : ℚ) := by
    exact_mod_cast prefix_pos m
  have hs : (prefixProduct m : ℚ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hP : (prefixProduct (m + 1) : ℚ) =
      (prefixProduct m : ℚ) * ((prefixProduct m : ℚ) + 1) := by
    simp only [prefixProduct, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  unfold modelLowerEnvelope
  rw [modelExcess_step m, hP]
  field_simp [ne_of_gt hp, hs]
  ring

/-- The envelope increases strictly at all indices. -/
theorem modelLowerEnvelope_strictMono : StrictMono modelLowerEnvelope := by
  apply strictMono_nat_of_lt_succ
  intro m
  have hp : 0 < (prefixProduct m : ℚ) := by
    exact_mod_cast prefix_pos m
  apply sub_pos.mp
  rw [modelLowerEnvelope_succ_sub m]
  positivity

/-- The tail A_k, k ≥ m, stays in the explicit interval [L_m,A_m].
This uses the imported strict decrease of A and the new increase of L. -/
theorem modelLowerEnvelope_tail_bounds (m k : ℕ) (hmk : m ≤ k) :
    modelLowerEnvelope m ≤ modelExcess k ∧ modelExcess k ≤ modelExcess m := by
  have hp : 0 < (prefixProduct k : ℚ) := by
    exact_mod_cast prefix_pos k
  have hLk : modelLowerEnvelope k ≤ modelExcess k := by
    unfold modelLowerEnvelope
    exact sub_le_self _ (by positivity)
  have hA : Antitone modelExcess :=
    antitone_nat_of_succ_le (fun n => (modelExcess_step_lt n).le)
  exact ⟨(modelLowerEnvelope_strictMono.monotone hmk).trans hLk, hA hmk⟩

end DouaiSylvesterArithmetic

#print axioms DouaiSylvesterArithmetic.prefix_pos
#print axioms DouaiSylvesterArithmetic.modelExcess_step
#print axioms DouaiSylvesterArithmetic.modelExcess_step_lt
#print axioms DouaiSylvesterArithmetic.modelLowerEnvelope_succ_sub
#print axioms DouaiSylvesterArithmetic.modelLowerEnvelope_strictMono
#print axioms DouaiSylvesterArithmetic.modelLowerEnvelope_tail_bounds
