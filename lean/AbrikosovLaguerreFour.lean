import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abrikosov v2: the finite fourth Laguerre identity

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Reference supplied with the task: DOI 10.5281/zenodo.24890076, Eq. (2.2).
The finite expression was checked against the v2 manuscript, p. 3.
Only finite real algebra is proved. No Bessel series, convergence,
Gaussian estimate, or Abrikosov optimality result is formalized here.
The axiom audit commands below can be rerun with the pinned toolchain.
-/

open scoped BigOperators

namespace AbrikosovLaguerreFour

/-- The ordinary (parameter zero) Laguerre polynomial of degree four,
with its standard binomial-coefficient normalization. -/
noncomputable def laguerreFour (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5,
    (Nat.choose 4 j : ℝ) * (-x) ^ j / (Nat.factorial j : ℝ)

/-- The exact finite five-term expression from the requested equation.
Subtraction in the exponent and factorial index is natural-number
subtraction, with every summation index between zero and four. -/
noncomputable def fiveTerm (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5,
    (2 * Real.pi) ^ (4 - j) * (-4 * Real.pi ^ 2 * y) ^ j /
      ((Nat.factorial (4 - j) : ℝ) * (Nat.factorial j : ℝ) ^ 2)

/-- Finite expansion of the binomial definition, valid for every real x. -/
theorem laguerreFour_explicit (x : ℝ) :
    laguerreFour x = 1 - 4 * x + 3 * x ^ 2 - (2 / 3) * x ^ 3 + x ^ 4 / 24 := by
  norm_num [laguerreFour, Finset.sum_range_succ, Nat.choose, Nat.factorial] <;> ring

/-- Equation (2.2), with precisely the factorial denominator and the
standard Laguerre normalization specified in the task. Both finite sums
are expanded, and the resulting real polynomial identity is checked. -/
theorem fiveTerm_eq_laguerreFour (y : ℝ) :
    fiveTerm y = (2 * Real.pi) ^ 4 / (Nat.factorial 4 : ℝ) *
      laguerreFour (2 * Real.pi * y) := by
  norm_num [fiveTerm, laguerreFour, Finset.sum_range_succ, Nat.choose,
    Nat.factorial] <;> ring

/-- The requested finite sum identity also stated without the wrapper on
its left-hand side. -/
theorem finite_sum_eq_laguerreFour (y : ℝ) :
    (∑ j ∈ Finset.range 5,
      (2 * Real.pi) ^ (4 - j) * (-4 * Real.pi ^ 2 * y) ^ j /
        ((Nat.factorial (4 - j) : ℝ) * (Nat.factorial j : ℝ) ^ 2)) =
      (2 * Real.pi) ^ 4 / (Nat.factorial 4 : ℝ) *
        laguerreFour (2 * Real.pi * y) :=
  fiveTerm_eq_laguerreFour y

/-- The explicitly scaled Laguerre polynomial occurring in (2.2). -/
theorem laguerreFour_scaled_explicit (y : ℝ) :
    laguerreFour (2 * Real.pi * y) =
      1 - 8 * Real.pi * y + 12 * Real.pi ^ 2 * y ^ 2 -
        (16 / 3) * Real.pi ^ 3 * y ^ 3 + (2 / 3) * Real.pi ^ 4 * y ^ 4 := by
  rw [laguerreFour_explicit]
  ring

/-- The fully expanded polynomial is a consequence of the finite sum
identity, not an independently postulated Laguerre formula. -/
theorem fiveTerm_explicit (y : ℝ) :
    fiveTerm y =
      (2 / 3) * Real.pi ^ 4 - (16 / 3) * Real.pi ^ 5 * y +
        8 * Real.pi ^ 6 * y ^ 2 - (32 / 9) * Real.pi ^ 7 * y ^ 3 +
          (4 / 9) * Real.pi ^ 8 * y ^ 4 := by
  rw [fiveTerm_eq_laguerreFour, laguerreFour_scaled_explicit]
  norm_num [Nat.factorial] <;> ring

end AbrikosovLaguerreFour

#print axioms AbrikosovLaguerreFour.laguerreFour_explicit
#print axioms AbrikosovLaguerreFour.fiveTerm_eq_laguerreFour
#print axioms AbrikosovLaguerreFour.finite_sum_eq_laguerreFour
#print axioms AbrikosovLaguerreFour.laguerreFour_scaled_explicit
#print axioms AbrikosovLaguerreFour.fiveTerm_explicit
