import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Arithmetic lemmas for Section 25 of *Newton Spectra and Counterexamples
to the Hertling and Dimca Variance Conjectures*, v4, DOI
10.5281/zenodo.24862767. This file verifies the Sylvester formulas,
not the geometric minimization over all reflexive polytopes.
-/
open scoped BigOperators

namespace DouaiSylvesterArithmetic

/-- Zero-based prefixProduct products: P₀ = 1 and Pₘ₊₁ = Pₘ(Pₘ + 1). -/
def prefixProduct : ℕ → ℕ
  | 0 => 1
  | m + 1 => prefixProduct m * (prefixProduct m + 1)

/-- `term m` is the paper's s_(m+1). -/
def term (m : ℕ) : ℕ := prefixProduct m + 1

theorem prefix_pos (m : ℕ) : 0 < prefixProduct m := by
  induction m with
  | zero => decide
  | succ m ih =>
    change 0 < prefixProduct m * (prefixProduct m + 1)
    exact Nat.mul_pos ih (Nat.succ_pos _)

theorem reciprocal_prefix_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, (1 : ℚ) / (term i : ℚ)) =
      1 - 1 / (prefixProduct m : ℚ) := by
  induction m with
  | zero => norm_num [prefixProduct]
  | succ m ih =>
    have hp : 0 < (prefixProduct m : ℚ) := by exact_mod_cast prefix_pos m
    have hs : (prefixProduct m : ℚ) + 1 ≠ 0 := ne_of_gt (by positivity)
    rw [Finset.sum_range_succ, ih]
    simp only [term, prefixProduct, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [ne_of_gt hp, hs]
    <;> ring

def beta (m : ℕ) : ℚ :=
  (∑ i ∈ Finset.range m, (1 : ℚ) / (term i : ℚ)^2) -
    1 / (prefixProduct m : ℚ)^2

theorem beta_succ (m : ℕ) :
    beta (m + 1) = beta m + 2 / (prefixProduct (m + 1) : ℚ) := by
  have hp : 0 < (prefixProduct m : ℚ) := by exact_mod_cast prefix_pos m
  have hs : (prefixProduct m : ℚ) + 1 ≠ 0 := ne_of_gt (by positivity)
  simp only [beta, Finset.sum_range_succ, term, prefixProduct, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [ne_of_gt hp, hs]
  <;> ring

/-- The model expression R_(m+1), indexed by the prefixProduct length m. -/
def modelExcess (m : ℕ) : ℚ := (1 - beta m) / 12

theorem modelExcess_step (m : ℕ) :
    modelExcess (m + 1) =
      modelExcess m - 1 / (6 * (prefixProduct (m + 1) : ℚ)) := by
  have hp : 0 < (prefixProduct (m + 1) : ℚ) := by exact_mod_cast prefix_pos (m + 1)
  rw [modelExcess, beta_succ, modelExcess]
  field_simp [ne_of_gt hp]
  <;> ring

theorem modelExcess_step_lt (m : ℕ) :
    modelExcess (m + 1) < modelExcess m := by
  have hp : 0 < (prefixProduct (m + 1) : ℚ) := by exact_mod_cast prefix_pos (m + 1)
  rw [modelExcess_step]
  exact sub_lt_self _ (by positivity)

theorem modelExcess_dim4 : modelExcess 3 = 13 / 252 := by
  norm_num [modelExcess, beta, prefixProduct, term, Finset.sum_range_succ]

theorem modelExcess_dim5 : modelExcess 4 = 31 / 602 := by
  norm_num [modelExcess, beta, prefixProduct, term, Finset.sum_range_succ]

theorem modelExcess_dim6 : modelExcess 5 = 1008305 / 19580652 := by
  norm_num [modelExcess, beta, prefixProduct, term, Finset.sum_range_succ]

#print axioms reciprocal_prefix_sum
#print axioms beta_succ
#print axioms modelExcess_step
#print axioms modelExcess_step_lt
#print axioms modelExcess_dim4
#print axioms modelExcess_dim5
#print axioms modelExcess_dim6

end DouaiSylvesterArithmetic
