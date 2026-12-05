import Mathlib

/-!
Brélivet–Hertling: the sixth spectral-moment coefficient at w = 3.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This is only a polynomial coefficient identity for an arbitrary finite real spectrum.
- in particular, no spectral sign inequality is asserted.
-/

open scoped BigOperators

noncomputable section

namespace BrelivetHertling

/-- The degree-six Taylor truncation of exp(a t), as an actual real polynomial. -/
def expTrunc6 (a : ℝ) : Polynomial ℝ :=
  Polynomial.monomial 0 1 +
  Polynomial.monomial 1 a +
  Polynomial.monomial 2 (a ^ 2 / 2) +
  Polynomial.monomial 3 (a ^ 3 / 6) +
  Polynomial.monomial 4 (a ^ 4 / 24) +
  Polynomial.monomial 5 (a ^ 5 / 120) +
  Polynomial.monomial 6 (a ^ 6 / 720)

/-- The specified correction polynomial at w = 3. -/
def correctionW3 : Polynomial ℝ :=
  Polynomial.monomial 0 1 +
  Polynomial.monomial 2 (-(1 : ℝ) / 8) +
  Polynomial.monomial 4 ((17 : ℝ) / 1920) +
  Polynomial.monomial 6 (-(457 : ℝ) / 967680)

/-- Power sums; repeated spectral values are counted by their distinct indices. -/
def moment {ι : Type*} [Fintype ι] (α : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i, (α i) ^ j

/-- The coefficient computation for one spectral value, by real polynomial multiplication. -/
private theorem single_sixth_coeff (a : ℝ) :
    (720 : ℝ) * (expTrunc6 a * correctionW3).coeff 6 =
      a ^ 6 - (15 : ℝ) / 4 * a ^ 4 +
        (51 : ℝ) / 16 * a ^ 2 - (457 : ℝ) / 1344 := by
  simp only [expTrunc6, correctionW3, add_mul, mul_add,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_add,
    Polynomial.coeff_monomial] <;> norm_num <;> ring

/-- The requested identity, for every finite real spectrum (including multiplicities).
The number of spectral points is the cardinality of the indexing type. -/
theorem w3_sixth_spectral_moment {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    (720 : ℝ) *
        ((∑ i, expTrunc6 (α i)) * correctionW3).coeff 6 =
      moment α 6 - (15 : ℝ) / 4 * moment α 4 +
        (51 : ℝ) / 16 * moment α 2 -
        (457 : ℝ) / 1344 * (Fintype.card ι : ℝ) := by
  classical
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
  simp_rw [single_sixth_coeff]
  simp only [moment, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] <;> ring

end BrelivetHertling

end

#print axioms BrelivetHertling.w3_sixth_spectral_moment
