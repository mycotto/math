import Mathlib

/-!
# Brélivet–Hertling fourth-order coefficient identity

Target toolchain: leanprover/lean4:v4.33.1
Target Mathlib revision: 0df444a360eaa60ab8c11dca51a86af692955474

This file treats finite families of arbitrary real numbers. It proves only
an algebraic coefficient identity, including the specialization w = 3.

Verification status: source-level review only. The Lean executable and the
Mathlib build were not available in the authoring environment, so the
compilation and the axiom-printing commands below have not been executed.
-/

open scoped BigOperators

namespace BrelivetHertling

noncomputable section

universe u

/-- V_j, the unnormalized j-th moment of a finite real spectrum. -/
def moment {ι : Type u} [Fintype ι] (α : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ i, (α i) ^ j

/-- μ, the number of spectral entries, counted with multiplicity. -/
def multiplicity (ι : Type u) [Fintype ι] : ℝ :=
  (Fintype.card ι : ℝ)

/-- 1 + a X + a² X²/2 + a³ X³/6 + a⁴ X⁴/24, as a real polynomial. -/
def spectralTerm (a : ℝ) : Polynomial ℝ :=
  Polynomial.monomial 0 1 +
  Polynomial.monomial 1 a +
  Polynomial.monomial 2 (a ^ 2 / 2) +
  Polynomial.monomial 3 (a ^ 3 / 6) +
  Polynomial.monomial 4 (a ^ 4 / 24)

/-- 1 - w X²/24 + w(5w+2) X⁴/5760, as a real polynomial. -/
def weightPolynomial (w : ℝ) : Polynomial ℝ :=
  Polynomial.monomial 0 1 +
  Polynomial.monomial 2 (-(w / 24)) +
  Polynomial.monomial 4 (w * (5 * w + 2) / 5760)

/-- The finite sum of the truncated exponential polynomials. -/
def spectralPolynomial {ι : Type u} [Fintype ι] (α : ι → ℝ) : Polynomial ℝ :=
  ∑ i, spectralTerm (α i)

/-- Only degree pairs (0,4), (2,2), and (4,0) contribute. -/
theorem single_fourth_coeff (a w : ℝ) :
    24 * (spectralTerm a * weightPolynomial w).coeff 4 =
      a ^ 4 - w * a ^ 2 / 2 + w * (5 * w + 2) / 240 := by
  simp only [spectralTerm, weightPolynomial, add_mul, mul_add,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_add,
    Polynomial.coeff_monomial]
  norm_num <;> ring

/-- The fourth-order identity for every finite real spectrum and real w. -/
theorem fourth_coeff {ι : Type u} [Fintype ι] (α : ι → ℝ) (w : ℝ) :
    24 * (spectralPolynomial α * weightPolynomial w).coeff 4 =
      moment α 4 - w * moment α 2 / 2 +
        multiplicity ι * w * (5 * w + 2) / 240 := by
  classical
  have h₂ : (∑ i : ι, w * (α i) ^ 2 / 2) = w * moment α 2 / 2 := by
    simp only [moment, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  have h₀ : (∑ _i : ι, w * (5 * w + 2) / 240) =
      multiplicity ι * w * (5 * w + 2) / 240 := by
    simp only [multiplicity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    <;> ring
  rw [spectralPolynomial, Finset.sum_mul, Polynomial.finsetSum_coeff,
    Finset.mul_sum]
  calc
    (∑ i : ι, 24 * (spectralTerm (α i) * weightPolynomial w).coeff 4) =
        ∑ i : ι, ((α i) ^ 4 - w * (α i) ^ 2 / 2 + w * (5 * w + 2) / 240) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact single_fourth_coeff (α i) w
    _ = moment α 4 - w * moment α 2 / 2 +
        multiplicity ι * w * (5 * w + 2) / 240 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h₂, h₀]
      <;> rfl

/-- Specialization at w = 3: the constant term is 17 μ / 80. -/
theorem fourth_coeff_w3 {ι : Type u} [Fintype ι] (α : ι → ℝ) :
    24 * (spectralPolynomial α * weightPolynomial 3).coeff 4 =
      moment α 4 - (3 : ℝ) / 2 * moment α 2 +
        (17 : ℝ) / 80 * multiplicity ι := by
  rw [fourth_coeff α 3]
  ring

end

end BrelivetHertling

#print axioms BrelivetHertling.single_fourth_coeff
#print axioms BrelivetHertling.fourth_coeff
#print axioms BrelivetHertling.fourth_coeff_w3
