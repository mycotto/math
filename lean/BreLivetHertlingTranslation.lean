import BreLivetHertlingWeightedUnion

/-!
# Brélivet–Hertling: coefficients under spectral translation

Original definitions imported without modification from:
https://github.com/mycotto/math/blob/a78402ad5008f770c6af0ea9155ed56f13737dc0/lean/BreLivetHertlingWeightedUnion.lean

Target environment:
* Lean 4.33.1
* Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

Place this file beside BreLivetHertlingWeightedUnion.lean, with its compiled
module on the Lean search path. Compilation and kernel axiom reports have
not been run in the authoring environment. The audit commands are below.

All identities use actual Polynomial.coeff. The translated spectrum is a
list map, not a set or deduplicated list. No truncation-stability theorem
or additional hypothesis about truncations is used.
-/

namespace BreLivetHertling

set_option autoImplicit false
noncomputable section

/-- The actual coefficient of the imported truncated exponential in its
retained range. This is a direct coefficient computation, not a comparison
of two different truncations. -/
theorem translation_E_coeff_of_le (N n : ℕ) (a : ℝ) (hn : n ≤ N) :
    (E N a).coeff n = a ^ n / (Nat.factorial n : ℝ) := by
  classical
  unfold E
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  calc
    (∑ j ∈ Finset.range (N + 1),
        if n = j then a ^ j / (Nat.factorial j : ℝ) else 0) =
        (if n = n then a ^ n / (Nat.factorial n : ℝ) else 0) := by
      refine Finset.sum_eq_single n ?_ ?_
      · intro j _ hj
        exact if_neg (Ne.symm hj)
      · intro h
        exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim
    _ = a ^ n / (Nat.factorial n : ℝ) := if_pos rfl

/-- One term of the binomial coefficient identity after division by n!.
The factorial identity is Mathlib's theorem over ℕ, cast to ℝ. -/
theorem translation_binomial_term (a t : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (a ^ k / (Nat.factorial k : ℝ)) *
        (t ^ (n - k) / (Nat.factorial (n - k) : ℝ)) =
      (a ^ k * t ^ (n - k) * (n.choose k : ℝ)) /
        (Nat.factorial n : ℝ) := by
  have hcast :
      (n.choose k : ℝ) * (Nat.factorial k : ℝ) *
        (Nat.factorial (n - k) : ℝ) = (Nat.factorial n : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk)
  have hn0 : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hk0 : (Nat.factorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero k)
  have hj0 : (Nat.factorial (n - k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (n - k))
  apply (eq_div_iff hn0).2
  rw [← hcast]
  field_simp [hk0, hj0] <;> ring

/-- The coefficient law for the exponential polynomials at a fixed
truncation, in precisely the retained range. -/
theorem E_add_coeff (N n : ℕ) (a t : ℝ) (hn : n ≤ N) :
    (E N (a + t)).coeff n = (E N a * E N t).coeff n := by
  rw [translation_E_coeff_of_le N n (a + t) hn, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (E N a).coeff i * (E N t).coeff j) n,
    add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hkN : k ≤ N := hkn.trans hn
  have hjN : n - k ≤ N := (Nat.sub_le n k).trans hn
  rw [translation_E_coeff_of_le N k a hkN,
    translation_E_coeff_of_le N (n - k) t hjN]
  exact (translation_binomial_term a t n k hkn).symm

/-- Translating every entry of a real spectrum list by the same real t
agrees, coefficient by coefficient up to N, with multiplication by E N t.
The original list representation retains every multiplicity; the theorem
also includes the empty list and the coefficient of degree zero. -/
theorem spectrumPolynomial_translate_coeff (N n : ℕ) (S : List ℝ)
    (t : ℝ) (hn : n ≤ N) :
    (spectrumPolynomial N (S.map (fun a => a + t))).coeff n =
      (spectrumPolynomial N S * E N t).coeff n := by
  induction S with
  | nil =>
      simp [spectrumPolynomial]
  | cons a S ih =>
      have hshift :
          spectrumPolynomial N ((a :: S).map (fun b => b + t)) =
            E N (a + t) + spectrumPolynomial N (S.map (fun b => b + t)) := by
        simp only [spectrumPolynomial, List.map_cons, List.sum_cons]
      have hbase : spectrumPolynomial N (a :: S) =
          E N a + spectrumPolynomial N S := by
        simp only [spectrumPolynomial, List.map_cons, List.sum_cons]
      rw [hshift, hbase, add_mul]
      simp only [Polynomial.coeff_add, E_add_coeff N n a t hn, ih]

end

end BreLivetHertling

#print axioms BreLivetHertling.translation_E_coeff_of_le
#print axioms BreLivetHertling.translation_binomial_term
#print axioms BreLivetHertling.E_add_coeff
#print axioms BreLivetHertling.spectrumPolynomial_translate_coeff
