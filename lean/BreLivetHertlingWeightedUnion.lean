import Mathlib

/-!
# Brélivet–Hertling: weighted union of normalized coefficients

Target environment (requested; not locally compiler-verified):
* Lean 4.33.1
* Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

The list representation preserves multiplicities. The same truncation N and
same correction polynomial Q are used for both lists and their concatenation.
No assertion is made about combining different width corrections.
-/

namespace BreLivetHertling

set_option autoImplicit false
noncomputable section

/-- The truncated exponential polynomial ∑_{j=0}^N (a^j / j!) X^j. -/
def E (N : ℕ) (a : ℝ) : Polynomial ℝ :=
  (Finset.range (N + 1)).sum fun j =>
    Polynomial.C (a ^ j / (Nat.factorial j : ℝ)) * Polynomial.X ^ j

/-- The sum of the truncated exponentials, including all multiplicities. -/
def spectrumPolynomial (N : ℕ) (S : List ℝ) : Polynomial ℝ :=
  (S.map (E N)).sum

/-- The unnormalized n-th coefficient after multiplication by Q. -/
def correctedCoeff (N : ℕ) (Q : Polynomial ℝ) (n : ℕ)
    (S : List ℝ) : ℝ :=
  (spectrumPolynomial N S * Q).coeff n

/-- The normalized n-th coefficient; only nonempty lists are used below. -/
def M (N : ℕ) (Q : Polynomial ℝ) (n : ℕ) (S : List ℝ) : ℝ :=
  correctedCoeff N Q n S / (S.length : ℝ)

/-- Concatenation adds the actual polynomials. -/
theorem spectrumPolynomial_append (N : ℕ) (S T : List ℝ) :
    spectrumPolynomial N (S ++ T) =
      spectrumPolynomial N S + spectrumPolynomial N T := by
  simp only [spectrumPolynomial, List.map_append, List.sum_append]

/-- For a common Q, the unnormalized coefficients add. -/
theorem correctedCoeff_append (N : ℕ) (Q : Polynomial ℝ) (n : ℕ)
    (S T : List ℝ) :
    correctedCoeff N Q n (S ++ T) =
      correctedCoeff N Q n S + correctedCoeff N Q n T := by
  unfold correctedCoeff
  rw [spectrumPolynomial_append, add_mul, Polynomial.coeff_add]

/-- The weighted union identity for nonempty lists, with no bound on n. -/
theorem weighted_union (N : ℕ) (Q : Polynomial ℝ) (n : ℕ)
    (S T : List ℝ) (hS : S ≠ []) (hT : T ≠ []) :
    ((S.length : ℝ) + (T.length : ℝ)) * M N Q n (S ++ T) =
      (S.length : ℝ) * M N Q n S +
        (T.length : ℝ) * M N Q n T := by
  have hSpos : 0 < S.length := by
    cases S with
    | nil => exact (hS rfl).elim
    | cons a s => simp
  have hTpos : 0 < T.length := by
    cases T with
    | nil => exact (hT rfl).elim
    | cons a t => simp
  have hSreal : 0 < (S.length : ℝ) := by
    exact_mod_cast hSpos
  have hTreal : 0 < (T.length : ℝ) := by
    exact_mod_cast hTpos
  have hS0 : (S.length : ℝ) ≠ 0 := ne_of_gt hSreal
  have hT0 : (T.length : ℝ) ≠ 0 := ne_of_gt hTreal
  have hST0 : (S.length : ℝ) + (T.length : ℝ) ≠ 0 :=
    ne_of_gt (add_pos hSreal hTreal)
  simp only [M, correctedCoeff_append, List.length_append, Nat.cast_add]
  field_simp [hS0, hT0, hST0] <;> ring

end

end BreLivetHertling

#print axioms BreLivetHertling.spectrumPolynomial_append
#print axioms BreLivetHertling.correctedCoeff_append
#print axioms BreLivetHertling.weighted_union
