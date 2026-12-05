import BreLivetHertlingWeightedUnion

/-! Truncation stability for the original length-normalized spectrum moments. -/

open scoped BigOperators

namespace BreLivetHertling

/-- Compute a genuine coefficient inside the Taylor truncation. -/
theorem E_coeff_of_le (N : ℕ) (a : ℝ) (n : ℕ) (hn : n ≤ N) :
    (E N a).coeff n = a ^ n / (Nat.factorial n : ℝ) := by
  classical
  rw [E, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  calc
    (∑ k ∈ Finset.range (N + 1),
        (Polynomial.monomial k (a ^ k / (Nat.factorial k : ℝ))).coeff n) =
        (Polynomial.monomial n (a ^ n / (Nat.factorial n : ℝ))).coeff n := by
      apply Finset.sum_eq_single n
      · intro k _hk hkn
        simp [Polynomial.coeff_monomial, hkn]
      · intro hnmem
        exact (hnmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim
    _ = a ^ n / (Nat.factorial n : ℝ) :=
      Polynomial.coeff_monomial_same _ _

/-- Stability for a single Taylor polynomial, derived from the actual
coefficient formula rather than postulated. -/
theorem E_coeff_truncation_stable (a : ℝ) {n N N' : ℕ}
    (hn : n ≤ N) (hNN' : N ≤ N') :
    (E N a).coeff n = (E N' a).coeff n := by
  rw [E_coeff_of_le N a n hn, E_coeff_of_le N' a n (hn.trans hNN')]

/-- Stability for all real spectral lists, by induction on the list. -/
theorem spectrumPolynomial_coeff_truncation_stable (s : List ℝ)
    {n N N' : ℕ} (hn : n ≤ N) (hNN' : N ≤ N') :
    (spectrumPolynomial N s).coeff n =
      (spectrumPolynomial N' s).coeff n := by
  induction s with
  | nil => simp [spectrumPolynomial]
  | cons a s ih =>
      simp only [spectrumPolynomial, List.map_cons, List.sum_cons,
        Polynomial.coeff_add] at ih ⊢
      rw [E_coeff_truncation_stable a hn hNN', ih]

/-- A common arbitrary real polynomial Q does not affect stability.
Use Polynomial.coeff_mul and the antidiagonal condition i+j=n. -/
theorem correctedCoeff_truncation_stable (s : List ℝ) (Q : Polynomial ℝ)
    {n N N' : ℕ} (hn : n ≤ N) (hNN' : N ≤ N') :
    correctedCoeff N Q n s = correctedCoeff N' Q n s := by
  classical
  simp only [correctedCoeff, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hpSum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hpLe : p.1 ≤ N := by omega
  rw [spectrumPolynomial_coeff_truncation_stable s hpLe hNN']

/-- All orders n≤N≤N', arbitrary finite real spectra including the empty
list, and arbitrary common correction polynomial. -/
theorem M_truncation_stable (s : List ℝ) (Q : Polynomial ℝ)
    {n N N' : ℕ} (hn : n ≤ N) (hNN' : N ≤ N') :
    M N Q n s = M N' Q n s := by
  unfold M
  exact congrArg (fun c : ℝ => c / (s.length : ℝ))
    (correctedCoeff_truncation_stable s Q hn hNN')


end BreLivetHertling

#print axioms BreLivetHertling.E_coeff_of_le
#print axioms BreLivetHertling.E_coeff_truncation_stable
#print axioms BreLivetHertling.spectrumPolynomial_coeff_truncation_stable
#print axioms BreLivetHertling.correctedCoeff_truncation_stable
#print axioms BreLivetHertling.M_truncation_stable
