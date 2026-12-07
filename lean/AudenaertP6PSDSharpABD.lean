import AudenaertP6HermitianSharpABD
import AudenaertP4PSDQuarter

/-!
# Audenaert p = 6: the PSD ABD estimate

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported local modules and their prerequisites first.

The actual rectangular pairing, even trace split, rectangular trace bridge,
Frobenius SOS and PSD mixed-trace sign are imported, not assumed.
The new exact residual identity needs only Hermiticity; its nonnegativity
uses positivity of A and D. In particular, positivity of the whole block
matrix suffices. No commutation of the blocks, positivity of B, or
nonempty index condition is imposed. No assertion about lower exponents.

Validation: source-level proof, not compiled in this environment.
The final commands request the actual kernel axiom reports.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP6PSDSharpABD

noncomputable section

open AudenaertP4 (frobeniusSq frobeniusSq_nonneg re_trace_mul_adjoint
  gram_excess_mixed_trace_nonneg_of_diagonal_psd)
open AudenaertP6RectangularHermitianResidual (rectPair rectPair_powers)
open AudenaertP6EvenBlockTraceSplit (diagPart offPart block_trace_six_excess_exact)
open AudenaertP6HermitianSharpABD (block_second_word_sum_rectangular_re)
open AudenaertP6CommutingGramSOS (trace_fourth_word_gram_sos)

variable {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

-- The corresponding helpers in the imported residual module are private.
private theorem psd_rectPair_self (U : Matrix m n ℂ) :
    rectPair U U = frobeniusSq U := by
  calc
    rectPair U U = (Matrix.trace (U * Uᴴ)).re :=
      congrArg Complex.re (Matrix.trace_mul_comm Uᴴ U)
    _ = frobeniusSq U := re_trace_mul_adjoint U

private theorem psd_rectPair_sub_sub (U V S T : Matrix m n ℂ) :
    rectPair (U - V) (S - T) =
      rectPair U S - rectPair U T - rectPair V S + rectPair V T := by
  simp only [rectPair, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] <;> ring

/-- The precise residual identity with W = AB - BD. The identity is
algebraic under Hermiticity alone; its last summand is nonnegative under
PSD, as proved separately below. Phi is the actual rectangular trace sum. -/
theorem rectangular_psd_residual_exact
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    let W := A * B - B * D
    6 * (∑ j ∈ Finset.range 5,
      Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re -
      30 * frobeniusSq (A * B * D) =
      6 * (frobeniusSq (A * W) + frobeniusSq (W * D) +
        3 * (Matrix.trace (Wᴴ * A * W * D)).re) := by
  let W : Matrix m n ℂ := A * B - B * D
  let U : Matrix m n ℂ := A^2 * B
  let V : Matrix m n ℂ := A * B * D
  let T : Matrix m n ℂ := B * D^2
  let t : ℕ → ℝ := fun j => (Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re
  change 6 * (∑ j ∈ Finset.range 5,
    Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re - 30 * frobeniusSq V =
      6 * (frobeniusSq (A * W) + frobeniusSq (W * D) +
        3 * (Matrix.trace (Wᴴ * A * W * D)).re)
  have hAW : A * W = U - V := by
    simp only [W, U, V, pow_two, Matrix.mul_sub, Matrix.mul_assoc]
  have hWD : W * D = V - T := by
    simp only [W, V, T, pow_two, Matrix.sub_mul, Matrix.mul_assoc]

  -- All pairings come from the previously established rectangular lemma.
  have huu : rectPair U U = t 4 := by
    simpa [U, t] using rectPair_powers A B D hA hD 2 0 2 0
  have hvv : rectPair V V = t 2 := by
    simpa [V, t] using rectPair_powers A B D hA hD 1 1 1 1
  have htt : rectPair T T = t 0 := by
    simpa [T, t] using rectPair_powers A B D hA hD 0 2 0 2
  have huv : rectPair U V = t 3 := by
    simpa [U, V, t] using rectPair_powers A B D hA hD 2 0 1 1
  have hvu : rectPair V U = t 3 := by
    simpa [U, V, t] using rectPair_powers A B D hA hD 1 1 2 0
  have hvt : rectPair V T = t 1 := by
    simpa [V, T, t] using rectPair_powers A B D hA hD 1 1 0 2
  have htv : rectPair T V = t 1 := by
    simpa [V, T, t] using rectPair_powers A B D hA hD 0 2 1 1
  have hut : rectPair U T = t 2 := by
    simpa [U, T, t] using rectPair_powers A B D hA hD 2 0 0 2

  have hV : frobeniusSq V = t 2 := (psd_rectPair_self V).symm.trans hvv
  have hAWsq : frobeniusSq (A * W) = t 4 + t 2 - 2 * t 3 := by
    rw [hAW, ← psd_rectPair_self (U - V), psd_rectPair_sub_sub,
      huu, huv, hvu, hvv]
    ring
  have hWDsq : frobeniusSq (W * D) = t 2 + t 0 - 2 * t 1 := by
    rw [hWD, ← psd_rectPair_self (V - T), psd_rectPair_sub_sub,
      hvv, hvt, htv, htt]
    ring
  have hmixPair : (Matrix.trace (Wᴴ * A * W * D)).re =
      rectPair (A * W) (W * D) := by
    simp only [rectPair, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hmix : (Matrix.trace (Wᴴ * A * W * D)).re =
      t 3 + t 1 - 2 * t 2 := by
    rw [hmixPair, hAW, hWD, psd_rectPair_sub_sub, huv, hut, hvv, hvt]
    ring
  have hsum :
      (∑ j ∈ Finset.range 5, Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re =
        t 0 + t 1 + t 2 + t 3 + t 4 := by
    simp only [Complex.add_re, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, t]
  rw [hsum, hV, hAWsq, hWDsq, hmix]
  ring

/-- The mixed trace is nonnegative for actual PSD diagonal blocks and
an arbitrary rectangular W. Reuse the verified p=4 PSD mixed-trace sign
and rotate the rectangular product inside the trace. -/
theorem psd_rectangular_mixed_trace_nonneg
    (A : Matrix m m ℂ) (W : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (Matrix.trace (Wᴴ * A * W * D)).re := by
  have h := gram_excess_mixed_trace_nonneg_of_diagonal_psd A W D hA hD
  have heq : (A * W) * (W * D)ᴴ = (A * W * D) * Wᴴ := by
    simp only [Matrix.conjTranspose_mul, hD.isHermitian.eq, Matrix.mul_assoc]
  rw [heq, Matrix.trace_mul_comm (A * W * D) Wᴴ] at h
  simpa only [Matrix.mul_assoc] using h

/-- Rectangular PSD bridge: Phi controls thirty times the ABD square. -/
theorem rectangular_psd_phi_ge_thirty_ABD
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    30 * frobeniusSq (A * B * D) ≤
      6 * (∑ j ∈ Finset.range 5,
        Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re := by
  have hres := rectangular_psd_residual_exact A B D hA.isHermitian hD.isHermitian
  dsimp only at hres
  have hmix := psd_rectangular_mixed_trace_nonneg A (A * B - B * D) D hA hD
  linarith only [hres, hmix, frobeniusSq_nonneg (A * (A * B - B * D)),
    frobeniusSq_nonneg ((A * B - B * D) * D)]

/-- The full real sixth-trace excess estimate. The sufficient assumption
is only PSD of the diagonal blocks; the other even coefficient is an SOS. -/
theorem diagonal_psd_block_six_excess_ge_thirty_ABD
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    30 * frobeniusSq (A * B * D) ≤
      (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
        (Matrix.trace ((diagPart A D)^6)).re -
        (Matrix.trace ((offPart B)^6)).re := by
  let X := diagPart A D
  let Y := offPart B
  have hX : X.IsHermitian := by
    change (Matrix.fromBlocks A (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) D).IsHermitian
    exact Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian
  have hY : Y.IsHermitian := by
    change (Matrix.fromBlocks (0 : Matrix m m ℂ) B Bᴴ (0 : Matrix n n ℂ)).IsHermitian
    exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl Matrix.isHermitian_zero
  have hsplit := congrArg Complex.re (block_trace_six_excess_exact A B D)
  simp only [Complex.sub_re, Complex.add_re] at hsplit
  change (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
      (Matrix.trace (X^6)).re - (Matrix.trace (Y^6)).re =
        ((3 : ℂ) * (∑ j ∈ Finset.range 5,
          Matrix.trace (Y * X^j * Y * X^(4-j)))).re +
        ((3 : ℂ) * (∑ j ∈ Finset.range 5,
          Matrix.trace (X * Y^j * X * Y^(4-j)))).re at hsplit
  have hbridge : ((3 : ℂ) * (∑ j ∈ Finset.range 5,
      Matrix.trace (Y * X^j * Y * X^(4-j)))).re =
      6 * (∑ j ∈ Finset.range 5,
        Matrix.trace (Bᴴ * A^j * B * D^(4-j))).re :=
    block_second_word_sum_rectangular_re A B D
  have htwo := rectangular_psd_phi_ge_thirty_ABD A B D hA hD
  have hsos := trace_fourth_word_gram_sos X Y hY
  rw [hX.eq] at hsos
  have hfour : 0 ≤ ((3 : ℂ) * (∑ j ∈ Finset.range 5,
      Matrix.trace (X * Y^j * X * Y^(4-j)))).re := by
    rw [hsos]
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (frobeniusSq_nonneg _))
        (mul_nonneg (by norm_num) (frobeniusSq_nonneg _)))
      (frobeniusSq_nonneg _))
  change 30 * frobeniusSq (A * B * D) ≤
    (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
      (Matrix.trace (X^6)).re - (Matrix.trace (Y^6)).re
  rw [hsplit, hbridge]
  linarith only [htwo, hfour]

/-- In particular the actual PSD block matrix satisfies the desired bound.
PSD of its two principal blocks is deduced from the genuine hypothesis. -/
theorem psd_block_six_excess_ge_thirty_ABD
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    30 * frobeniusSq (A * B * D) ≤
      (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6)).re -
        (Matrix.trace ((diagPart A D)^6)).re -
        (Matrix.trace ((offPart B)^6)).re := by
  have h11 : (Matrix.fromBlocks A B Bᴴ D).submatrix
      (Sum.inl : m → m ⊕ n) (Sum.inl : m → m ⊕ n) = A := by
    apply Matrix.ext
    intro i j
    rfl
  have h22 : (Matrix.fromBlocks A B Bᴴ D).submatrix
      (Sum.inr : n → m ⊕ n) (Sum.inr : n → m ⊕ n) = D := by
    apply Matrix.ext
    intro i j
    rfl
  have hA : A.PosSemidef := by
    rw [← h11]
    exact hH.submatrix (Sum.inl : m → m ⊕ n)
  have hD : D.PosSemidef := by
    rw [← h22]
    exact hH.submatrix (Sum.inr : n → m ⊕ n)
  exact diagonal_psd_block_six_excess_ge_thirty_ABD A B D hA hD

end
end AudenaertP6PSDSharpABD

#print axioms AudenaertP6RectangularHermitianResidual.rectPair_powers
#print axioms AudenaertP4.gram_excess_mixed_trace_nonneg_of_diagonal_psd
#print axioms AudenaertP6EvenBlockTraceSplit.block_trace_six_excess_exact
#print axioms AudenaertP6HermitianSharpABD.block_second_word_sum_rectangular_re
#print axioms AudenaertP6CommutingGramSOS.trace_fourth_word_gram_sos
#print axioms AudenaertP6PSDSharpABD.rectangular_psd_residual_exact
#print axioms AudenaertP6PSDSharpABD.psd_rectangular_mixed_trace_nonneg
#print axioms AudenaertP6PSDSharpABD.rectangular_psd_phi_ge_thirty_ABD
#print axioms AudenaertP6PSDSharpABD.diagonal_psd_block_six_excess_ge_thirty_ABD
#print axioms AudenaertP6PSDSharpABD.psd_block_six_excess_ge_thirty_ABD
