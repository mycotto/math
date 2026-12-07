import AudenaertP6TraceWordCoefficients

/-!
# Audenaert p = 6: even block trace and exact coefficient splitting

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Dependency: the original AudenaertP6TraceWordCoefficients.lean, including
its actual polynomial pencil, evaluation theorem, and two/four coefficients.

For X = diag(A,D), Y = offdiag(B,Bᴴ), the sign matrix diag(I,-I)
conjugates the polynomial pencil at s to the pencil at -s. Thus its
sixth trace polynomial is even. We explicitly control the constant,
sixth and higher coefficients, and reuse the two/four coefficient theorems.
The identities actually hold without Hermiticity of A,D, so no extra
structural hypothesis is needed. In particular they apply to Hermitian H.
Empty index types are allowed. No positivity or norm inequality is asserted.

Status: source-level proof, not compiled in the delivery environment.
The audit commands at the end have not been executed by Lean here.
-/

open scoped BigOperators Matrix

namespace AudenaertP6EvenBlockTraceSplit

open AudenaertP6TraceWordCoefficients

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The actual diagonal part of the block matrix. -/
def diagPart (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    Matrix (m ⊕ n) (m ⊕ n) ℂ := Matrix.fromBlocks A 0 0 D

/-- The actual off-diagonal part, with the genuine conjugate transpose. -/
def offPart (B : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks 0 B Bᴴ 0

private theorem diagPart_add_offPart (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (D : Matrix n n ℂ) : diagPart A D + offPart B = Matrix.fromBlocks A B Bᴴ D := by
  simp only [diagPart, offPart, Matrix.fromBlocks_add, add_zero, zero_add]

/-- The involutive sign matrix works over the polynomial coefficient ring. -/
private def blockSign (R : Type*) [Ring R] : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks (1 : Matrix m m R) 0 0 (-1 : Matrix n n R)

private theorem blockSign_sq (R : Type*) [Ring R] :
    (blockSign R : Matrix (m ⊕ n) (m ⊕ n) R) * blockSign R = 1 := by
  simp [blockSign, Matrix.fromBlocks_multiply]

private theorem blockSign_conjugates {R : Type*} [Ring R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    blockSign R * Matrix.fromBlocks A B C D * blockSign R =
      Matrix.fromBlocks A (-B) (-C) D := by
  simp [blockSign, Matrix.fromBlocks_multiply]

/-- Conjugation by an involution commutes with powers, in the actual
matrix ring (no commutation between the matrix and the involution). -/
private theorem involution_conj_pow {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (S P : Matrix ι ι R) (hS : S * S = 1) (d : ℕ) :
    (S * P * S)^d = S * P^d * S := by
  induction d with
  | zero => simpa only [pow_zero, mul_one] using hS.symm
  | succ d ih =>
    calc
      (S * P * S)^(d+1) = (S * P * S)^d * (S * P * S) := pow_succ _ _
      _ = (S * P^d * S) * (S * P * S) := by rw [ih]
      _ = S * (P^d * ((S * S) * P)) * S := by simp only [Matrix.mul_assoc]
      _ = S * P^(d+1) * S := by rw [hS, one_mul, pow_succ]

/-- The actual polynomial trace is invariant under substitution s ↦ -s.
The proof is block-sign conjugation over Polynomial ℂ, not just an equality
at finitely many evaluation points. -/
theorem block_trace_six_polynomial_even
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    (traceSixPolynomial (diagPart A D) (offPart B)).comp (-Polynomial.X) =
      traceSixPolynomial (diagPart A D) (offPart B) := by
  let P := traceWordPencil (diagPart A D) (offPart B)
  let σ : Polynomial ℂ →+* Polynomial ℂ := Polynomial.compRingHom (-Polynomial.X)
  let S : Matrix (m ⊕ n) (m ⊕ n) (Polynomial ℂ) := blockSign (Polynomial ℂ)
  let Ap : Matrix m m (Polynomial ℂ) := fun i j => Polynomial.C (A i j)
  let Bp : Matrix m n (Polynomial ℂ) := fun i j => Polynomial.C (B i j) * Polynomial.X
  let Cp : Matrix n m (Polynomial ℂ) := fun i j => Polynomial.C (Bᴴ i j) * Polynomial.X
  let Dp : Matrix n n (Polynomial ℂ) := fun i j => Polynomial.C (D i j)
  have hP : P = Matrix.fromBlocks Ap Bp Cp Dp := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [P, traceWordPencil, diagPart, offPart, Ap, Bp, Cp, Dp, Matrix.fromBlocks]
  have hmap : P.map σ = Matrix.fromBlocks Ap (-Bp) (-Cp) Dp := by
    rw [hP, Matrix.fromBlocks_map]
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [σ, Polynomial.mul_comp, Ap, Bp, Cp, Dp, Matrix.map, Matrix.neg_apply, Matrix.fromBlocks, Pi.neg_apply] <;> rfl
  have hconj : P.map σ = S * P * S := by
    rw [hmap, hP]
    exact (blockSign_conjugates Ap Bp Cp Dp).symm
  have hSS : S * S = 1 := blockSign_sq (Polynomial ℂ)
  change σ (Matrix.trace (P^6)) = Matrix.trace (P^6)
  calc
    σ (Matrix.trace (P^6)) = Matrix.trace ((P^6).map σ) :=
      AddMonoidHom.map_trace σ _
    _ = Matrix.trace ((P.map σ)^6) := by rw [Matrix.map_pow]
    _ = Matrix.trace (S * P^6 * S) := by
      rw [hconj, involution_conj_pow S P hSS 6]
    _ = Matrix.trace (S * S * P^6) := Matrix.trace_mul_cycle S (P^6) S
    _ = Matrix.trace (P^6) := by rw [hSS, one_mul]

/-- Coefficients of a genuine scalar polynomial after substituting -X. -/
private theorem coeff_comp_neg_indeterminate (p : Polynomial ℂ) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℂ)^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq,
      Polynomial.coeff_add, mul_add]
  | monomial j a =>
    have hneg : -(Polynomial.X : Polynomial ℂ) =
        Polynomial.C (-1 : ℂ) * Polynomial.X := by simp
    have hpow : (-(Polynomial.X : Polynomial ℂ))^j =
        Polynomial.C ((-1 : ℂ)^j) * Polynomial.X^j := by
      rw [hneg, mul_pow, ← map_pow]
    rw [Polynomial.monomial_comp, hpow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = j
    · subst k
      simp [mul_comm]
    · simp [h, Ne.symm h]

/-- Every odd coefficient vanishes, not merely the three odd coefficients
needed in degree six. -/
theorem block_trace_six_odd_coeff_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (k : ℕ) (hk : Odd k) :
    (traceSixPolynomial (diagPart A D) (offPart B)).coeff k = 0 := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff k)
    (block_trace_six_polynomial_even A B D)
  change ((traceSixPolynomial (diagPart A D) (offPart B)).comp
    (-Polynomial.X)).coeff k = (traceSixPolynomial (diagPart A D) (offPart B)).coeff k at h
  rw [coeff_comp_neg_indeterminate, hk.neg_one_pow, neg_one_mul] at h
  have htwo : (2 : ℂ) * (traceSixPolynomial (diagPart A D) (offPart B)).coeff k = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

-- The old two/four coefficient declarations are public; their internal
-- coefficient matrices are private. Only the end coefficients and the
-- vanishing above the degree bound are needed here.
section EndCoefficients

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def entryCoeff (P : Matrix ι ι (Polynomial ℂ)) (k : ℕ) : Matrix ι ι ℂ :=
  fun i j => (P i j).coeff k

private theorem trace_entryCoeff (P : Matrix ι ι (Polynomial ℂ)) (k : ℕ) :
    (Matrix.trace P).coeff k = Matrix.trace (entryCoeff P k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Polynomial.finsetSum_coeff, entryCoeff]

private theorem entryCoeff_one_zero :
    entryCoeff (1 : Matrix ι ι (Polynomial ℂ)) 0 = (1 : Matrix ι ι ℂ) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [entryCoeff, Matrix.one_apply, hij]

private theorem entryCoeff_one_succ (k : ℕ) :
    entryCoeff (1 : Matrix ι ι (Polynomial ℂ)) (k+1) = (0 : Matrix ι ι ℂ) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [entryCoeff, Matrix.one_apply, hij, Polynomial.coeff_one]

private theorem entryCoeff_mul_pencil_zero
    (P : Matrix ι ι (Polynomial ℂ)) (X Y : Matrix ι ι ℂ) :
    entryCoeff (P * traceWordPencil X Y) 0 = entryCoeff P 0 * X := by
  apply Matrix.ext
  intro i j
  simp only [entryCoeff, traceWordPencil, Matrix.mul_apply,
    Polynomial.finsetSum_coeff, mul_add, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C, add_zero]

private theorem entryCoeff_mul_pencil_succ
    (P : Matrix ι ι (Polynomial ℂ)) (X Y : Matrix ι ι ℂ) (k : ℕ) :
    entryCoeff (P * traceWordPencil X Y) (k+1) =
      entryCoeff P (k+1) * X + entryCoeff P k * Y := by
  apply Matrix.ext
  intro i j
  simp only [entryCoeff, traceWordPencil, Matrix.mul_apply, Matrix.add_apply,
    Polynomial.finsetSum_coeff, mul_add, ← mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Finset.sum_add_distrib]

private theorem entryCoeff_pow_zero (X Y : Matrix ι ι ℂ) (d : ℕ) :
    entryCoeff ((traceWordPencil X Y)^d) 0 = X^d := by
  induction d with
  | zero => simpa only [pow_zero] using (entryCoeff_one_zero (ι := ι))
  | succ d ih =>
    rw [pow_succ, entryCoeff_mul_pencil_zero, ih, pow_succ]

private theorem entryCoeff_pow_top_and_above (X Y : Matrix ι ι ℂ) (d : ℕ) :
    entryCoeff ((traceWordPencil X Y)^d) d = Y^d ∧
      ∀ k : ℕ, d < k → entryCoeff ((traceWordPencil X Y)^d) k = 0 := by
  induction d with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa only [pow_zero] using (entryCoeff_one_zero (ι := ι))
    · intro k hk
      cases k with
      | zero => omega
      | succ k => simpa only [pow_zero] using (entryCoeff_one_succ (ι := ι) k)
  | succ d ih =>
    refine ⟨?_, ?_⟩
    · rw [pow_succ, entryCoeff_mul_pencil_succ,
        ih.2 (d+1) (Nat.lt_succ_self d), ih.1, zero_mul, zero_add, pow_succ]
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [pow_succ, entryCoeff_mul_pencil_succ,
          ih.2 (k+1) (by omega), ih.2 k (by omega), zero_mul, zero_mul, add_zero]

private theorem trace_six_coeff_zero (X Y : Matrix ι ι ℂ) :
    (traceSixPolynomial X Y).coeff 0 = Matrix.trace (X^6) := by
  rw [traceSixPolynomial, trace_entryCoeff, entryCoeff_pow_zero]

private theorem trace_six_coeff_six (X Y : Matrix ι ι ℂ) :
    (traceSixPolynomial X Y).coeff 6 = Matrix.trace (Y^6) := by
  rw [traceSixPolynomial, trace_entryCoeff, (entryCoeff_pow_top_and_above X Y 6).1]

private theorem trace_six_coeff_above (X Y : Matrix ι ι ℂ) (k : ℕ) (hk : 6 < k) :
    (traceSixPolynomial X Y).coeff k = 0 := by
  rw [traceSixPolynomial, trace_entryCoeff, (entryCoeff_pow_top_and_above X Y 6).2 k hk,
    Matrix.trace_zero]

end EndCoefficients

set_option maxHeartbeats 2000000 in
/-- All coefficients of the actual even sixth-trace polynomial. Its middle
coefficients are taken from the previous module, not recomputed here. -/
theorem block_trace_six_polynomial_expansion
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    let X := diagPart A D
    let Y := offPart B
    traceSixPolynomial X Y =
      Polynomial.C (Matrix.trace (X^6)) +
      Polynomial.C (3 * ∑ j ∈ Finset.range 5,
        Matrix.trace (Y * X^j * Y * X^(4-j))) * Polynomial.X^2 +
      Polynomial.C (3 * ∑ j ∈ Finset.range 5,
        Matrix.trace (X * Y^j * X * Y^(4-j))) * Polynomial.X^4 +
      Polynomial.C (Matrix.trace (Y^6)) * Polynomial.X^6 := by
  dsimp only
  let X := diagPart A D
  let Y := offPart B
  have h0 := trace_six_coeff_zero X Y
  have h1 : (traceSixPolynomial X Y).coeff 1 = 0 :=
    block_trace_six_odd_coeff_zero A B D 1 ⟨0, by decide⟩
  have h2 := trace_six_coeff_two X Y
  have h3 : (traceSixPolynomial X Y).coeff 3 = 0 :=
    block_trace_six_odd_coeff_zero A B D 3 ⟨1, by decide⟩
  have h4 := trace_six_coeff_four X Y
  have h5 : (traceSixPolynomial X Y).coeff 5 = 0 :=
    block_trace_six_odd_coeff_zero A B D 5 ⟨2, by decide⟩
  have h6 := trace_six_coeff_six X Y
  -- Keep the local X,Y in the goal, so the seven equalities match exactly.
  change traceSixPolynomial X Y =
      Polynomial.C (Matrix.trace (X^6)) +
      Polynomial.C (3 * ∑ j ∈ Finset.range 5,
        Matrix.trace (Y * X^j * Y * X^(4-j))) * Polynomial.X^2 +
      Polynomial.C (3 * ∑ j ∈ Finset.range 5,
        Matrix.trace (X * Y^j * X * Y^(4-j))) * Polynomial.X^4 +
      Polynomial.C (Matrix.trace (Y^6)) * Polynomial.X^6
  apply Polynomial.ext
  intro k
  by_cases hk : k ≤ 6
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    interval_cases k <;> simp [h0, h1, h2, h3, h4, h5, h6]
  · rw [trace_six_coeff_above X Y k (by omega)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X_pow, if_neg (show k ≠ 0 by omega),
      if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 4 by omega),
      if_neg (show k ≠ 6 by omega), add_zero]

/-- Exact complex-trace excess E₆: only the two middle even coefficients
remain. In the Hermitian case these traces are real, but real-part
conversion is unnecessary for the exact complex identity. -/
theorem block_trace_six_excess_exact
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) :
    let X := diagPart A D
    let Y := offPart B
    Matrix.trace ((Matrix.fromBlocks A B Bᴴ D)^6) -
      Matrix.trace (X^6) - Matrix.trace (Y^6) =
      3 * ∑ j ∈ Finset.range 5, Matrix.trace (Y * X^j * Y * X^(4-j)) +
      3 * ∑ j ∈ Finset.range 5, Matrix.trace (X * Y^j * X * Y^(4-j)) := by
  dsimp only
  have h := congrArg (fun p : Polynomial ℂ => p.eval 1)
    (block_trace_six_polynomial_expansion A B D)
  simp only [traceSixPolynomial_eval, one_smul, Polynomial.eval_add,
    Polynomial.eval_C_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one] at h
  rw [diagPart_add_offPart] at h
  rw [h]
  ring

end
end AudenaertP6EvenBlockTraceSplit

#print axioms AudenaertP6TraceWordCoefficients.trace_six_coeff_two
#print axioms AudenaertP6TraceWordCoefficients.trace_six_coeff_four
#print axioms AudenaertP6EvenBlockTraceSplit.block_trace_six_polynomial_even
#print axioms AudenaertP6EvenBlockTraceSplit.block_trace_six_odd_coeff_zero
#print axioms AudenaertP6EvenBlockTraceSplit.block_trace_six_polynomial_expansion
#print axioms AudenaertP6EvenBlockTraceSplit.block_trace_six_excess_exact
