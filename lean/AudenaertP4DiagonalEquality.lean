import AudenaertP4DiagonalBlocks

/-! Equality for Hermitian diagonal-block fourth-trace compression. -/

open scoped Matrix BigOperators

namespace AudenaertP4

section DiagonalEquality

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Entrywise squared Frobenius norm, used only as the common interface. -/
private noncomputable def p4EqualityFrobSq
    {r c : Type*} [Fintype r] [Fintype c] (M : Matrix r c ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (M i j)

/-- Reuse the original nonnegativity theorem. Adapt the spelling if needed. -/
private theorem p4EqualityFrobSq_nonneg
    {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] [DecidableEq c] (M : Matrix r c ℂ) :
    0 ≤ p4EqualityFrobSq M := by
  exact frobeniusSq_nonneg M

/-- A finite nonnegative sum of squared moduli is zero only entrywise. -/
private theorem p4Equality_entry_zero_of_sum_zero
    {ι : Type*} [Fintype ι] (f : ι → ℂ)
    (h : (∑ k, Complex.normSq (f k)) = 0) (j : ι) : f j = 0 := by
  classical
  have hj : Complex.normSq (f j) ≤ ∑ k, Complex.normSq (f k) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (f k))
      (Finset.mem_univ j)
  rw [h] at hj
  exact Complex.normSq_eq_zero.mp
    (le_antisymm hj (Complex.normSq_nonneg (f j)))

/-- Vanishing of the squared Frobenius norm implies the actual matrix is zero. -/
private theorem p4Equality_matrix_zero_of_frob_zero
    {r c : Type*} [Fintype r] [Fintype c] (M : Matrix r c ℂ)
    (h : p4EqualityFrobSq M = 0) : M = 0 := by
  classical
  unfold p4EqualityFrobSq at h
  apply Matrix.ext
  intro i j
  have hrow_nonneg (k : r) : 0 ≤ ∑ l, Complex.normSq (M k l) :=
    Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg (M k l))
  have hrow_le : (∑ l, Complex.normSq (M i l)) ≤
      ∑ k, ∑ l, Complex.normSq (M k l) :=
    Finset.single_le_sum (fun k _ => hrow_nonneg k) (Finset.mem_univ i)
  rw [h] at hrow_le
  have hrow : (∑ l, Complex.normSq (M i l)) = 0 :=
    le_antisymm hrow_le (hrow_nonneg i)
  simpa only [Matrix.zero_apply] using
    p4Equality_entry_zero_of_sum_zero (fun l => M i l) hrow j

/-- The real part of a diagonal entry of BBᴴ is the squared row norm. -/
private theorem p4Equality_gram_diag
    {r c : Type*} [Fintype c] (B : Matrix r c ℂ) (i : r) :
    ((B * Bᴴ) i i).re = ∑ j, Complex.normSq (B i j) := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  change Complex.reAddGroupHom (∑ j, B i j * star (B i j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (B i j * star (B i j)).re = Complex.normSq (B i j)
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- No rank, positive definiteness, or nonempty-index hypothesis is needed. -/
theorem diagonal_equality_B_zero_of_BBstar_zero
    {r c : Type*} [Fintype c] (B : Matrix r c ℂ)
    (h : B * Bᴴ = 0) : B = 0 := by
  classical
  apply Matrix.ext
  intro i j
  have hd : ((B * Bᴴ) i i).re = 0 := by rw [h]; simp
  rw [p4Equality_gram_diag B i] at hd
  simpa only [Matrix.zero_apply] using
    p4Equality_entry_zero_of_sum_zero (fun l => B i l) hd j

/-- Adapter for the original exact identity; only the interface may need editing.
The canonical five-term expression is the expansion of the two squared diagonal
blocks of H² and the two off-diagonal blocks. -/
private theorem p4Equality_exact_bridge
    {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] [DecidableEq c]
    (A : Matrix r r ℂ) (B : Matrix r c ℂ) (D : Matrix c c ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re =
      (Matrix.trace (A ^ 4)).re + (Matrix.trace (D ^ 4)).re +
      p4EqualityFrobSq (B * Bᴴ) + p4EqualityFrobSq (Bᴴ * B) +
      2 * p4EqualityFrobSq (A * B) + 2 * p4EqualityFrobSq (B * D) +
      2 * p4EqualityFrobSq (A * B + B * D) := by
  exact diagonal_block_exact A B D hA hD

/-- Equality holds precisely when the complex off-diagonal block vanishes.
The two square blocks are Hermitian, not necessarily PSD. Rectangular B and
arbitrary finite index types (including empty ones) are allowed. -/
theorem diagonal_block_eq_iff
    {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] [DecidableEq c]
    (A : Matrix r r ℂ) (B : Matrix r c ℂ) (D : Matrix c c ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (Matrix.trace ((Matrix.fromBlocks A B Bᴴ D) ^ 4)).re =
      (Matrix.trace (A ^ 4)).re + (Matrix.trace (D ^ 4)).re ↔ B = 0 := by
  have hexact := p4Equality_exact_bridge A B D hA hD
  constructor
  · intro heq
    have h₁ := p4EqualityFrobSq_nonneg (B * Bᴴ)
    have h₂ := p4EqualityFrobSq_nonneg (Bᴴ * B)
    have h₃ := p4EqualityFrobSq_nonneg (A * B)
    have h₄ := p4EqualityFrobSq_nonneg (B * D)
    have h₅ := p4EqualityFrobSq_nonneg (A * B + B * D)
    have hzero : p4EqualityFrobSq (B * Bᴴ) = 0 := by
      linarith only [hexact, heq, h₁, h₂, h₃, h₄, h₅]
    have hgram : B * Bᴴ = 0 :=
      p4Equality_matrix_zero_of_frob_zero (B * Bᴴ) hzero
    exact diagonal_equality_B_zero_of_BBstar_zero B hgram
  · intro hB
    subst B
    simpa [p4EqualityFrobSq] using hexact

end DiagonalEquality
end AudenaertP4

#check AudenaertP4.diagonal_block_exact
#print axioms AudenaertP4.diagonal_block_exact
#print axioms AudenaertP4.diagonal_equality_B_zero_of_BBstar_zero
#print axioms AudenaertP4.diagonal_block_eq_iff
