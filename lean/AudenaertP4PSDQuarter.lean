import AudenaertP4GramExcessSharp
import Mathlib.Analysis.Matrix.Order

/-!
# Audenaert p = 4: sharp quarter bound under positive semidefiniteness

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the upstream local imports before checking this file.
The existing excess, exact expansion, Frobenius definition, and real
one-by-one evaluation lemma are reused. The PSD hypothesis is on the
actual complex block matrix, not on an assumed mixed trace inequality.
The final sharpness result exhibits actual rank-one PSD block matrices.
Status: independently compiled and axiom-audited with the pinned toolchain.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP4

noncomputable section

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Polarization of the existing Frobenius square, with a rectangular
mixed trace. No positivity or Hermiticity is required for this identity. -/
theorem frobeniusSq_add_rectangular_mixed_trace
    (X Y : Matrix m n ℂ) :
    frobeniusSq (X + Y) = frobeniusSq X + frobeniusSq Y +
      2 * (Matrix.trace (X * Yᴴ)).re := by
  have hconj : Matrix.trace (Y * Xᴴ) = star (Matrix.trace (X * Yᴴ)) := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hre : (Matrix.trace (Y * Xᴴ)).re = (Matrix.trace (X * Yᴴ)).re := by
    simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re hconj
  calc
    frobeniusSq (X + Y) = (Matrix.trace ((X + Y) * (X + Y)ᴴ)).re :=
      (re_trace_mul_adjoint (X + Y)).symm
    _ = frobeniusSq X + frobeniusSq Y + 2 * (Matrix.trace (X * Yᴴ)).re := by
      simp only [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.trace_add, Complex.add_re, re_trace_mul_adjoint, hre]
      ring

/-- Algebraic bridge: a nonnegative mixed trace improves the previous
Hermitian estimate to a quarter. This conditional lemma is not the PSD
statement; the required mixed-trace sign is proved independently below. -/
theorem mixed_frobeniusSq_le_quarter_of_mixed_trace_nonneg
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).IsHermitian)
    (hmix : 0 ≤ (Matrix.trace ((A * B) * (B * D)ᴴ)).re) :
    frobeniusSq (A * B) ≤ diagonalBlockGramExcess A B D / 4 := by
  have hex := diagonal_block_gram_excess_exact A B D hH
  have hadd := frobeniusSq_add_rectangular_mixed_trace (A * B) (B * D)
  linarith only [hex, hadd, hmix, frobeniusSq_nonneg (B * D)]

/-- The real trace of a product of two PSD matrices is nonnegative.
The product itself need not be Hermitian. Factor A = S^H S using
Mathlib's C-star positivity theorem, cycle the trace, and use PSD congruence. -/
private theorem quarter_trace_mul_psd_nonneg [DecidableEq m]
    (A C : Matrix m m ℂ) (hA : A.PosSemidef) (hC : C.PosSemidef) :
    0 ≤ (Matrix.trace (A * C)).re := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hS' : A = Sᴴ * S := by
    simpa only [Matrix.star_eq_conjTranspose] using hS
  have hPSD : (S * C * Sᴴ).PosSemidef := hC.mul_mul_conjTranspose_same S
  have htrace : Matrix.trace (A * C) = Matrix.trace (S * C * Sᴴ) := by
    rw [hS']
    exact (Matrix.trace_mul_cycle S C Sᴴ).symm
  rw [htrace]
  exact (Complex.nonneg_iff.mp hPSD.trace_nonneg).1

/-- Derive the mixed-trace sign from positive semidefiniteness of the two
actual diagonal blocks. No commutation between A and B D B^H is assumed. -/
theorem gram_excess_mixed_trace_nonneg_of_diagonal_psd
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (Matrix.trace ((A * B) * (B * D)ᴴ)).re := by
  have hC : (B * D * Bᴴ).PosSemidef := hD.mul_mul_conjTranspose_same B
  have hmat : (A * B) * (B * D)ᴴ = A * (B * D * Bᴴ) := by
    simp only [Matrix.conjTranspose_mul, hD.isHermitian.eq, Matrix.mul_assoc]
  rw [hmat]
  exact quarter_trace_mul_psd_nonneg A (B * D * Bᴴ) hA hC

/-- The requested PSD quarter estimate, with the sole structural hypothesis
that the full block matrix is positive semidefinite. -/
theorem mixed_frobeniusSq_le_quarter_gram_excess_of_psd
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    frobeniusSq (A * B) ≤ diagonalBlockGramExcess A B D / 4 := by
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
  exact mixed_frobeniusSq_le_quarter_of_mixed_trace_nonneg A B D hH.isHermitian
    (gram_excess_mixed_trace_nonneg_of_diagonal_psd A B D hA hD)

/-- The prescribed 1-by-1 family is genuinely PSD: the full 2-by-2 matrix
is v v^H with v = (sqrt s, 1 / sqrt s). The scalar blocks use the
existing `gramExcessRealBlock` definition. -/
theorem gram_excess_quarter_family_psd (s : ℝ) (hs : 0 < s) :
    (Matrix.fromBlocks (gramExcessRealBlock s)
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ
      (gramExcessRealBlock (1 / s))).PosSemidef := by
  let r : ℝ := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hr2 : r * r = s := by
    simpa only [r, pow_two] using Real.sq_sqrt hs.le
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
  have hir : r⁻¹ * r = 1 := by rw [mul_comm, hri]
  have hii : r⁻¹ * r⁻¹ = 1 / s := by
    calc
      r⁻¹ * r⁻¹ = (r * r)⁻¹ := by field_simp [ne_of_gt hr] <;> ring
      _ = 1 / s := by rw [hr2, one_div]
  let v : Fin 1 ⊕ Fin 1 → ℂ :=
    Sum.elim (fun _ => (r : ℂ)) (fun _ => ((r⁻¹ : ℝ) : ℂ))
  have hmat : Matrix.fromBlocks (gramExcessRealBlock s)
      (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ
      (gramExcessRealBlock (1 / s)) = Matrix.vecMulVec v (star v) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change (s : ℂ) = (r : ℂ) * star (r : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hr2]
    · change (1 : Matrix (Fin 1) (Fin 1) ℂ) i j =
        (r : ℂ) * star ((r⁻¹ : ℝ) : ℂ)
      have hij : i = j := Subsingleton.elim _ _
      have hone : (1 : Matrix (Fin 1) (Fin 1) ℂ) i j = 1 := by
        simp [Matrix.one_apply, hij]
      rw [hone, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        hri, Complex.ofReal_one]
    · change ((1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) i j =
        ((r⁻¹ : ℝ) : ℂ) * star (r : ℂ)
      have hij : i = j := Subsingleton.elim _ _
      have hone : ((1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) i j = 1 := by
        simp [Matrix.conjTranspose_apply, Matrix.one_apply, hij]
      rw [hone, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        hir, Complex.ofReal_one]
    · change ((1 / s : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) * star ((r⁻¹ : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hii]
  rw [hmat]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- Exact excess and mixed norm for every positive member of the family.
The excess is strictly positive, and is the original fourth-trace excess. -/
theorem gram_excess_quarter_family_values (s : ℝ) (hs : 0 < s) :
    let A := gramExcessRealBlock s
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D := gramExcessRealBlock (1 / s)
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
      diagonalBlockGramExcess A B D = 4 * (s^2 + 1 + (1 / s)^2) ∧
      frobeniusSq (A * B) = s^2 ∧ 0 < diagonalBlockGramExcess A B D := by
  dsimp only
  have hv := gram_excess_real_one_by_one_values s (1 / s)
  dsimp only at hv
  have hmul : s * (1 / s) = 1 := by field_simp [ne_of_gt hs] <;> ring
  have he : diagonalBlockGramExcess (gramExcessRealBlock s)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (gramExcessRealBlock (1 / s)) =
      4 * (s^2 + 1 + (1 / s)^2) := by
    rw [hv.1]
    calc
      _ = 4 * (s^2 + s * (1 / s) + (1 / s)^2) := by ring
      _ = _ := by rw [hmul]
  refine ⟨gram_excess_quarter_family_psd s hs, he, hv.2.1, ?_⟩
  rw [he]
  positivity

/-- Sharpness as a quantified counterexample to every smaller coefficient.
For c < 1/4 choose t = max c 0 and s = 1 + 8t/(1-4t).
This is an actual positive parameter, not an appeal to a numerical limit.
For s >= 1 the excess is <= 4s^2 + 8, and (1-4t)s^2 > 8t. -/
theorem gram_excess_psd_quarter_optimal (c : ℝ) (hc : c < 1 / 4) :
    ∃ s : ℝ, 0 < s ∧
      let A := gramExcessRealBlock s
      let B : Matrix (Fin 1) (Fin 1) ℂ := 1
      let D := gramExcessRealBlock (1 / s)
      (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧
        0 < diagonalBlockGramExcess A B D ∧
        c * diagonalBlockGramExcess A B D < frobeniusSq (A * B) := by
  let t : ℝ := max c 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have hct : c ≤ t := le_max_left _ _
  have ht : t < 1 / 4 := by
    change max c 0 < (1 / 4 : ℝ)
    exact max_lt hc (by norm_num)
  have hden : 0 < 1 - 4 * t := by linarith only [ht]
  let s : ℝ := 1 + 8 * t / (1 - 4 * t)
  have hs1 : 1 ≤ s := by
    dsimp only [s]
    linarith only [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) ht0) hden.le]
  have hs : 0 < s := by linarith only [hs1]
  have hss : s ≤ s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) hs.le]
  have hbig : 8 * t < (1 - 4 * t) * s := by
    calc
      8 * t < 8 * t + (1 - 4 * t) := by linarith only [hden]
      _ = (1 - 4 * t) * s := by
        dsimp only [s]
        rw [mul_add, mul_one]
        have he : (1 - 4 * t) * (8 * t / (1 - 4 * t)) = 8 * t := by
          rw [mul_comm (1 - 4 * t), div_mul_cancel₀ _ (ne_of_gt hden)]
        rw [he]
        ring
  have hbig2 : 8 * t < (1 - 4 * t) * s^2 :=
    hbig.trans_le (mul_le_mul_of_nonneg_left hss hden.le)
  have hi : 1 / s ≤ 1 := (div_le_iff₀ hs).2 (by simpa only [one_mul] using hs1)
  have hi0 : 0 ≤ 1 / s := div_nonneg zero_le_one hs.le
  have hi2 : (1 / s)^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hi0 zero_le_one).2 hi
  have hv := gram_excess_quarter_family_values s hs
  dsimp only at hv
  let A := gramExcessRealBlock s
  let B : Matrix (Fin 1) (Fin 1) ℂ := 1
  let D := gramExcessRealBlock (1 / s)
  let E := diagonalBlockGramExcess A B D
  have hE : E = 4 * (s^2 + 1 + (1 / s)^2) := hv.2.1
  have hEpos : 0 < E := hv.2.2.2
  have hbound : E ≤ 4 * s^2 + 8 := by linarith only [hE, hi2]
  refine ⟨s, hs, hv.1, hEpos, ?_⟩
  change c * E < frobeniusSq (A * B)
  calc
    c * E ≤ t * E := mul_le_mul_of_nonneg_right hct hEpos.le
    _ ≤ t * (4 * s^2 + 8) := mul_le_mul_of_nonneg_left hbound ht0
    _ < s^2 := by nlinarith only [hbig2]
    _ = frobeniusSq (A * B) := hv.2.2.1.symm

#print axioms frobeniusSq_add_rectangular_mixed_trace
#print axioms mixed_frobeniusSq_le_quarter_of_mixed_trace_nonneg
#print axioms quarter_trace_mul_psd_nonneg
#print axioms gram_excess_mixed_trace_nonneg_of_diagonal_psd
#print axioms mixed_frobeniusSq_le_quarter_gram_excess_of_psd
#print axioms gram_excess_quarter_family_psd
#print axioms gram_excess_quarter_family_values
#print axioms gram_excess_psd_quarter_optimal

end
end AudenaertP4
