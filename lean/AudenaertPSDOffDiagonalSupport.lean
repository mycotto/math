import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block

/-!
# Off-diagonal support of a positive semidefinite block matrix

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This independent module uses the actual complex `Matrix.PosSemidef` predicate.
It proves the two kernel inclusions by extending a vector by zero, then
applies them to the columns of B or B^H. No weight or trace-gap bound is
reproved. All index types are finite; they need not be nonempty.

Validation: independently compiled on the pinned toolchain. The audits
below report only the standard Lean axioms.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace AudenaertP4

section OffDiagonalSupport

variable {m n : Type*} [Fintype m] [Fintype n]

/-- If a vector belongs to the kernel of the first diagonal block, then
it belongs to the kernel of the lower-left block. Extend it by zero and
apply the PSD zero-quadratic-form criterion to the full matrix. -/
theorem psd_block_left_kernel
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (x : m → ℂ) (hx : A *ᵥ x = 0) : Bᴴ *ᵥ x = 0 := by
  classical
  let v : m ⊕ n → ℂ := Sum.elim x (0 : n → ℂ)
  have hl : v ∘ (Sum.inl : m → m ⊕ n) = x := rfl
  have hr : v ∘ (Sum.inr : n → m ⊕ n) = 0 := rfl
  have hv : (Matrix.fromBlocks A B Bᴴ D) *ᵥ v =
      Sum.elim (0 : m → ℂ) (Bᴴ *ᵥ x) := by
    simp only [Matrix.fromBlocks_mulVec, hl, hr, hx,
      Matrix.mulVec_zero, zero_add, add_zero]
  have hquad : star v ⬝ᵥ ((Matrix.fromBlocks A B Bᴴ D) *ᵥ v) = 0 := by
    rw [hv]
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro i _
    rcases i with i | j
    · change star (x i) * (0 : ℂ) = 0
      exact mul_zero _
    · change star (0 : ℂ) * (Bᴴ *ᵥ x) j = 0
      simp
  have hk := (hH.dotProduct_mulVec_zero_iff v).mp hquad
  rw [hv] at hk
  funext j
  exact congrFun hk (Sum.inr j)

/-- The corresponding kernel inclusion for the other diagonal block. -/
theorem psd_block_right_kernel
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (y : n → ℂ) (hy : D *ᵥ y = 0) : B *ᵥ y = 0 := by
  classical
  let v : m ⊕ n → ℂ := Sum.elim (0 : m → ℂ) y
  have hl : v ∘ (Sum.inl : m → m ⊕ n) = 0 := rfl
  have hr : v ∘ (Sum.inr : n → m ⊕ n) = y := rfl
  have hv : (Matrix.fromBlocks A B Bᴴ D) *ᵥ v =
      Sum.elim (B *ᵥ y) (0 : n → ℂ) := by
    simp only [Matrix.fromBlocks_mulVec, hl, hr, hy,
      Matrix.mulVec_zero, zero_add, add_zero]
  have hquad : star v ⬝ᵥ ((Matrix.fromBlocks A B Bᴴ D) *ᵥ v) = 0 := by
    rw [hv]
    unfold dotProduct
    apply Finset.sum_eq_zero
    intro i _
    rcases i with i | j
    · change star (0 : ℂ) * (B *ᵥ y) i = 0
      simp
    · change star (y j) * (0 : ℂ) = 0
      exact mul_zero _
  have hk := (hH.dotProduct_mulVec_zero_iff v).mp hquad
  rw [hv] at hk
  funext i
  exact congrFun hk (Sum.inl i)

/-- For a PSD block matrix, AB = 0 forces B = 0. The columns of B
belong to ker A and hence to ker B^H, so B^H B = 0. -/
theorem psd_offDiagonal_eq_zero_of_AB_eq_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (hAB : A * B = 0) : B = 0 := by
  classical
  have hGram : Bᴴ * B = 0 := by
    apply Matrix.ext
    intro i j
    let x : m → ℂ := fun k => B k j
    have hx : A *ᵥ x = 0 := by
      funext k
      simpa only [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,
        Matrix.zero_apply, Pi.zero_apply, x] using
        congrArg (fun M : Matrix m n ℂ => M k j) hAB
    have hBx := psd_block_left_kernel A B D hH x hx
    simpa only [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,
      Matrix.zero_apply, Pi.zero_apply, x] using congrFun hBx i
  apply (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := B)).mp
  simp [hGram]

/-- For a PSD block matrix, BD = 0 forces B = 0. Hermiticity gives
D B^H = 0. Apply the right kernel inclusion to the columns of B^H,
obtaining B B^H = 0. -/
theorem psd_offDiagonal_eq_zero_of_BD_eq_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (hBD : B * D = 0) : B = 0 := by
  classical
  obtain ⟨_hA, _hBC, _hCB, hD⟩ :=
    Matrix.isHermitian_fromBlocks_iff.mp hH.isHermitian
  have hDB : D * Bᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul, hD.eq, Matrix.conjTranspose_zero] using
      congrArg (fun M : Matrix m n ℂ => Mᴴ) hBD
  have hGram : B * Bᴴ = 0 := by
    apply Matrix.ext
    intro i j
    let y : n → ℂ := fun k => Bᴴ k j
    have hy : D *ᵥ y = 0 := by
      funext k
      simpa only [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,
        Matrix.zero_apply, Pi.zero_apply, y] using
        congrArg (fun M : Matrix n m ℂ => M k j) hDB
    have hBy := psd_block_right_kernel A B D hH y hy
    simpa only [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,
      Matrix.zero_apply, Pi.zero_apply, y] using congrFun hBy i
  apply (Matrix.trace_mul_conjTranspose_self_eq_zero_iff (A := B)).mp
  simp [hGram]

/-- Either of the two mixed-product vanishings suffices; no assumption
on the size or invertibility of either diagonal block is needed. -/
theorem psd_offDiagonal_eq_zero_of_AB_or_BD_eq_zero
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ)
    (hH : (Matrix.fromBlocks A B Bᴴ D).PosSemidef)
    (h : A * B = 0 ∨ B * D = 0) : B = 0 := by
  rcases h with hAB | hBD
  · exact psd_offDiagonal_eq_zero_of_AB_eq_zero A B D hH hAB
  · exact psd_offDiagonal_eq_zero_of_BD_eq_zero A B D hH hBD

end OffDiagonalSupport

end AudenaertP4

#print axioms Matrix.PosSemidef.dotProduct_mulVec_zero_iff
#print axioms Matrix.trace_conjTranspose_mul_self_eq_zero_iff
#print axioms Matrix.trace_mul_conjTranspose_self_eq_zero_iff
#print axioms AudenaertP4.psd_block_left_kernel
#print axioms AudenaertP4.psd_block_right_kernel
#print axioms AudenaertP4.psd_offDiagonal_eq_zero_of_AB_eq_zero
#print axioms AudenaertP4.psd_offDiagonal_eq_zero_of_BD_eq_zero
#print axioms AudenaertP4.psd_offDiagonal_eq_zero_of_AB_or_BD_eq_zero
