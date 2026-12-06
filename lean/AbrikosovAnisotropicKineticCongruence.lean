import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# Anisotropic kinetic congruence (Abrikosov, Section 12)

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

For a real 2-by-2 matrix S and a complex two-component vector v, the
squared Euclidean length of S^T v equals the real part of v^* (S S^T) v.
Both matrix actions use the entrywise inclusion of the real matrices into
complex matrices. No symmetry, positive definiteness, or invertibility of S
is needed. This is a pointwise algebraic statement only, not a derivative,
change-of-variables, or variational comparison theorem.

The pinned Mathlib declaration signatures were checked against their source.
The commands at the end audit the exported declarations.
-/

open scoped BigOperators ComplexConjugate

noncomputable section

namespace Abrikosov

/-- Entrywise inclusion of an actual real 2-by-2 matrix into complex matrices. -/
def kineticComplexMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  M.map Complex.ofReal

@[simp] theorem kineticComplexMatrix_apply
    (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    kineticComplexMatrix M i j = (M i j : ℂ) := by
  rfl

/-- Pointwise squared-norm identity with K defined by the real product S S^T.
The complex quadratic form uses conjugation in its first slot. -/
theorem anisotropic_kinetic_congruence_mul_transpose
    (S : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℂ) :
    (∑ i : Fin 2, ‖(Matrix.mulVec (kineticComplexMatrix S.transpose) v) i‖ ^ 2) =
      (∑ i : Fin 2, conj (v i) *
        (Matrix.mulVec (kineticComplexMatrix (S * S.transpose)) v) i).re := by
  -- Expand the actual two-dimensional matrix actions and the complex norm.
  simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    kineticComplexMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im] <;> ring

/-- Requested form with an independently named real matrix K and the exact
factorization K = S S^T. No kinetic identity is supplied as an assumption. -/
theorem anisotropic_kinetic_congruence
    (S K : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℂ)
    (hK : K = S * S.transpose) :
    (∑ i : Fin 2, ‖(Matrix.mulVec (kineticComplexMatrix S.transpose) v) i‖ ^ 2) =
      (∑ i : Fin 2, conj (v i) *
        (Matrix.mulVec (kineticComplexMatrix K) v) i).re := by
  rw [hK]
  exact anisotropic_kinetic_congruence_mul_transpose S v

end Abrikosov

#print axioms Abrikosov.kineticComplexMatrix_apply
#print axioms Abrikosov.anisotropic_kinetic_congruence_mul_transpose
#print axioms Abrikosov.anisotropic_kinetic_congruence
