import Mathlib

/-!
# Algebra for the planar anisotropic change of coordinates

Abrikosov, Section 12, Theorem 12.1 (algebraic part only).
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The convention for the curl component is entry (1,0) minus entry (0,1),
with zero-based indices. All matrices below are actual real 2-by-2 matrices.
The two identities are purely algebraic: no symmetry, positivity or
invertibility of the matrix S is needed for the first identity. The second
identity requires only a nonzero scaling factor.

No chain rule for fields, change of variables for integrals, variational
comparison, or minimizer classification is asserted here.
The commands at the end audit the two declarations.
-/

namespace Abrikosov

/-- The planar curl component transforms by the determinant under
congruence by a real 2-by-2 matrix. In particular, this is valid even
when the matrix is singular or reverses orientation. -/
theorem anisotropic_curl_algebra (S D : Matrix (Fin 2) (Fin 2) ℝ) :
    (S.transpose * D * S) 1 0 - (S.transpose * D * S) 0 1 =
      S.det * (D 1 0 - D 0 1) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.det_fin_two]
  ring

/-- Magnetic energy scaling for a nonzero real determinant factor.
The identity allows arbitrary real values of κ, B and h. -/
theorem anisotropic_magnetic_energy_scaling (κ B h d : ℝ)
    (hd : d ≠ 0) :
    κ ^ 2 * (B - h) ^ 2 = (κ / d) ^ 2 * (d * B - d * h) ^ 2 := by
  field_simp [hd] <;> ring

end Abrikosov

#print axioms Abrikosov.anisotropic_curl_algebra
#print axioms Abrikosov.anisotropic_magnetic_energy_scaling
