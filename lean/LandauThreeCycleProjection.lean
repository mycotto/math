import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

open scoped Matrix

namespace ThreeCycleProjection

def Q (D : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 + D + D ^ 2

noncomputable def P (D : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 3 : ℂ) • Q D

theorem pow_four_eq (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD3 : D ^ 3 = 1) : D ^ 4 = D := by
  calc
    D ^ 4 = D ^ 3 * D := by rw [pow_succ]
    _ = 1 * D := by rw [hD3]
    _ = D := by simp

theorem Q_square (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD3 : D ^ 3 = 1) :
    Q D * Q D = (3 : ℕ) • Q D := by
  have hD4 := pow_four_eq D hD3
  change (1 + D + D ^ 2) * (1 + D + D ^ 2) =
    (3 : ℕ) • (1 + D + D ^ 2)
  calc
    (1 + D + D ^ 2) * (1 + D + D ^ 2) =
        1 + D + D ^ 2 + D + D ^ 2 + D ^ 3 + D ^ 2 + D ^ 3 + D ^ 4 := by
          noncomm_ring
    _ = (3 : ℕ) • (1 + D + D ^ 2) := by
          rw [hD3, hD4]
          noncomm_ring

theorem P_idempotent (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD3 : D ^ 3 = 1) : P D ^ 2 = P D := by
  rw [pow_two]
  have hQ : Q D * Q D = (3 : ℂ) • Q D := by
    rw [show (3 : ℂ) = (↑(3 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul]
    exact Q_square D hD3
  have hc : (1 / 3 : ℂ) * (1 / 3 : ℂ) * 3 = (1 / 3 : ℂ) := by
    norm_num
  calc
    P D * P D = ((1 / 3 : ℂ) * (1 / 3 : ℂ)) • (Q D * Q D) := by
      simp only [P, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = ((1 / 3 : ℂ) * (1 / 3 : ℂ) * 3) • Q D := by
      rw [hQ]
      simp only [smul_smul]
    _ = (1 / 3 : ℂ) • Q D := by rw [hc]
    _ = P D := rfl

theorem square_conjTranspose_eq (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD3 : D ^ 3 = 1) (hDstar : Dᴴ = D ^ 2) :
    (D ^ 2)ᴴ = D := by
  have hD4 := pow_four_eq D hD3
  calc
    (D ^ 2)ᴴ = (D * D)ᴴ := by rw [pow_two]
    _ = Dᴴ * Dᴴ := by rw [Matrix.conjTranspose_mul]
    _ = D ^ 2 * D ^ 2 := by rw [hDstar]
    _ = D ^ 4 := by
      rw [← pow_add]
    _ = D := hD4

theorem Q_hermitian (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD3 : D ^ 3 = 1) (hDstar : Dᴴ = D ^ 2) :
    (Q D)ᴴ = Q D := by
  have hD2star := square_conjTranspose_eq D hD3 hDstar
  change (1 + D + D ^ 2)ᴴ = 1 + D + D ^ 2
  simp only [Matrix.conjTranspose_add,
    Matrix.conjTranspose_one]
  rw [hDstar, hD2star]
  abel

theorem P_hermitian (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hD3 : D ^ 3 = 1) (hDstar : Dᴴ = D ^ 2) :
    (P D)ᴴ = P D := by
  have hQstar := Q_hermitian D hD3 hDstar
  unfold P
  rw [Matrix.conjTranspose_smul, hQstar]
  simp

theorem P_trace (D : Matrix (Fin 3) (Fin 3) ℂ)
    (hDtrace : Matrix.trace D = 0)
    (hD2trace : Matrix.trace (D ^ 2) = 0) :
    Matrix.trace (P D) = 1 := by
  simp [P, Q, Matrix.trace_smul, Matrix.trace_add, hDtrace, hD2trace]

-- Axiom audit.
#print axioms ThreeCycleProjection.pow_four_eq
#print axioms ThreeCycleProjection.Q_square
#print axioms ThreeCycleProjection.P_idempotent
#print axioms ThreeCycleProjection.square_conjTranspose_eq
#print axioms ThreeCycleProjection.Q_hermitian
#print axioms ThreeCycleProjection.P_hermitian
#print axioms ThreeCycleProjection.P_trace

theorem trace_P_mul_P
    (D E : Matrix (Fin 3) (Fin 3) ℂ)
    (htr : ∀ i j : Fin 3, (i ≠ 0 ∨ j ≠ 0) →
      Matrix.trace (D ^ i.val * E ^ j.val) = 0) :
    Matrix.trace (P D * P E) = (1 / 3 : ℂ) := by
  have h01 : Matrix.trace E = 0 := by
    simpa using htr (0 : Fin 3) (1 : Fin 3) (by simp)
  have h02 : Matrix.trace (E ^ 2) = 0 := by
    simpa using htr (0 : Fin 3) (2 : Fin 3) (by simp)
  have h10 : Matrix.trace D = 0 := by
    simpa using htr (1 : Fin 3) (0 : Fin 3) (by simp)
  have h11 : Matrix.trace (D * E) = 0 := by
    simpa using htr (1 : Fin 3) (1 : Fin 3) (by simp)
  have h12 : Matrix.trace (D * E ^ 2) = 0 := by
    simpa using htr (1 : Fin 3) (2 : Fin 3) (by simp)
  have h20 : Matrix.trace (D ^ 2) = 0 := by
    simpa using htr (2 : Fin 3) (0 : Fin 3) (by simp)
  have h21 : Matrix.trace (D ^ 2 * E) = 0 := by
    simpa using htr (2 : Fin 3) (1 : Fin 3) (by simp)
  have h22 : Matrix.trace (D ^ 2 * E ^ 2) = 0 := by
    simpa using htr (2 : Fin 3) (2 : Fin 3) (by simp)

  have hexpand :
      Q D * Q E =
        1 + E + E ^ 2 + D + D * E + D * E ^ 2 +
          D ^ 2 + D ^ 2 * E + D ^ 2 * E ^ 2 := by
    unfold Q
    noncomm_ring

  have htraceQ : Matrix.trace (Q D * Q E) = 3 := by
    rw [hexpand]
    simp [Matrix.trace_add, h01, h02, h10, h11, h12, h20, h21, h22]

  have hPprod :
      P D * P E =
        ((1 / 3 : ℂ) * (1 / 3 : ℂ)) • (Q D * Q E) := by
    simp only [P, smul_mul_assoc, mul_smul_comm, smul_smul]

  calc
    Matrix.trace (P D * P E) =
        ((1 / 3 : ℂ) * (1 / 3 : ℂ)) *
          Matrix.trace (Q D * Q E) := by
            rw [hPprod]
            simp [Matrix.trace_smul]
    _ = (1 / 3 : ℂ) := by
          rw [htraceQ]
          norm_num

#print axioms ThreeCycleProjection.trace_P_mul_P

end ThreeCycleProjection
