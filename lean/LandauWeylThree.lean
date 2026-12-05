import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Three-dimensional Weyl matrices in §1 of DOI 10.5281/zenodo.24837989. -/

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

namespace Weyl3

noncomputable def Z (ω : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun i => ω ^ i.val)

/-- Column `j` has its 1 in row `(j.val + 1) % 3`, the cyclic shift. -/
noncomputable def S : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (fun i j =>
    if i.val = (j.val + 1) % 3 then (1 : ℂ) else 0)

theorem cyclotomic (ω : ℂ) (hω : ω ^ 3 = 1) (hne : ω ≠ 1) :
    ω ^ 2 + ω + 1 = 0 := by
  have hfactor : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc
      (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [hω]; norm_num
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact False.elim (hne (sub_eq_zero.mp hleft))
  · exact hright

theorem ZS (ω : ℂ) (hω : ω ^ 3 = 1) :
    Z ω * S = ω • (S * Z ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, S] <;>
    (ring_nf; all_goals simp [hω])

theorem Z_cube (ω : ℂ) (hω : ω ^ 3 = 1) :
    Z ω ^ 3 = 1 := by
  rw [Z, Matrix.diagonal_pow]
  ext i j
  by_cases hij : i = j
  · subst j
    fin_cases i
    · simp
    · simpa using hω
    · have hω6 : ω ^ 6 = 1 := by
        calc
          ω ^ 6 = (ω ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hω]; norm_num
      simpa using (show (ω ^ 2) ^ 3 = 1 by
        calc
          (ω ^ 2) ^ 3 = ω ^ 6 := by ring
          _ = 1 := hω6)
  · simp [hij]

theorem S_cube : S ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S, Matrix.mul_apply, pow_succ, Fin.sum_univ_three]

theorem trace_Z (ω : ℂ) (hω : ω ^ 3 = 1) (hne : ω ≠ 1) :
    Matrix.trace (Z ω) = 0 := by
  have hp := cyclotomic ω hω hne
  rw [Matrix.trace_fin_three]
  simp [Z]
  linear_combination hp

theorem trace_S : Matrix.trace S = 0 := by
  rw [Matrix.trace_fin_three]
  norm_num [S]

#print axioms Weyl3.cyclotomic
#print axioms Weyl3.ZS
#print axioms Weyl3.Z_cube
#print axioms Weyl3.S_cube
#print axioms Weyl3.trace_Z
#print axioms Weyl3.trace_S

end Weyl3
