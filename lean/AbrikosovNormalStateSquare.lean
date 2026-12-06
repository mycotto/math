import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pointwise algebra of the normal-state square completion

Ma Yicen, *Triangular Abrikosov States near the Upper Critical Field*,
Zenodo 10.5281/zenodo.24890076, §11, p. 28.

Here t is κ², ρ is the density, and p, d, b are the scalar norm values
of the first three terms. This module does not formalize the vanishing
of the stationary current curl or classify the field configurations.
-/

namespace Abrikosov

noncomputable def normalEnergy (t r ρ p d b B : ℝ) : ℝ :=
  p^2 + d^2 + t*b^2 + t*(B-r)^2 + (B-1)*ρ + ρ^2/2

theorem normal_energy_complete_square (t r ρ p d b B : ℝ) (ht : t ≠ 0) :
    normalEnergy t r ρ p d b B =
      p^2 + d^2 + t*b^2 + t*(B-r+ρ/(2*t))^2 +
        (r-1)*ρ + (1/2-1/(4*t))*ρ^2 := by
  unfold normalEnergy
  field_simp [ht] <;> ring

theorem normal_energy_nonneg (t r ρ p d b B : ℝ) (ht : (1/2 : ℝ) < t)
    (hr : 1 ≤ r) (hρ : 0 ≤ ρ) : 0 ≤ normalEnergy t r ρ p d b B := by
  have htp : 0 < t := by linarith
  have hg : 0 < 1/2 - 1/(4*t) := by
    have h4 : 0 < 4*t := by positivity
    have hh : 1/(4*t) < (1/2 : ℝ) := (div_lt_iff₀ h4).2 (by linarith)
    linarith
  rw [normal_energy_complete_square t r ρ p d b B htp.ne']
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg (add_nonneg (sq_nonneg p) (sq_nonneg d))
          (mul_nonneg htp.le (sq_nonneg b)))
        (mul_nonneg htp.le (sq_nonneg _)))
      (mul_nonneg (sub_nonneg.mpr hr) hρ))
    (mul_nonneg hg.le (sq_nonneg _))

end Abrikosov

#print axioms Abrikosov.normal_energy_complete_square
#print axioms Abrikosov.normal_energy_nonneg
