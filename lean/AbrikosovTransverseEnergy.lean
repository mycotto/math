import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Algebraic identities in the Abrikosov v2 transverse-energy argument

Ma Yicen, *Triangular Abrikosov States near the Upper Critical Field:
Planar crystallization, straight vortex lines, and transverse flux*,
Zenodo 10.5281/zenodo.24890076, §§11–11.1 (pp. 28–29).

The Maxwell identity is pointwise in three coordinates, before averaging.
The mode minimization is the real scalar Fourier component after absorbing
the rotation into the mode coordinate. It does not formalize the admissible
fields, the Fourier reduction, or the bulk crystallization theorem.
-/

open scoped BigOperators

namespace Abrikosov

/-- Exact expansion of the three-component Maxwell square, before averaging
in (11.5). No restriction on initialization or boundary values is used. -/
theorem maxwell_field_change (κ : ℝ) (B H H' : Fin 3 → ℝ) :
    κ ^ 2 * (∑ j : Fin 3, (B j - H j) ^ 2) =
      κ ^ 2 * (∑ j : Fin 3, (B j - H' j) ^ 2) +
      2 * κ ^ 2 * (∑ j : Fin 3, (H' j - H j) * B j) +
      κ ^ 2 * ((∑ j : Fin 3, (H j) ^ 2) - (∑ j : Fin 3, (H' j) ^ 2)) := by
  simp only [Fin.sum_univ_three]
  ring

/-- Square completion for one real component of the mode in Proposition 11.2. -/
theorem transverse_mode_square (l n k b a : ℝ) (hl : 0 < l) (hn : 0 < n) :
    l * (b - k * a) ^ 2 + n * a ^ 2 =
      (n + l * k ^ 2) * (a - l * k * b / (n + l * k ^ 2)) ^ 2 +
        (l * n / (n + l * k ^ 2)) * b ^ 2 := by
  have hd : 0 < n + l * k ^ 2 :=
    add_pos_of_pos_of_nonneg hn (mul_nonneg hl.le (sq_nonneg k))
  field_simp [hd.ne']
  <;> ring

/-- The lower bound is attained exactly at the indicated scalar minimizer. -/
theorem transverse_mode_sharp (l n k b : ℝ) (hl : 0 < l) (hn : 0 < n) :
    IsLeast (Set.range (fun a : ℝ => l * (b - k * a) ^ 2 + n * a ^ 2))
      ((l * n / (n + l * k ^ 2)) * b ^ 2) := by
  have hd : 0 < n + l * k ^ 2 :=
    add_pos_of_pos_of_nonneg hn (mul_nonneg hl.le (sq_nonneg k))
  constructor
  · refine ⟨l * k * b / (n + l * k ^ 2), ?_⟩
    dsimp only
    rw [transverse_mode_square l n k b _ hl hn, sub_self]
    ring
  · intro y hy
    obtain ⟨a, rfl⟩ := hy
    dsimp only
    rw [transverse_mode_square l n k b a hl hn]
    exact le_add_of_nonneg_left (mul_nonneg hd.le (sq_nonneg _))

/-- For nonzero wave number, the scalar coefficient lies strictly below
its zero-wave-number value. -/
theorem transverse_mode_coeff_lt (l n k : ℝ) (hl : 0 < l) (hn : 0 < n)
    (hk : k ≠ 0) : l * n / (n + l * k ^ 2) < l := by
  have hsq : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hterm : 0 < l * k ^ 2 := mul_pos hl hsq
  have hd : 0 < n + l * k ^ 2 := add_pos hn hterm
  apply (div_lt_iff₀ hd).2
  nlinarith [mul_pos hl hterm]

/-- The explicit coefficient in the mode estimate is O(k⁻²). -/
theorem transverse_mode_coeff_le_inv_sq (l n k : ℝ) (hl : 0 < l)
    (hn : 0 < n) (hk : k ≠ 0) :
    l * n / (n + l * k ^ 2) ≤ n / k ^ 2 := by
  have hs : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hd : 0 < n + l * k ^ 2 := add_pos hn (mul_pos hl hs)
  apply (div_le_div_iff₀ hd hs).2
  nlinarith [sq_nonneg n]

end Abrikosov

#print axioms Abrikosov.maxwell_field_change
#print axioms Abrikosov.transverse_mode_square
#print axioms Abrikosov.transverse_mode_sharp
#print axioms Abrikosov.transverse_mode_coeff_lt
#print axioms Abrikosov.transverse_mode_coeff_le_inv_sq
