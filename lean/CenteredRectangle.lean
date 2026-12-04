import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Centered rectangular sum: one-dimensional identity

Target supplied by the user for DOI 10.5281/zenodo.24822374.
Only this identity is treated, including its zero-sine cases.
Kernel-checked on Lean 4.33.1 with the pinned Mathlib revision.
-/

open scoped BigOperators

namespace CenteredRectangle

/-- The original sum, with integer indices 1 through m-1.
All factors in the exponential are interpreted in ℂ. -/
noncomputable def S (m : ℕ) (x : ℝ) : ℂ :=
  ∑ u ∈ Finset.Ico 1 m,
    Complex.exp (2 * Complex.I * (x : ℂ) * ((u : ℂ) / (m : ℂ) - 1 / 2))

/-- A single sine-weighted exponential is a difference of exponentials.
No division by a sine value is used. -/
theorem sine_step (a z : ℂ) :
    Complex.sin a * Complex.exp (z * Complex.I) =
      (Complex.exp ((z - a) * Complex.I) -
        Complex.exp ((z + a) * Complex.I)) * Complex.I / 2 := by
  have hminus : (z - a) * Complex.I = -a * Complex.I + z * Complex.I := by
    ring
  have hplus : (z + a) * Complex.I = a * Complex.I + z * Complex.I := by
    ring
  unfold Complex.sin
  rw [hminus, hplus]
  simp only [Complex.exp_add]
  ring

/-- Derive the finite telescoping identity by induction. -/
theorem telescope (f : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f j - f (j + 1)) * Complex.I / 2) =
      (f 0 - f n) * Complex.I / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The centered identity with n terms, for any complex spacing a. -/
theorem centered_aux (n : ℕ) (a : ℂ) :
    Complex.sin a *
      (∑ j ∈ Finset.range n,
        Complex.exp (((2 * (j : ℂ) + 1 - (n : ℂ)) * a) * Complex.I)) =
      Complex.sin ((n : ℂ) * a) := by
  let f : ℕ → ℂ := fun j =>
    Complex.exp (((2 * (j : ℂ) - (n : ℂ)) * a) * Complex.I)
  calc
    _ = ∑ j ∈ Finset.range n, (f j - f (j + 1)) * Complex.I / 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [sine_step]
      simp only [f, Nat.cast_add, Nat.cast_one]
      have hl : (2 * (j : ℂ) + 1 - (n : ℂ)) * a - a =
          (2 * (j : ℂ) - (n : ℂ)) * a := by ring
      have hr : (2 * (j : ℂ) + 1 - (n : ℂ)) * a + a =
          (2 * ((j : ℂ) + 1) - (n : ℂ)) * a := by ring
      rw [hl, hr]
    _ = (f 0 - f n) * Complex.I / 2 := telescope f n
    _ = Complex.sin ((n : ℂ) * a) := by
      unfold Complex.sin
      simp only [f, Nat.cast_zero]
      have hzero : (2 * (0 : ℂ) - (n : ℂ)) * a = -((n : ℂ) * a) := by
        ring
      have hn : (2 * (n : ℂ) - (n : ℂ)) * a = (n : ℂ) * a := by
        ring
      rw [hzero, hn]

/-- Exact requested statement, with real sine values coerced to ℂ.
The sole restriction on m is the original m ≥ 2. -/
theorem centered_sum_sine (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    (Real.sin (x / (m : ℝ)) : ℂ) * S m x =
      (Real.sin ((1 - 1 / (m : ℝ)) * x) : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by omega)
  have hcount : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  have hS : S m x =
      ∑ j ∈ Finset.range (m - 1),
        Complex.exp (((2 * (j : ℂ) + 1 - ((m - 1 : ℕ) : ℂ)) *
          ((x : ℂ) / (m : ℂ))) * Complex.I) := by
    unfold S
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg Complex.exp
    rw [Nat.cast_add, Nat.cast_one, hcount]
    field_simp [hm0] <;> ring
  have harg : ((m - 1 : ℕ) : ℂ) * ((x : ℂ) / (m : ℂ)) =
      (1 - 1 / (m : ℂ)) * (x : ℂ) := by
    rw [hcount]
    field_simp [hm0] <;> ring
  have hleft : (Real.sin (x / (m : ℝ)) : ℂ) =
      Complex.sin ((x : ℂ) / (m : ℂ)) := by
    rw [Complex.ofReal_sin] <;> push_cast <;> rfl
  have hright : (Real.sin ((1 - 1 / (m : ℝ)) * x) : ℂ) =
      Complex.sin ((1 - 1 / (m : ℂ)) * (x : ℂ)) := by
    rw [Complex.ofReal_sin] <;> push_cast <;> rfl
  rw [hleft, hright, hS, centered_aux, harg]

/-- Explicit check of the degenerate case, as a corollary rather than a
restriction on the preceding theorem. -/
theorem zero_sine_case (m : ℕ) (hm : 2 ≤ m) (x : ℝ)
    (hx : Real.sin (x / (m : ℝ)) = 0) :
    (Real.sin ((1 - 1 / (m : ℝ)) * x) : ℂ) = 0 := by
  have h := centered_sum_sine m hm x
  rw [hx, Complex.ofReal_zero, zero_mul] at h
  exact h.symm

end CenteredRectangle

#print axioms CenteredRectangle.sine_step
#print axioms CenteredRectangle.telescope
#print axioms CenteredRectangle.centered_aux
#print axioms CenteredRectangle.centered_sum_sine
#print axioms CenteredRectangle.zero_sine_case
