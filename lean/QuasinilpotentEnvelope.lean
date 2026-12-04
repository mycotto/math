import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic

open Filter Topology

set_option autoImplicit false

namespace QuasinilpotentEnvelope

/-- A vanishing root limit implies a geometric envelope with a single constant
for all natural powers, including the zeroth power.
The inverse at index zero is Lean's total real inverse; the limit only
concerns the tail. No completeness or unit-norm assumption is needed. -/
theorem geometric_envelope {A : Type*} [NormedRing A] (S : A)
    (hroot : Tendsto (fun n : ℕ => ‖S ^ n‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖S ^ n‖ ≤ C * ε ^ n := by
  intro ε hε
  -- First extract a tail directly from the root limit.
  have hevent : ∀ᶠ n : ℕ in atTop, ‖S ^ n‖ ^ ((n : ℝ)⁻¹) < ε :=
    hroot.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  -- Move the cutoff to N+1 so that all tail indices are nonzero.
  let s : Finset ℕ := Finset.range (N + 1)
  let a : ℕ → ℝ := fun k => ‖S ^ k‖ / ε ^ k
  let C : ℝ := 1 + s.sum a
  have ha (k : ℕ) : 0 ≤ a k :=
    div_nonneg (norm_nonneg _) (pow_nonneg hε.le k)
  have hs : 0 ≤ s.sum a := Finset.sum_nonneg (fun k _ => ha k)
  have hC : 1 ≤ C := by
    change 1 ≤ 1 + s.sum a
    linarith only [hs]
  refine ⟨C, hC, ?_⟩
  intro n
  by_cases hn : n < N + 1
  · -- The finite prefix includes n = 0, even if N = 0.
    have hmem : n ∈ s := Finset.mem_range.mpr hn
    have hterm : a n ≤ s.sum a :=
      Finset.single_le_sum (fun k _ => ha k) hmem
    have hsumC : s.sum a ≤ C := by
      change s.sum a ≤ 1 + s.sum a
      linarith
    have hratio : ‖S ^ n‖ / ε ^ n ≤ C := hterm.trans hsumC
    exact (div_le_iff₀ (pow_pos hε n)).mp hratio
  · -- Raise the root inequality to the positive natural power n.
    have hn0 : n ≠ 0 := by omega
    have hnN : N ≤ n := by omega
    have hsmall : ‖S ^ n‖ ^ ((n : ℝ)⁻¹) ≤ ε := (hN n hnN).le
    calc
      ‖S ^ n‖ = (‖S ^ n‖ ^ ((n : ℝ)⁻¹)) ^ n :=
        (Real.rpow_inv_natCast_pow (norm_nonneg _) hn0).symm
      _ ≤ ε ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hsmall n
      _ ≤ C * ε ^ n := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hC (pow_nonneg hε.le n)

end QuasinilpotentEnvelope

#print axioms QuasinilpotentEnvelope.geometric_envelope
