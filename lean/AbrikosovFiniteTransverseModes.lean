import AbrikosovComplexTransverseMode
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Abrikosov v2, §11.1: independent finite transverse Fourier modes

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Direct dependency: the delivered AbrikosovComplexTransverseMode.lean.
Its original complex coordinates, energy, minimum, minimizer, and scaled
residual are used without redefinition. Build that module first.

Here the weights ℓ,n are fixed positive reals and each frequency is the
real embedding of an integer in an arbitrary finite set S. The modes are
independent: no Fourier reality constraint, infinite sum, convergence of a
Fourier series, or physical admissibility is claimed. The empty set and
zero frequency are included. Values of a minimizing family outside S are
unconstrained.

Validation: independently compiled and axiom-audited with the pinned
Lean / Mathlib toolchain. The checks below can be rerun.
-/

open scoped BigOperators

namespace AbrikosovComplexTransverseMode

noncomputable section

/-- Total energy of the independent modes at the selected integer frequencies. -/
def finiteModeEnergy (S : Finset ℤ) (ℓ n : ℝ) (β α : ℤ → Mode) : ℝ :=
  ∑ k ∈ S, modeEnergy ℓ n (k : ℝ) (β k) (α k)

/-- Sum of the previously established single-mode minima. -/
def finiteModeMinimum (S : Finset ℤ) (ℓ n : ℝ) (β : ℤ → Mode) : ℝ :=
  ∑ k ∈ S, modeMinimum ℓ n (k : ℝ) (β k)

/-- The explicitly chosen family; in particular it minimizes at every k ∈ S. -/
def finiteModeMinimizer (ℓ n : ℝ) (β : ℤ → Mode) : ℤ → Mode :=
  fun k => modeMinimizer ℓ n (k : ℝ) (β k)

/-- Normalize the existing scaled square identity by its positive denominator.
No division by the frequency itself is performed. -/
theorem modeEnergy_sub_minimum_eq_residual_div
    (ℓ n k : ℝ) (β α : Mode) (hℓ : 0 < ℓ) (hn : 0 < n) :
    modeEnergy ℓ n k β α - modeMinimum ℓ n k β =
      modeNormSq (modeResidual ℓ n k β α) / modeDen ℓ n k := by
  have hd : 0 < modeDen ℓ n k := modeDen_pos ℓ n k hℓ hn
  have hmin : modeMinimum ℓ n k β * modeDen ℓ n k =
      ℓ * n * modeNormSq β := by
    unfold modeMinimum
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  apply (eq_div_iff (ne_of_gt hd)).2
  calc
    _ = modeDen ℓ n k * modeEnergy ℓ n k β α -
          modeMinimum ℓ n k β * modeDen ℓ n k := by ring
    _ = modeNormSq (modeResidual ℓ n k β α) := by
      rw [modeEnergy_scaled_square_identity ℓ n k β α, hmin]
      ring

/-- The total finite excess is exactly the sum of the scaled residual squares
weighted by 1/(n + ℓ k²), not just bounded by that sum. -/
theorem finiteModeEnergy_sub_minimum_eq_residual_sum
    (S : Finset ℤ) (ℓ n : ℝ) (β α : ℤ → Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    finiteModeEnergy S ℓ n β α - finiteModeMinimum S ℓ n β =
      ∑ k ∈ S,
        modeNormSq (modeResidual ℓ n (k : ℝ) (β k) (α k)) /
          modeDen ℓ n (k : ℝ) := by
  unfold finiteModeEnergy finiteModeMinimum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact modeEnergy_sub_minimum_eq_residual_div ℓ n (k : ℝ) (β k) (α k) hℓ hn

/-- The finite lower bound is the sum of the actual single-mode bounds. -/
theorem finiteModeMinimum_le_energy
    (S : Finset ℤ) (ℓ n : ℝ) (β α : ℤ → Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    finiteModeMinimum S ℓ n β ≤ finiteModeEnergy S ℓ n β α := by
  unfold finiteModeMinimum finiteModeEnergy
  apply Finset.sum_le_sum
  intro k _
  exact modeMinimum_le_energy ℓ n (k : ℝ) (β k) (α k) hℓ hn

/-- The pointwise formula attains the finite lower bound simultaneously. -/
theorem finiteModeMinimizer_attains
    (S : Finset ℤ) (ℓ n : ℝ) (β : ℤ → Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    finiteModeEnergy S ℓ n β (finiteModeMinimizer ℓ n β) =
      finiteModeMinimum S ℓ n β := by
  unfold finiteModeEnergy finiteModeMinimum
  apply Finset.sum_congr rfl
  intro k _
  apply (modeEnergy_eq_minimum_iff ℓ n (k : ℝ) (β k) _ hℓ hn).2
  rfl

/-- Equality requires, and is implied by, pointwise optimality on S.
There is deliberately no uniqueness assertion at frequencies outside S. -/
theorem finiteModeEnergy_eq_minimum_iff
    (S : Finset ℤ) (ℓ n : ℝ) (β α : ℤ → Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    finiteModeEnergy S ℓ n β α = finiteModeMinimum S ℓ n β ↔
      ∀ k ∈ S, α k = finiteModeMinimizer ℓ n β k := by
  classical
  constructor
  · intro heq k hk
    let r : ℤ → ℝ := fun j =>
      modeNormSq (modeResidual ℓ n (j : ℝ) (β j) (α j)) /
        modeDen ℓ n (j : ℝ)
    have hnonneg (j : ℤ) : 0 ≤ r j :=
      div_nonneg (modeNormSq_nonneg _) (modeDen_pos ℓ n (j : ℝ) hℓ hn).le
    have hg := finiteModeEnergy_sub_minimum_eq_residual_sum S ℓ n β α hℓ hn
    rw [heq, sub_self] at hg
    have hsum : (∑ j ∈ S, r j) = 0 := hg.symm
    have hle : r k ≤ ∑ j ∈ S, r j :=
      Finset.single_le_sum (fun j _ => hnonneg j) hk
    rw [hsum] at hle
    have hr : r k = 0 := le_antisymm hle (hnonneg k)
    change modeNormSq (modeResidual ℓ n (k : ℝ) (β k) (α k)) /
      modeDen ℓ n (k : ℝ) = 0 at hr
    have hd := modeDen_pos ℓ n (k : ℝ) hℓ hn
    have hz : modeNormSq (modeResidual ℓ n (k : ℝ) (β k) (α k)) = 0 := by
      have hh := (div_eq_iff (ne_of_gt hd)).mp hr
      simpa only [zero_mul] using hh
    exact (modeResidual_eq_zero_iff ℓ n (k : ℝ) (β k) (α k) hℓ hn).1
      ((modeNormSq_eq_zero_iff _).1 hz)
  · intro h
    unfold finiteModeEnergy finiteModeMinimum
    apply Finset.sum_congr rfl
    intro k hk
    exact (modeEnergy_eq_minimum_iff ℓ n (k : ℝ) (β k) (α k) hℓ hn).2 (h k hk)

/-- Exact attained minimum of the set of finite energies over all mode families.
The formula does not require a nonempty frequency set. -/
theorem finiteModeMinimum_isLeast
    (S : Finset ℤ) (ℓ n : ℝ) (β : ℤ → Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    IsLeast (Set.range (finiteModeEnergy S ℓ n β)) (finiteModeMinimum S ℓ n β) := by
  constructor
  · exact ⟨finiteModeMinimizer ℓ n β,
      finiteModeMinimizer_attains S ℓ n β hℓ hn⟩
  · rintro _ ⟨α, rfl⟩
    exact finiteModeMinimum_le_energy S ℓ n β α hℓ hn

end
end AbrikosovComplexTransverseMode

#print axioms AbrikosovComplexTransverseMode.modeEnergy_sub_minimum_eq_residual_div
#print axioms AbrikosovComplexTransverseMode.finiteModeEnergy_sub_minimum_eq_residual_sum
#print axioms AbrikosovComplexTransverseMode.finiteModeMinimum_le_energy
#print axioms AbrikosovComplexTransverseMode.finiteModeMinimizer_attains
#print axioms AbrikosovComplexTransverseMode.finiteModeEnergy_eq_minimum_iff
#print axioms AbrikosovComplexTransverseMode.finiteModeMinimum_isLeast
