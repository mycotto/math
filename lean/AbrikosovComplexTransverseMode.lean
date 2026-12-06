import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Abrikosov v2, §11.1: complex transverse Fourier mode

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The statement is taken from the supplied task; the exact v2 PDF could not
be retrieved in this session. No assertion about the full Abrikosov problem
is made. The energy uses the Euclidean square (sum of two complex normSq's),
not the default sup norm on a product type.

Validation: independently compiled with the pinned Lean and Mathlib toolchain.
The axiom audit commands below can be rerun.
-/

namespace AbrikosovComplexTransverseMode

noncomputable section

abbrev Mode := ℂ × ℂ

/-- The genuine squared Euclidean norm on two complex coordinates. -/
def modeNormSq (v : Mode) : ℝ :=
  Complex.normSq v.1 + Complex.normSq v.2

/-- The prescribed rotation J(a₁,a₂) = (-a₂,a₁). -/
def modeJ (v : Mode) : Mode := (-v.2, v.1)

/-- Coordinatewise complex scalar multiplication. -/
def modeScale (c : ℂ) (v : Mode) : Mode := (c * v.1, c * v.2)

/-- Coordinatewise subtraction. -/
def modeSub (v w : Mode) : Mode := (v.1 - w.1, v.2 - w.2)

/-- The Fourier multiplier i k J, with its sign fixed explicitly. -/
def modeIKJ (k : ℝ) (v : Mode) : Mode :=
  modeScale (Complex.I * (k : ℂ)) (modeJ v)

def modeDen (ℓ n k : ℝ) : ℝ := n + ℓ * k ^ 2

/-- ℓ ‖β − i k J α‖² + n ‖α‖². -/
def modeEnergy (ℓ n k : ℝ) (β α : Mode) : ℝ :=
  ℓ * modeNormSq (modeSub β (modeIKJ k α)) + n * modeNormSq α

/-- The unique minimizing mode. The factor ℓ/d is written in ℂ; since
ℓ and d are real, it is the complex embedding of the real quotient. -/
def modeMinimizer (ℓ n k : ℝ) (β : Mode) : Mode :=
  modeScale ((ℓ : ℂ) / (modeDen ℓ n k : ℂ)) (modeIKJ k β)

def modeMinimum (ℓ n k : ℝ) (β : Mode) : ℝ :=
  ℓ * n * modeNormSq β / modeDen ℓ n k

/-- Scaled displacement from the minimizing mode, without division. -/
def modeResidual (ℓ n k : ℝ) (β α : Mode) : Mode :=
  modeSub (modeScale (modeDen ℓ n k : ℂ) α)
    (modeScale (ℓ : ℂ) (modeIKJ k β))

theorem modeNormSq_nonneg (v : Mode) : 0 ≤ modeNormSq v :=
  add_nonneg (Complex.normSq_nonneg v.1) (Complex.normSq_nonneg v.2)

theorem modeNormSq_eq_zero_iff (v : Mode) :
    modeNormSq v = 0 ↔ v = (0, 0) := by
  constructor
  · intro h
    change Complex.normSq v.1 + Complex.normSq v.2 = 0 at h
    have h1 : Complex.normSq v.1 = 0 := by
      linarith only [h, Complex.normSq_nonneg v.1, Complex.normSq_nonneg v.2]
    have h2 : Complex.normSq v.2 = 0 := by
      linarith only [h, Complex.normSq_nonneg v.1, Complex.normSq_nonneg v.2]
    apply Prod.ext
    · exact Complex.normSq_eq_zero.mp h1
    · exact Complex.normSq_eq_zero.mp h2
  · rintro rfl
    simp [modeNormSq, Complex.normSq_apply]

theorem modeDen_pos (ℓ n k : ℝ) (hℓ : 0 < ℓ) (hn : 0 < n) :
    0 < modeDen ℓ n k := by
  unfold modeDen
  exact add_pos_of_pos_of_nonneg hn (mul_nonneg hℓ.le (sq_nonneg k))

/-- Explicit coordinates of the minimizer, in particular the minus sign in
its first coordinate. This is an identity even before positivity is used. -/
theorem modeMinimizer_coordinates (ℓ n k : ℝ) (β : Mode) :
    modeMinimizer ℓ n k β =
      (-(((ℓ : ℂ) / (modeDen ℓ n k : ℂ)) * Complex.I * (k : ℂ) * β.2),
        ((ℓ : ℂ) / (modeDen ℓ n k : ℂ)) * Complex.I * (k : ℂ) * β.1) := by
  apply Prod.ext <;>
    simp only [modeMinimizer, modeIKJ, modeScale, modeJ] <;> ring

set_option maxHeartbeats 1000000 in
/-- Exact completed-square identity on genuine complex coordinates.
No positivity assumptions are needed for this polynomial identity.
In particular no division by k, ℓ, n, or the denominator occurs here. -/
theorem modeEnergy_scaled_square_identity (ℓ n k : ℝ) (β α : Mode) :
    modeDen ℓ n k * modeEnergy ℓ n k β α =
      ℓ * n * modeNormSq β + modeNormSq (modeResidual ℓ n k β α) := by
  simp only [modeDen, modeEnergy, modeResidual, modeNormSq, modeSub,
    modeIKJ, modeScale, modeJ, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Coordinatewise solution of d α = ℓ v for nonzero real d. -/
private theorem scaledSub_eq_zero_iff (d ℓ : ℝ) (α v : Mode)
    (hd : d ≠ 0) :
    modeSub (modeScale (d : ℂ) α) (modeScale (ℓ : ℂ) v) = (0, 0) ↔
      α = modeScale ((ℓ : ℂ) / (d : ℂ)) v := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hscale (z : ℂ) :
      (d : ℂ) * (((ℓ : ℂ) / (d : ℂ)) * z) = (ℓ : ℂ) * z := by
    calc
      _ = (((ℓ : ℂ) / (d : ℂ)) * (d : ℂ)) * z := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hdC]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change (d : ℂ) * α.1 - (ℓ : ℂ) * v.1 = 0 at h1
    change (d : ℂ) * α.2 - (ℓ : ℂ) * v.2 = 0 at h2
    apply Prod.ext
    · change α.1 = ((ℓ : ℂ) / (d : ℂ)) * v.1
      exact mul_left_cancel₀ hdC ((sub_eq_zero.mp h1).trans (hscale v.1).symm)
    · change α.2 = ((ℓ : ℂ) / (d : ℂ)) * v.2
      exact mul_left_cancel₀ hdC ((sub_eq_zero.mp h2).trans (hscale v.2).symm)
  · rintro rfl
    apply Prod.ext
    · change (d : ℂ) * (((ℓ : ℂ) / (d : ℂ)) * v.1) - (ℓ : ℂ) * v.1 = 0
      rw [hscale, sub_self]
    · change (d : ℂ) * (((ℓ : ℂ) / (d : ℂ)) * v.2) - (ℓ : ℂ) * v.2 = 0
      rw [hscale, sub_self]

theorem modeResidual_eq_zero_iff (ℓ n k : ℝ) (β α : Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    modeResidual ℓ n k β α = (0, 0) ↔ α = modeMinimizer ℓ n k β := by
  exact scaledSub_eq_zero_iff (modeDen ℓ n k) ℓ α (modeIKJ k β)
    (ne_of_gt (modeDen_pos ℓ n k hℓ hn))

/-- The requested lower bound, for every α and β. -/
theorem modeMinimum_le_energy (ℓ n k : ℝ) (β α : Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    modeMinimum ℓ n k β ≤ modeEnergy ℓ n k β α := by
  have hd := modeDen_pos ℓ n k hℓ hn
  unfold modeMinimum
  apply (div_le_iff₀ hd).2
  calc
    ℓ * n * modeNormSq β ≤
        ℓ * n * modeNormSq β + modeNormSq (modeResidual ℓ n k β α) :=
      le_add_of_nonneg_right (modeNormSq_nonneg _)
    _ = modeDen ℓ n k * modeEnergy ℓ n k β α :=
      (modeEnergy_scaled_square_identity ℓ n k β α).symm
    _ = modeEnergy ℓ n k β α * modeDen ℓ n k := mul_comm _ _

/-- Equality holds precisely at α = (ℓ/d) i k J β. -/
theorem modeEnergy_eq_minimum_iff (ℓ n k : ℝ) (β α : Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    modeEnergy ℓ n k β α = modeMinimum ℓ n k β ↔
      α = modeMinimizer ℓ n k β := by
  have hd := modeDen_pos ℓ n k hℓ hn
  have hid := modeEnergy_scaled_square_identity ℓ n k β α
  have hmul : modeDen ℓ n k * modeMinimum ℓ n k β = ℓ * n * modeNormSq β := by
    unfold modeMinimum
    rw [mul_comm (modeDen ℓ n k), div_mul_cancel₀ _ (ne_of_gt hd)]
  constructor
  · intro he
    rw [he, hmul] at hid
    have hz : modeNormSq (modeResidual ℓ n k β α) = 0 := by
      linarith only [hid]
    exact (modeResidual_eq_zero_iff ℓ n k β α hℓ hn).mp
      ((modeNormSq_eq_zero_iff _).mp hz)
  · intro ha
    have hz := (modeResidual_eq_zero_iff ℓ n k β α hℓ hn).mpr ha
    have hsq : modeNormSq (modeResidual ℓ n k β α) = 0 :=
      (modeNormSq_eq_zero_iff _).mpr hz
    rw [hsq, add_zero] at hid
    unfold modeMinimum
    apply (eq_div_iff (ne_of_gt hd)).2
    exact (mul_comm (modeEnergy ℓ n k β α) (modeDen ℓ n k)).trans hid

/-- The lower bound is attained, and its attaining mode is unique. -/
theorem modeMinimum_attained_unique (ℓ n k : ℝ) (β : Mode)
    (hℓ : 0 < ℓ) (hn : 0 < n) :
    ∃! α : Mode, modeEnergy ℓ n k β α = modeMinimum ℓ n k β := by
  refine ⟨modeMinimizer ℓ n k β,
    (modeEnergy_eq_minimum_iff ℓ n k β _ hℓ hn).mpr rfl, ?_⟩
  intro α hα
  exact (modeEnergy_eq_minimum_iff ℓ n k β α hℓ hn).mp hα

/-- Zero frequency has minimizing mode 0 and minimum ℓ ‖β‖².
No hypothesis k ≠ 0 is used in any theorem above. -/
theorem mode_zero_frequency (ℓ n : ℝ) (β : Mode) (hn : 0 < n) :
    modeMinimizer ℓ n 0 β = (0, 0) ∧
      modeMinimum ℓ n 0 β = ℓ * modeNormSq β := by
  constructor
  · simp [modeMinimizer, modeIKJ, modeScale, modeJ]
  · change ℓ * n * modeNormSq β / (n + ℓ * (0 : ℝ) ^ 2) = ℓ * modeNormSq β
    have hden : n + ℓ * (0 : ℝ) ^ 2 = n := by ring
    rw [hden]
    field_simp [ne_of_gt hn] <;> ring

end

end AbrikosovComplexTransverseMode

#print axioms AbrikosovComplexTransverseMode.modeNormSq_eq_zero_iff
#print axioms AbrikosovComplexTransverseMode.modeDen_pos
#print axioms AbrikosovComplexTransverseMode.modeMinimizer_coordinates
#print axioms AbrikosovComplexTransverseMode.modeEnergy_scaled_square_identity
#print axioms AbrikosovComplexTransverseMode.modeResidual_eq_zero_iff
#print axioms AbrikosovComplexTransverseMode.modeMinimum_le_energy
#print axioms AbrikosovComplexTransverseMode.modeEnergy_eq_minimum_iff
#print axioms AbrikosovComplexTransverseMode.modeMinimum_attained_unique
#print axioms AbrikosovComplexTransverseMode.mode_zero_frequency
