import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The geometric tail majorant in §4 of DOI 10.5281/zenodo.24837989. -/
namespace LandauGeometricTail

noncomputable def DaTailTerm (u : ℝ) (a j n : ℕ) : ℝ :=
  ((j + n : ℕ) : ℝ) ^ 2 * u ^ (a * (j + n))

theorem da_tail_bound
    (u r : ℝ) (a j : ℕ)
    (_ha : 1 ≤ a) (hj : 1 ≤ j) (hu : 0 < u)
    (hrdef : r = (1 + 1 / (j : ℝ)) ^ 2 * u ^ a)
    (hr : r < 1) :
    Summable (fun n : ℕ => DaTailTerm u a j n) ∧
      (∑' n : ℕ, DaTailTerm u a j n) ≤
        (j : ℝ) ^ 2 * u ^ (a * j) / (1 - r) := by
  have hjNat : 0 < j := by omega
  have hJpos : (0 : ℝ) < (j : ℝ) := by
    exact_mod_cast hjNat
  have hrnonneg : 0 ≤ r := by
    rw [hrdef]
    positivity

  let b : ℝ := (j : ℝ) ^ 2 * u ^ (a * j)
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity

  have hterm_nonneg (n : ℕ) : 0 ≤ DaTailTerm u a j n := by
    dsimp [DaTailTerm]
    positivity

  have hstep (n : ℕ) :
      DaTailTerm u a j (n + 1) ≤ r * DaTailTerm u a j n := by
    let x : ℝ := ((j + n : ℕ) : ℝ)
    let c : ℝ := 1 + 1 / (j : ℝ)

    have hindexNat : j ≤ j + n := by omega
    have hindex : (j : ℝ) ≤ x := by
      dsimp [x]
      exact_mod_cast hindexNat

    have hratio : 1 ≤ x / (j : ℝ) :=
      (one_le_div hJpos).2 hindex

    have hlin : x + 1 ≤ c * x := by
      calc
        x + 1 ≤ x + x / (j : ℝ) := by linarith only [hratio]
        _ = c * x := by
          dsimp [c]
          ring

    have hx1 : 0 ≤ x + 1 := by positivity
    have hcx : 0 ≤ c * x := by
      dsimp [c]
      positivity

    have hsq : (x + 1) ^ 2 ≤ (c * x) ^ 2 := by
      nlinarith [
        hlin,
        mul_nonneg (sub_nonneg.mpr hlin) (add_nonneg hx1 hcx)
      ]

    have hq : 0 ≤ u ^ a := by positivity

    have hcoef : (x + 1) ^ 2 * u ^ a ≤ r * x ^ 2 := by
      rw [hrdef]
      calc
        (x + 1) ^ 2 * u ^ a ≤ (c * x) ^ 2 * u ^ a :=
          mul_le_mul_of_nonneg_right hsq hq
        _ = ((1 + 1 / (j : ℝ)) ^ 2 * u ^ a) * x ^ 2 := by
          dsimp [c]
          ring

    have hidx : j + (n + 1) = (j + n) + 1 := by omega

    have hcast :
        ((j + (n + 1) : ℕ) : ℝ) = ((j + n : ℕ) : ℝ) + 1 := by
      calc
        ((j + (n + 1) : ℕ) : ℝ) = (((j + n) + 1 : ℕ) : ℝ) := by
          rw [hidx]
        _ = ((j + n : ℕ) : ℝ) + 1 := by norm_cast

    have hexp : a * (j + (n + 1)) = a * (j + n) + a := by
      calc
        a * (j + (n + 1)) = a * ((j + n) + 1) := by rw [hidx]
        _ = a * (j + n) + a := by simp [Nat.mul_add]

    have hterm_succ :
        DaTailTerm u a j (n + 1) =
          (((j + n : ℕ) : ℝ) + 1) ^ 2 *
            (u ^ (a * (j + n)) * u ^ a) := by
      change
        ((j + (n + 1) : ℕ) : ℝ) ^ 2 * u ^ (a * (j + (n + 1))) =
          (((j + n : ℕ) : ℝ) + 1) ^ 2 *
            (u ^ (a * (j + n)) * u ^ a)
      rw [hcast, hexp, pow_add]

    calc
      DaTailTerm u a j (n + 1) =
          ((x + 1) ^ 2 * u ^ a) * u ^ (a * (j + n)) := by
            rw [hterm_succ]
            dsimp [x]
            ring
      _ ≤ (r * x ^ 2) * u ^ (a * (j + n)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = r * DaTailTerm u a j n := by
        dsimp [DaTailTerm, x]
        ring

  have hmajor : ∀ n : ℕ, DaTailTerm u a j n ≤ b * r ^ n := by
    intro n
    induction n with
    | zero =>
        simp [DaTailTerm, b]
    | succ n ih =>
        calc
          DaTailTerm u a j (n + 1) ≤ r * DaTailTerm u a j n := hstep n
          _ ≤ r * (b * r ^ n) := mul_le_mul_of_nonneg_left ih hrnonneg
          _ = b * r ^ (n + 1) := by
            rw [pow_succ]
            ring

  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hrnonneg hr
  have hmajorSummable : Summable (fun n : ℕ => b * r ^ n) :=
    Summable.mul_left b hgeom
  have hsum : Summable (fun n : ℕ => DaTailTerm u a j n) :=
    Summable.of_nonneg_of_le hterm_nonneg hmajor hmajorSummable

  refine ⟨hsum, ?_⟩
  calc
    (∑' n : ℕ, DaTailTerm u a j n) ≤ ∑' n : ℕ, b * r ^ n :=
      Summable.tsum_le_tsum hmajor hsum hmajorSummable
    _ = b * (1 - r)⁻¹ := by
      rw [Summable.tsum_mul_left b hgeom, tsum_geometric_of_lt_one hrnonneg hr]
    _ = (j : ℝ) ^ 2 * u ^ (a * j) / (1 - r) := by
      dsimp [b]
      rw [div_eq_mul_inv]

#print axioms da_tail_bound

end LandauGeometricTail
