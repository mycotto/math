import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace SharedRounding

private def F (d t : ℝ) : ℝ :=
  ((Int.floor (d + t) : ℝ) - (Int.floor t : ℝ)) ^ 2

-- Adding one to the shared input adds one to both floors.
private theorem F_periodic (d : ℝ) : Function.Periodic (F d) 1 := by
  intro t
  unfold F
  rw [show d + (t + 1) = (d + t) + 1 by ring]
  simp only [Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

-- Compute the integral on a whole period, including the integer case.
private theorem F_moment (d : ℝ) :
    (∫ t in (0 : ℝ)..1, F d t) =
      d ^ 2 + Int.fract d * (1 - Int.fract d) := by
  let n : ℤ := Int.floor d
  let r : ℝ := Int.fract d
  let c : ℝ := 1 - r
  have hr0 : 0 ≤ r := Int.fract_nonneg d
  have hr1 : r < 1 := Int.fract_lt_one d
  have hd : d = (n : ℝ) + r := by
    change d = (Int.floor d : ℝ) + (d - (Int.floor d : ℝ))
    ring
  have hc : c = 1 - r := rfl
  have h0c : (0 : ℝ) ≤ c := by linarith [hc, hr1]
  have hc1 : c ≤ 1 := by linarith [hc, hr0]

  -- Derive the two constant values directly from the floor inequalities.
  have hlo : Set.EqOn (F d) (fun _ : ℝ => (n : ℝ) ^ 2) (Set.Ioo 0 c) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htc : t < c := ht.2
    have ht1 : t < 1 := lt_of_lt_of_le htc hc1
    have hft : Int.floor t = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨ht0.le, ht1⟩
    have hfd : Int.floor (d + t) = n := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith [hd, hc, hr0, ht0, htc]
    simp only [F, hft, hfd, Int.cast_zero, sub_zero]

  have hhi : Set.EqOn (F d) (fun _ : ℝ => ((n : ℝ) + 1) ^ 2) (Set.Ioo c 1) := by
    intro t ht
    have hct : c < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht0 : 0 < t := lt_of_le_of_lt h0c hct
    have hft : Int.floor t = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨ht0.le, ht1⟩
    have hfd : Int.floor (d + t) = n + 1 := by
      apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith [hd, hc, hct, ht1, hr1]
    simp only [F, hft, hfd, Int.cast_zero, Int.cast_add, Int.cast_one, sub_zero]

  -- The endpoints have zero Lebesgue measure. Congruence on the open
  -- intervals therefore proves actual interval integrability.
  have hIlo : IntervalIntegrable (F d) volume 0 c := by
    apply (intervalIntegrable_const (μ := volume) (a := (0 : ℝ))
      (b := c) (c := (n : ℝ) ^ 2)).congr_uIoo
    rw [Set.uIoo_of_le h0c]
    exact hlo.symm
  have hIhi : IntervalIntegrable (F d) volume c 1 := by
    apply (intervalIntegrable_const (μ := volume) (a := c)
      (b := (1 : ℝ)) (c := ((n : ℝ) + 1) ^ 2)).congr_uIoo
    rw [Set.uIoo_of_le hc1]
    exact hhi.symm

  calc
    (∫ t in (0 : ℝ)..1, F d t) =
        (∫ t in (0 : ℝ)..c, F d t) + (∫ t in c..1, F d t) :=
      (intervalIntegral.integral_add_adjacent_intervals hIlo hIhi).symm
    _ = (∫ _t in (0 : ℝ)..c, (n : ℝ) ^ 2) +
        (∫ _t in c..1, ((n : ℝ) + 1) ^ 2) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le h0c hlo,
        intervalIntegral.integral_congr_Ioo_of_le hc1 hhi]
    _ = c * (n : ℝ) ^ 2 + (1 - c) * ((n : ℝ) + 1) ^ 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ = ((n : ℝ) + r) ^ 2 + r * (1 - r) := by
      rw [hc]
      ring
    _ = d ^ 2 + Int.fract d * (1 - Int.fract d) := by
      rw [← hd]

private theorem ordered_moment (z w : ℝ) (h : w ≤ z) :
    (∫ u in (0 : ℝ)..1,
      ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
      (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
  let d : ℝ := z - w
  calc
    (∫ u in (0 : ℝ)..1,
        ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
        (∫ u in (0 : ℝ)..1, F d (u + w)) := by
      apply intervalIntegral.integral_congr
      intro u _hu
      unfold F
      simp only []
      rw [show d + (u + w) = z + u by dsimp [d]; ring, add_comm u w]
    _ = (∫ t in w..w + 1, F d t) := by
      simpa only [zero_add, add_comm (1 : ℝ) w] using
        (intervalIntegral.integral_comp_add_right (a := (0 : ℝ))
          (b := (1 : ℝ)) (F d) w)
    _ = (∫ t in (0 : ℝ)..1, F d t) := by
      simpa only [zero_add] using (F_periodic d).intervalIntegral_add_eq w 0
    _ = d ^ 2 + Int.fract d * (1 - Int.fract d) := F_moment d
    _ = (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
      simp only [d, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Second moment for shared uniform rounding, with no restriction on either input.
The interval integral uses real Lebesgue measure; its endpoints do not affect the
integral over the unit half-open interval. -/
theorem shared_rounding_second_moment (z w : ℝ) :
    (∫ u in (0 : ℝ)..1,
      ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
      (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
  by_cases h : w ≤ z
  · exact ordered_moment z w h
  · have hz : z ≤ w := le_of_lt (lt_of_not_ge h)
    calc
      (∫ u in (0 : ℝ)..1,
          ((Int.floor (z + u) : ℝ) - (Int.floor (w + u) : ℝ)) ^ 2) =
          (∫ u in (0 : ℝ)..1,
            ((Int.floor (w + u) : ℝ) - (Int.floor (z + u) : ℝ)) ^ 2) := by
        apply intervalIntegral.integral_congr
        intro u _hu
        ring
      _ = (w - z) ^ 2 + Int.fract |w - z| * (1 - Int.fract |w - z|) :=
        ordered_moment w z hz
      _ = (z - w) ^ 2 + Int.fract |z - w| * (1 - Int.fract |z - w|) := by
        rw [abs_sub_comm w z]
        ring

end SharedRounding

#print axioms SharedRounding.shared_rounding_second_moment
