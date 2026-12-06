import HertlingFiniteSampleFractionalGap

/-!
# Sharp fractional gap for a single finite sample in [a,b]

Reference: J. L. (Jules L.) Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, American Mathematical
Monthly, published online 24 August 2026.
DOI: 10.1080/00029890.2026.2708352.

This is an affine rescaling of the normalized finite-sample result,
using the existing `phi`, `finite_sample_fractional_gap`, `sharpSample`
and `sharpSample_spec`. No novelty or spectral conjecture claim is made.

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace HertlingIntervalFractionalGap

open HertlingFiniteSampleFractionalGap

noncomputable section

/-- Normalize each actual list entry to the unit interval. -/
def normalizeSample (a b : ℝ) (xs : List ℝ) : List ℝ :=
  xs.map (fun x => (x - a) / (b - a))

/-- Send unit-interval entries back to the original interval. -/
def affineSample (a b : ℝ) (ys : List ℝ) : List ℝ :=
  ys.map (fun y => a + (b - a) * y)

/-- The pointwise gap scales by the square of the interval width. -/
theorem interval_point_gap (a b x : ℝ) (hab : a < b) :
    (x - a) * (b - x) = (b - a) ^ 2 * phi ((x - a) / (b - a)) := by
  have hd : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold phi
  field_simp [hd] <;> ring

/-- Every entry of the normalized list belongs to [0,1]. -/
theorem normalizeSample_unit (a b : ℝ) (xs : List ℝ) (hab : a < b)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    ∀ y ∈ normalizeSample a b xs, 0 ≤ y ∧ y ≤ 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  intro y hy
  change y ∈ xs.map (fun x => (x - a) / (b - a)) at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hxa, hxb⟩ := hxs x hx
  refine ⟨div_nonneg (sub_nonneg.mpr hxa) hd.le, ?_⟩
  apply (div_le_iff₀ hd).2
  simpa only [one_mul] using sub_le_sub_right hxb a

/-- Sum of the normalized entries, with actual list length. -/
theorem normalizeSample_sum (a b : ℝ) (xs : List ℝ) :
    (normalizeSample a b xs).sum =
      (xs.sum - (xs.length : ℝ) * a) / (b - a) := by
  induction xs with
  | nil => simp [normalizeSample]
  | cons x xs ih =>
      change (x - a) / (b - a) + (normalizeSample a b xs).sum =
        (x + xs.sum - ((xs.length + 1 : ℕ) : ℝ) * a) / (b - a)
      rw [ih, ← add_div, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring

/-- Exact affine scaling of the finite gap sum. -/
theorem interval_gap_eq_scaled_unit_gap (a b : ℝ) (xs : List ℝ)
    (hab : a < b) :
    (xs.map (fun x => (x - a) * (b - x))).sum =
      (b - a) ^ 2 * ((normalizeSample a b xs).map phi).sum := by
  induction xs with
  | nil => simp [normalizeSample]
  | cons x xs ih =>
      change (x - a) * (b - x) +
          (xs.map (fun y => (y - a) * (b - y))).sum =
        (b - a) ^ 2 *
          (phi ((x - a) / (b - a)) + ((normalizeSample a b xs).map phi).sum)
      rw [interval_point_gap a b x hab, ih]
      ring

/-- Main single-group bound with the fractional part of the actual normalized sum. -/
theorem interval_fractional_gap (a b : ℝ) (xs : List ℝ) (hab : a < b)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    let θ := Int.fract (xs.map (fun x => (x - a) / (b - a))).sum
    (b - a) ^ 2 * (θ * (1 - θ)) ≤
      (xs.map (fun x => (x - a) * (b - x))).sum := by
  change (b - a) ^ 2 * phi (Int.fract (normalizeSample a b xs).sum) ≤
    (xs.map (fun x => (x - a) * (b - x))).sum
  rw [interval_gap_eq_scaled_unit_gap a b xs hab]
  exact mul_le_mul_of_nonneg_left
    (finite_sample_fractional_gap (normalizeSample a b xs)
      (normalizeSample_unit a b xs hab hxs)) (sq_nonneg (b - a))

/-- Affine rescaling preserves the list length and transforms the total sum. -/
theorem affineSample_sum (a b : ℝ) (ys : List ℝ) :
    (affineSample a b ys).sum = (ys.length : ℝ) * a + (b - a) * ys.sum := by
  induction ys with
  | nil => simp [affineSample]
  | cons y ys ih =>
      change a + (b - a) * y + (affineSample a b ys).sum =
        ((ys.length + 1 : ℕ) : ℝ) * a + (b - a) * (y + ys.sum)
      rw [ih, Nat.cast_add, Nat.cast_one]
      ring

/-- The affine image of a unit-interval list stays inside [a,b]. -/
theorem affineSample_mem (a b : ℝ) (ys : List ℝ) (hab : a < b)
    (hys : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ 1) :
    ∀ x ∈ affineSample a b ys, a ≤ x ∧ x ≤ b := by
  have hd : 0 ≤ b - a := (sub_pos.mpr hab).le
  intro x hx
  change x ∈ ys.map (fun y => a + (b - a) * y) at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hy0, hy1⟩ := hys y hy
  constructor
  · have h := mul_nonneg hd hy0
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left hy1 hd
    linarith only [h]

/-- The two affine list maps are inverse in this direction. -/
theorem normalize_affineSample (a b : ℝ) (ys : List ℝ) (hab : a < b) :
    normalizeSample a b (affineSample a b ys) = ys := by
  have hd : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      change ((a + (b - a) * y - a) / (b - a)) ::
        normalizeSample a b (affineSample a b ys) = y :: ys
      have hhead : (a + (b - a) * y - a) / (b - a) = y :=
        (div_eq_iff hd).2 (by ring)
      rw [hhead, ih]

/-- Explicit extremizing list, obtained from the existing unit sharp sample.
    For fixed length n and total S, its normalized sum is T = (S - n*a)/(b-a).
    It has floor(T) entries equal to b, at most one interior entry
    a + (b-a)*fract(T), and all remaining entries equal to a. -/
def intervalSharpSample (a b : ℝ) (n : ℕ) (S : ℝ) : List ℝ :=
  affineSample a b (sharpSample n ((S - (n : ℝ) * a) / (b - a)))

/-- The actual affine image of sharpSample has the prescribed length and sum,
    lies in [a,b], and attains the sharp gap. Includes n = 0. -/
theorem intervalSharpSample_spec (a b : ℝ) (n : ℕ) (S : ℝ)
    (hab : a < b) (hSlo : (n : ℝ) * a ≤ S) (hShi : S ≤ (n : ℝ) * b) :
    (intervalSharpSample a b n S).length = n ∧
    (∀ x ∈ intervalSharpSample a b n S, a ≤ x ∧ x ≤ b) ∧
    (intervalSharpSample a b n S).sum = S ∧
    ((intervalSharpSample a b n S).map (fun x => (x - a) * (b - x))).sum =
      (b - a) ^ 2 * phi (Int.fract ((S - (n : ℝ) * a) / (b - a))) := by
  let T : ℝ := (S - (n : ℝ) * a) / (b - a)
  have hd : 0 < b - a := sub_pos.mpr hab
  have hT0 : 0 ≤ T := div_nonneg (sub_nonneg.mpr hSlo) hd.le
  have hTn : T ≤ (n : ℝ) := by
    change (S - (n : ℝ) * a) / (b - a) ≤ (n : ℝ)
    apply (div_le_iff₀ hd).2
    calc
      S - (n : ℝ) * a ≤ (n : ℝ) * b - (n : ℝ) * a :=
        sub_le_sub_right hShi _
      _ = (n : ℝ) * (b - a) := by ring
  obtain ⟨hl, hu, hs, hg⟩ := sharpSample_spec n T hT0 hTn
  change (affineSample a b (sharpSample n T)).length = n ∧
    (∀ x ∈ affineSample a b (sharpSample n T), a ≤ x ∧ x ≤ b) ∧
    (affineSample a b (sharpSample n T)).sum = S ∧
    ((affineSample a b (sharpSample n T)).map (fun x => (x - a) * (b - x))).sum =
      (b - a) ^ 2 * phi (Int.fract T)
  refine ⟨?_, affineSample_mem a b (sharpSample n T) hab hu, ?_, ?_⟩
  · simpa only [affineSample, List.length_map] using hl
  · rw [affineSample_sum, hl, hs]
    change (n : ℝ) * a + (b - a) * ((S - (n : ℝ) * a) / (b - a)) = S
    rw [mul_comm (b - a) ((S - (n : ℝ) * a) / (b - a)), div_mul_cancel₀ _ hd.ne']
    ring
  · rw [interval_gap_eq_scaled_unit_gap a b _ hab,
      normalize_affineSample a b _ hab, hg]

/-- Attainment phrased with the fractional part of the constructed list's
    own normalized sum, exactly as in the main inequality. -/
theorem interval_fractional_gap_attained (a b : ℝ) (n : ℕ) (S : ℝ)
    (hab : a < b) (hSlo : (n : ℝ) * a ≤ S) (hShi : S ≤ (n : ℝ) * b) :
    ∃ xs : List ℝ, xs.length = n ∧ (∀ x ∈ xs, a ≤ x ∧ x ≤ b) ∧ xs.sum = S ∧
      (let θ := Int.fract (xs.map (fun x => (x - a) / (b - a))).sum
       (xs.map (fun x => (x - a) * (b - x))).sum = (b - a) ^ 2 * (θ * (1 - θ))) := by
  obtain ⟨hl, hu, hs, hg⟩ := intervalSharpSample_spec a b n S hab hSlo hShi
  refine ⟨intervalSharpSample a b n S, hl, hu, hs, ?_⟩
  change ((intervalSharpSample a b n S).map (fun x => (x - a) * (b - x))).sum =
    (b - a) ^ 2 * phi (Int.fract (normalizeSample a b (intervalSharpSample a b n S)).sum)
  rw [normalizeSample_sum, hl, hs]
  exact hg

end

end HertlingIntervalFractionalGap

#print axioms HertlingIntervalFractionalGap.interval_point_gap
#print axioms HertlingIntervalFractionalGap.interval_gap_eq_scaled_unit_gap
#print axioms HertlingIntervalFractionalGap.interval_fractional_gap
#print axioms HertlingIntervalFractionalGap.intervalSharpSample_spec
#print axioms HertlingIntervalFractionalGap.interval_fractional_gap_attained
