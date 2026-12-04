import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open scoped NNReal

/-!
# The angular lower bound for a norm-Lipschitz unit-sphere curve

Target: the lower-bound argument of `positive-sphere-retraction.tex`,
DOI 10.5281/zenodo.24811796. The single public theorem uses the inherited
norm metrics, not an angular metric. No completeness or dimension assumption.

The finite subdivision proof uses the chord formula and the cubic sine bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open InnerProductGeometry

namespace SphereAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The chord formula is valid for coincident and antipodal unit vectors too.
private theorem unit_chord (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (angle x y / 2) := by
  have hcos := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  rw [hx, hy] at hcos
  have ha0 := angle_nonneg x y
  have hapi := angle_le_pi x y
  have hsin : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [ha0])
      (by linarith only [hapi, Real.pi_pos])
  have hhalf : Real.sin (angle x y / 2) =
      Real.sqrt ((1 - Real.cos (angle x y)) / 2) :=
    Real.sin_half_eq_sqrt ha0 (by linarith only [hapi, Real.pi_pos])
  have hrad : 0 ≤ (1 - Real.cos (angle x y)) / 2 := by
    linarith only [Real.cos_le_one (angle x y)]
  have hsq := Real.sq_sqrt hrad
  rw [← hhalf] at hsq
  apply (sq_eq_sq₀ (norm_nonneg (x - y))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsin)).mp
  nlinarith only [hcos, hsq]

/-- A norm-Lipschitz curve in the unit sphere of any real inner product space
has endpoint angle at most its Lipschitz constant on the unit interval. -/
theorem angle_endpoints_le_lipschitz
    (K : ℝ≥0) (f : Set.Icc (0 : ℝ) 1 → E)
    (hunit : ∀ t, ‖f t‖ = 1) (hlip : LipschitzWith K f) :
    angle (f ⟨0, by norm_num⟩) (f ⟨1, by norm_num⟩) ≤ (K : ℝ) := by
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let a : ℝ := angle (f t0) (f t1)
  change a ≤ (K : ℝ)
  by_contra! haK
  have hap : a ≤ Real.pi := angle_le_pi _ _
  have hK : 0 ≤ (K : ℝ) := K.property
  -- Choose a strictly intermediate target r: K < r < a ≤ π.
  let r : ℝ := ((K : ℝ) + a) / 2
  have hrK : (K : ℝ) < r := by dsimp [r]; linarith only [haK]
  have hra : r < a := by dsimp [r]; linarith only [haK]
  have hr0 : 0 < r := lt_of_le_of_lt hK hrK
  -- Choose a finite subdivision fine enough for the cubic sine estimate.
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (r ^ 3 / (r - (K : ℝ))))
  have hn1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hnz : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have hbig : r ^ 3 < (n : ℝ) * (r - (K : ℝ)) :=
    (div_lt_iff₀ (sub_pos.mpr hrK)).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hmult : (n : ℝ) ≤ 24 * (n : ℝ) ^ 2 := by
    have h := mul_nonneg (le_of_lt hn0) (show 0 ≤ (n : ℝ) - 1 by linarith only [hn1])
    nlinarith only [h, sq_nonneg (n : ℝ)]
  have hbig' : r ^ 3 < 24 * (n : ℝ) ^ 2 * (r - (K : ℝ)) :=
    hbig.trans_le (mul_le_mul_of_nonneg_right hmult (sub_nonneg.mpr hrK.le))
  have hpoly : (K : ℝ) / (n : ℝ) <
      2 * (r / (n : ℝ) / 2 - (r / (n : ℝ) / 2) ^ 3 / 6) := by
    calc
      (K : ℝ) / (n : ℝ) =
          (24 * (n : ℝ) ^ 2 * (K : ℝ)) / (24 * (n : ℝ) ^ 3) := by
            field_simp [hnz] <;> ring
      _ < (24 * (n : ℝ) ^ 2 * r - r ^ 3) / (24 * (n : ℝ) ^ 3) :=
        (div_lt_div_iff_of_pos_right (by positivity)).2 (by nlinarith only [hbig'])
      _ = 2 * (r / (n : ℝ) / 2 - (r / (n : ℝ) / 2) ^ 3 / 6) := by
        field_simp [hnz] <;> ring
  have ht0 : 0 < r / (n : ℝ) / 2 := by positivity
  have hsmall : (K : ℝ) / (n : ℝ) < 2 * Real.sin (r / (n : ℝ) / 2) := by
    linarith only [hpoly, Real.sin_gt_sub_cube ht0]
  -- The partition points are genuine elements of the closed unit interval.
  let p (i : ℕ) (hi : i ≤ n) : Set.Icc (0 : ℝ) 1 :=
    ⟨(i : ℝ) / (n : ℝ), ⟨by positivity,
      (div_le_iff₀ hn0).2 (by
        have hi' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
        simpa only [one_mul] using hi')⟩⟩
  have hp0 : p 0 (Nat.zero_le n) = t0 := by
    apply Subtype.ext
    simp [p, t0]
  have hpn : p n (le_refl n) = t1 := by
    apply Subtype.ext
    change (n : ℝ) / (n : ℝ) = 1
    exact div_self hnz
  -- Each step has chord at most K/n, hence angle at most r/n.
  have hstep (i : ℕ) (hi : i + 1 ≤ n) :
      angle (f (p i (Nat.le_trans (Nat.le_succ i) hi))) (f (p (i + 1) hi)) ≤
        r / (n : ℝ) := by
    let hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
    let x := f (p i hi')
    let y := f (p (i + 1) hi)
    change angle x y ≤ r / (n : ℝ)
    have hdist : dist (p i hi') (p (i + 1) hi) = 1 / (n : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |(i : ℝ) / (n : ℝ) - ((i + 1 : ℕ) : ℝ) / (n : ℝ)| = _
      rw [Nat.cast_add, Nat.cast_one, ← sub_div]
      rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, neg_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ))]
    have hd := hlip.dist_le_mul (p i hi') (p (i + 1) hi)
    rw [hdist] at hd
    have hbound : ‖x - y‖ ≤ (K : ℝ) / (n : ℝ) := by
      change dist x y ≤ (K : ℝ) * (1 / (n : ℝ)) at hd
      rw [dist_eq_norm] at hd
      simpa only [div_eq_mul_inv, one_mul] using hd
    have hx : ‖x‖ = 1 := hunit (p i hi')
    have hy : ‖y‖ = 1 := hunit (p (i + 1) hi)
    have hc := unit_chord x y hx hy
    by_contra! hlarge
    have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (x := r / (n : ℝ) / 2) (y := angle x y / 2)
      (by linarith only [ht0, Real.pi_pos])
      (by linarith only [angle_le_pi x y])
      (by linarith only [hlarge])
    linarith only [hsmall, hsin, hc, hbound]
  -- Induction is the repeated angular triangle inequality.
  have hchain : ∀ (i : ℕ) (hi : i ≤ n),
      angle (f (p 0 (Nat.zero_le n))) (f (p i hi)) ≤ (i : ℝ) * (r / (n : ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hx : f (p 0 (Nat.zero_le n)) ≠ 0 := by
        intro hz
        have h := hunit (p 0 (Nat.zero_le n))
        rw [hz, norm_zero] at h
        norm_num at h
      simpa only [Nat.cast_zero, zero_mul, angle_self hx] using (le_refl (0 : ℝ))
    | succ i ih =>
      intro hi
      have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
      calc
        angle (f (p 0 (Nat.zero_le n))) (f (p (i + 1) hi)) ≤
            angle (f (p 0 (Nat.zero_le n))) (f (p i hi')) +
              angle (f (p i hi')) (f (p (i + 1) hi)) :=
          angle_le_angle_add_angle _ _ _
        _ ≤ (i : ℝ) * (r / (n : ℝ)) + r / (n : ℝ) :=
          add_le_add (ih hi') (hstep i hi)
        _ = ((i + 1 : ℕ) : ℝ) * (r / (n : ℝ)) := by push_cast; ring
  have hfinal := hchain n (le_refl n)
  rw [hp0, hpn] at hfinal
  have hmul : (n : ℝ) * (r / (n : ℝ)) = r := by
    field_simp [hnz] <;> ring
  rw [hmul] at hfinal
  change a ≤ r at hfinal
  exact (not_lt_of_ge hfinal) hra

end SphereAngle

#print axioms SphereAngle.angle_endpoints_le_lipschitz
