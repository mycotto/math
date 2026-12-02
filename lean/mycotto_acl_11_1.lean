import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Amleh–Camouzis–Ladas (2008), Part 2, Conjecture 11.1

Equation (11.1), p. 214. Companion manuscript: https://doi.org/10.5281/zenodo.24725143.
Lean 4.33.1; Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.

 Natural-number indexing is shifted by one:
`x 0` denotes the original `x_{-1}` and `x 1` denotes `x_0`.

Proof: the ratio linearization from the repository manuscript, normalized
at a positive root of the characteristic cubic. Three-step interval
contraction replaces Perron–Frobenius theory.

The final theorem has only positive parameters, positive initial values,
and the original recurrence as hypotheses.
-/

open Filter Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable section

namespace ACL11

/-- Existence of a positive characteristic root, without parameter restrictions. -/
private theorem exists_pos_root (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ r : ℝ, 0 < r ∧ r ^ 3 = β * r ^ 2 + r + α := by
  let f : ℝ → ℝ := fun t => t ^ 3 - β * t ^ 2 - t - α
  let R : ℝ := β + α + 2
  have hRpos : 0 < R := by dsimp [R]; linarith
  have hRα : α + 1 < R := by dsimp [R]; linarith
  have hRβ : 1 < R - β := by dsimp [R]; linarith
  have hR2 : R + α < R ^ 2 := by
    nlinarith only [sq_nonneg (R - 1), hRα]
  have hR3 : R ^ 2 < R ^ 2 * (R - β) := by
    have hsq : 0 < R ^ 2 := by positivity
    simpa only [mul_one] using mul_lt_mul_of_pos_left hRβ hsq
  have hf0 : f 0 ≤ 0 := by dsimp [f]; linarith
  have hfR : 0 ≤ f R := by
    dsimp [f]
    nlinarith only [hR2, hR3]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz : (0 : ℝ) ∈ f '' Icc 0 R :=
    intermediate_value_Icc hRpos.le hf.continuousOn ⟨hf0, hfR⟩
  obtain ⟨r, hrI, hfr⟩ := hz
  have hr0 : 0 ≤ r := hrI.1
  have hr : 0 < r := by
    by_contra! h
    have heq : r = 0 := le_antisymm h hr0
    subst r
    dsimp [f] at hfr
    linarith
  refine ⟨r, hr, ?_⟩
  dsimp [f] at hfr
  nlinarith only [hfr]

/-- Cumulative normalized product: `z (n+1) / z n = x n / r`. -/
private def normalized (x : ℕ → ℝ) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => normalized x r n * x n / r

private theorem normalized_pos (x : ℕ → ℝ) (r : ℝ)
    (hx : ∀ n, 0 < x n) (hr : 0 < r) :
    ∀ n, 0 < normalized x r n := by
  intro n
  induction n with
  | zero => norm_num [normalized]
  | succ n ih =>
    change 0 < normalized x r n * x n / r
    exact div_pos (mul_pos ih (hx n)) hr

/-- Lower and upper endpoints of a three-term window. -/
private def lo (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (z n) (min (z (n + 1)) (z (n + 2)))

private def hi (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (z n) (max (z (n + 1)) (z (n + 2)))

private def diam (z : ℕ → ℝ) (n : ℕ) : ℝ := hi z n - lo z n

private theorem window_bounds (z : ℕ → ℝ) (n : ℕ) :
    (lo z n ≤ z n ∧ z n ≤ hi z n) ∧
    (lo z n ≤ z (n + 1) ∧ z (n + 1) ≤ hi z n) ∧
    (lo z n ≤ z (n + 2) ∧ z (n + 2) ≤ hi z n) := by
  unfold lo hi
  exact ⟨⟨min_le_left _ _, le_max_left _ _⟩,
    ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩,
    ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩⟩

private theorem window_inside (z : ℕ → ℝ) (n : ℕ) {L U : ℝ}
    (h0 : L ≤ z n ∧ z n ≤ U)
    (h1 : L ≤ z (n + 1) ∧ z (n + 1) ≤ U)
    (h2 : L ≤ z (n + 2) ∧ z (n + 2) ≤ U) :
    L ≤ lo z n ∧ hi z n ≤ U := by
  unfold lo hi
  exact ⟨le_min h0.1 (le_min h1.1 h2.1),
    max_le h0.2 (max_le h1.2 h2.2)⟩

private theorem diam_nonneg (z : ℕ → ℝ) (n : ℕ) : 0 ≤ diam z n := by
  have h := (window_bounds z n).1
  exact sub_nonneg.mpr (h.1.trans h.2)

/-- A convex average with at least δ weight at a common anchor `a`.
Subtracting this weight leaves a residual convex combination of mass 1-δ. -/
private theorem anchor_bounds {p q s δ L U a b c : ℝ}
    (hpδ : δ ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hsum : p + q + s = 1)
    (ha : L ≤ a ∧ a ≤ U) (hb : L ≤ b ∧ b ≤ U)
    (hc : L ≤ c ∧ c ≤ U) :
    δ * a + (1 - δ) * L ≤ p * a + q * b + s * c ∧
      p * a + q * b + s * c ≤ δ * a + (1 - δ) * U := by
  have hres : 0 ≤ p - δ := sub_nonneg.mpr hpδ
  constructor
  · calc
      δ * a + (1 - δ) * L = δ * a + ((p - δ) * L + q * L + s * L) := by
        rw [← hsum] <;> ring
      _ ≤ δ * a + ((p - δ) * a + q * b + s * c) :=
        add_le_add_right (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left ha.1 hres)
            (mul_le_mul_of_nonneg_left hb.1 hq))
          (mul_le_mul_of_nonneg_left hc.1 hs)) _
      _ = p * a + q * b + s * c := by ring
  · calc
      p * a + q * b + s * c = δ * a + ((p - δ) * a + q * b + s * c) := by ring
      _ ≤ δ * a + ((p - δ) * U + q * U + s * U) :=
        add_le_add_right (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left ha.2 hres)
            (mul_le_mul_of_nonneg_left hb.2 hq))
          (mul_le_mul_of_nonneg_left hc.2 hs)) _
      _ = δ * a + (1 - δ) * U := by rw [← hsum] <;> ring

private theorem average_bounds {p q s L U a b c : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hsum : p + q + s = 1)
    (ha : L ≤ a ∧ a ≤ U) (hb : L ≤ b ∧ b ≤ U)
    (hc : L ≤ c ∧ c ≤ U) :
    L ≤ p * a + q * b + s * c ∧ p * a + q * b + s * c ≤ U := by
  simpa using (anchor_bounds (δ := 0) hp hq hs hsum ha hb hc)

/-- Each update leaves the new window inside the old one. -/
private theorem window_step {z : ℕ → ℝ} {p q s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hsum : p + q + s = 1)
    (hrec : ∀ n : ℕ, z (n + 3) = p * z (n + 2) + q * z (n + 1) + s * z n)
    (n : ℕ) : lo z n ≤ lo z (n + 1) ∧ hi z (n + 1) ≤ hi z n := by
  obtain ⟨h0, h1, h2⟩ := window_bounds z n
  have h3 : lo z n ≤ z (n + 3) ∧ z (n + 3) ≤ hi z n := by
    rw [hrec n]
    exact average_bounds hp hq hs hsum h2 h1 h0
  exact window_inside z (n + 1) h1 h2 h3

/-- The next three values share the old last value as a common anchor.
Its direct weight in the three updates is respectively p, q, s. -/
private theorem diameter_three {z : ℕ → ℝ} {p q s δ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hsum : p + q + s = 1)
    (hδp : δ ≤ p) (hδq : δ ≤ q) (hδs : δ ≤ s)
    (hrec : ∀ n : ℕ, z (n + 3) = p * z (n + 2) + q * z (n + 1) + s * z n)
    (n : ℕ) : diam z (n + 3) ≤ (1 - δ) * diam z n := by
  obtain ⟨h0, h1, h2⟩ := window_bounds z n
  have h3 : lo z n ≤ z (n + 3) ∧ z (n + 3) ≤ hi z n := by
    rw [hrec n]
    exact average_bounds hp hq hs hsum h2 h1 h0
  have h4 : lo z n ≤ z (n + 4) ∧ z (n + 4) ≤ hi z n := by
    have he : z (n + 4) = p * z (n + 3) + q * z (n + 2) + s * z (n + 1) :=
      hrec (n + 1)
    rw [he]
    exact average_bounds hp hq hs hsum h3 h2 h1
  let L := δ * z (n + 2) + (1 - δ) * lo z n
  let U := δ * z (n + 2) + (1 - δ) * hi z n
  have h3t : L ≤ z (n + 3) ∧ z (n + 3) ≤ U := by
    dsimp [L, U]
    rw [hrec n]
    exact anchor_bounds hδp hq hs hsum h2 h1 h0
  have h4t : L ≤ z (n + 4) ∧ z (n + 4) ≤ U := by
    have he : z (n + 4) = q * z (n + 2) + p * z (n + 3) + s * z (n + 1) := by
      calc
        z (n + 4) = p * z (n + 3) + q * z (n + 2) + s * z (n + 1) := hrec (n + 1)
        _ = _ := by ring
    have hsum' : q + p + s = 1 := by linarith only [hsum]
    dsimp [L, U]
    rw [he]
    exact anchor_bounds hδq hp hs hsum' h2 h3 h1
  have h5t : L ≤ z (n + 5) ∧ z (n + 5) ≤ U := by
    have he : z (n + 5) = s * z (n + 2) + p * z (n + 4) + q * z (n + 3) := by
      calc
        z (n + 5) = p * z (n + 4) + q * z (n + 3) + s * z (n + 2) := hrec (n + 2)
        _ = _ := by ring
    have hsum' : s + p + q = 1 := by linarith only [hsum]
    dsimp [L, U]
    rw [he]
    exact anchor_bounds hδs hp hq hsum' h2 h4 h3
  have hnew := window_inside z (n + 3) h3t h4t h5t
  calc
    diam z (n + 3) ≤ U - L := sub_le_sub hnew.2 hnew.1
    _ = (1 - δ) * diam z n := by dsimp [U, L, diam]; ring

/-- Positive three-term averaging gives convergence of consecutive ratios.
A proof using an explicit geometric diameter bound, not a spectral theorem. -/
private theorem ratio_converges {z : ℕ → ℝ} {p q s r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hr : 0 < r)
    (hsum : p + q + s = 1) (hz : ∀ n, 0 < z n)
    (hrec : ∀ n : ℕ, z (n + 3) = p * z (n + 2) + q * z (n + 1) + s * z n) :
    Tendsto (fun n : ℕ => r * z (n + 1) / z n) atTop (𝓝 r) := by
  have hlo : Monotone (lo z) := monotone_nat_of_le_succ fun n =>
    (window_step hp.le hq.le hs.le hsum hrec n).1
  have hhi : Antitone (hi z) := antitone_nat_of_succ_le fun n =>
    (window_step hp.le hq.le hs.le hsum hrec n).2
  have hDmono : Antitone (diam z) := by
    intro i j hij
    exact sub_le_sub (hhi hij) (hlo hij)
  have hL : 0 < lo z 0 := by
    unfold lo
    exact lt_min_iff.mpr ⟨hz 0, lt_min_iff.mpr ⟨hz 1, hz 2⟩⟩
  let δ := min p (min q s)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min_iff.mpr ⟨hp, lt_min_iff.mpr ⟨hq, hs⟩⟩
  have hδp : δ ≤ p := min_le_left _ _
  have hδq : δ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hδlt : δ < 1 := by linarith only [hδp, hq, hs, hsum]
  let θ := 1 - δ
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith only [hδlt]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith only [hδpos]
  have h3 : ∀ n : ℕ, diam z (n + 3) ≤ θ * diam z n := fun n =>
    diameter_three hp.le hq.le hs.le hsum hδp hδq hδs hrec n
  have hblock : ∀ k : ℕ, diam z (3 * k) ≤ θ ^ k * diam z 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        diam z (3 * (k + 1)) = diam z (3 * k + 3) := by rw [Nat.mul_succ]
        _ ≤ θ * diam z (3 * k) := h3 (3 * k)
        _ ≤ θ * (θ ^ k * diam z 0) := mul_le_mul_of_nonneg_left ih hθ0
        _ = θ ^ (k + 1) * diam z 0 := by rw [pow_succ]; ring
  have hpow : Tendsto (fun k : ℕ => θ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  have hgeom : Tendsto (fun k : ℕ => θ ^ k * diam z 0) atTop (𝓝 0) := by
    have hh : Tendsto (fun k : ℕ => θ ^ k * diam z 0) atTop (𝓝 (0 * diam z 0)) :=
      hpow.mul tendsto_const_nhds
    simpa only [zero_mul] using hh
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htol : 0 < ε * lo z 0 / r := div_pos (mul_pos hε hL) hr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeom _ htol
  have hNsmall : θ ^ N * diam z 0 < ε * lo z 0 / r := by
    have hh := hN N le_rfl
    have hnonneg : 0 ≤ θ ^ N * diam z 0 := mul_nonneg (pow_nonneg hθ0 _) (diam_nonneg z 0)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hh
  refine ⟨3 * N, ?_⟩
  intro n hn
  have hDn : diam z n < ε * lo z 0 / r :=
    lt_of_le_of_lt ((hDmono hn).trans (hblock N)) hNsmall
  obtain ⟨h0, h1, h2⟩ := window_bounds z n
  have hnL : lo z 0 ≤ z n := (hlo (Nat.zero_le n)).trans h0.1
  have hdiff : |z (n + 1) - z n| ≤ diam z n := by
    apply abs_le.mpr
    unfold diam
    constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2]
  have he : r * z (n + 1) / z n - r = r * (z (n + 1) - z n) / z n := by
    field_simp [ne_of_gt (hz n)] <;> ring
  rw [Real.dist_eq, he, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (hz n)]
  apply (div_lt_iff₀ (hz n)).2
  calc
    r * |z (n + 1) - z n| ≤ r * diam z n := mul_le_mul_of_nonneg_left hdiff hr.le
    _ < r * (ε * lo z 0 / r) := mul_lt_mul_of_pos_left hDn hr
    _ = ε * lo z 0 := by field_simp [ne_of_gt hr] <;> ring
    _ ≤ ε * z n := mul_le_mul_of_nonneg_left hnL hε.le

/-- The exact original equation (11.1), with the index shifted by one.
All positive α, β and all positive initial values are allowed.
The conclusion gives a positive finite limit satisfying the equilibrium cubic. -/
theorem conjecture_11_1 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (x : ℕ → ℝ) (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hrec : ∀ n : ℕ,
      x (n + 2) = (α + β * x (n + 1) * x n + x n) / (x (n + 1) * x n)) :
    ∃ r : ℝ, 0 < r ∧ r ^ 3 = β * r ^ 2 + r + α ∧ Tendsto x atTop (𝓝 r) := by
  -- Positivity is a consequence of the initial values and recurrence.
  have hxpair : ∀ n : ℕ, 0 < x n ∧ 0 < x (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨hx0, hx1⟩
    | succ n ih =>
      change 0 < x (n + 1) ∧ 0 < x (n + 2)
      refine ⟨ih.2, ?_⟩
      have ha := ih.1
      have hb := ih.2
      rw [hrec n]
      exact div_pos (by positivity) (mul_pos hb ha)
  have hx : ∀ n, 0 < x n := fun n => (hxpair n).1
  obtain ⟨r, hr, hroot⟩ := exists_pos_root α β hα hβ
  let z := normalized x r
  have hz : ∀ n, 0 < z n := normalized_pos x r hx hr
  have hzstep : ∀ n : ℕ, z (n + 1) = z n * x n / r := fun _ => rfl
  let p := β / r
  let q := 1 / r ^ 2
  let s := α / r ^ 3
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hsum : p + q + s = 1 := by
    calc
      p + q + s = (β * r ^ 2 + r + α) / r ^ 3 := by
        dsimp [p, q, s]
        field_simp [ne_of_gt hr] <;> ring
      _ = r ^ 3 / r ^ 3 := congrArg (fun t : ℝ => t / r ^ 3) hroot.symm
      _ = 1 := div_self (pow_ne_zero 3 (ne_of_gt hr))
  -- This is precisely the linearization t_(n+3)=β t_(n+2)+t_(n+1)+α t_n,
  -- divided by the corresponding powers of r.
  have hzrec : ∀ n : ℕ, z (n + 3) = p * z (n + 2) + q * z (n + 1) + s * z n := by
    intro n
    have hmul : x (n + 2) * (x (n + 1) * x n) = α + β * x (n + 1) * x n + x n :=
      (eq_div_iff (ne_of_gt (mul_pos (hx (n + 1)) (hx n)))).mp (hrec n)
    have h1 : z (n + 1) = z n * x n / r := hzstep n
    have h2 : z (n + 2) = z (n + 1) * x (n + 1) / r := hzstep (n + 1)
    have h3 : z (n + 3) = z (n + 2) * x (n + 2) / r := hzstep (n + 2)
    calc
      z (n + 3) = z n * (x (n + 2) * (x (n + 1) * x n)) / r ^ 3 := by
        rw [h3, h2, h1]
        field_simp [ne_of_gt hr] <;> ring
      _ = z n * (α + β * x (n + 1) * x n + x n) / r ^ 3 := by rw [hmul]
      _ = p * z (n + 2) + q * z (n + 1) + s * z n := by
        rw [h2, h1]
        dsimp [p, q, s]
        field_simp [ne_of_gt hr] <;> ring
  have hlim := ratio_converges hp hq hs hr hsum hz hzrec
  have heq : (fun n : ℕ => r * z (n + 1) / z n) = x := by
    funext n
    change r * z (n + 1) / z n = x n
    rw [hzstep n]
    field_simp [ne_of_gt hr, ne_of_gt (hz n)] <;> ring
  refine ⟨r, hr, hroot, ?_⟩
  rw [heq] at hlim
  exact hlim

end ACL11

end

-- The kernel's transitive dependency audit, when run with the pinned toolchain.
#print axioms ACL11.conjecture_11_1
