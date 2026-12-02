/-
Amleh–Camouzis–Ladas (2008), §2, Conjecture 2.3. Manuscript: https://doi.org/10.5281/zenodo.24725282. The original second-order problem, not the higher-order extension.
Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Conjecture 2.3, Amleh--Camouzis--Ladas (2008), Eq. (2.1).
This formalizes the original second-order conjecture, not the higher-order extension.
The original manuscript's rational Lyapunov function is rescaled to avoid
normalization denominators. The initial window is indexed by 0,1 instead of -1,0.
-/

open Filter Set Function
open scoped Topology

namespace RationalConjecture23

noncomputable section

set_option maxHeartbeats 0

/-- Write the parameter α as A*c. The first argument of the window is older. -/
def step (A c u v : ℝ) : ℝ := (v + A * (c / u)) / (A + v)

def radius (c t : ℝ) : ℝ := max t (c / t)

def D (c t : ℝ) : ℝ := t^2 - 2*c*t + c

def V (A c u v : ℝ) : ℝ :=
  u*v*(2*A*c + u*v) / (D c u * D c v)

lemma step_pos {A c u v : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) : 0 < step A c u v := by
  unfold step
  positivity

lemma step_cross {A c u v : ℝ} (hA : 0 < A) (hu : 0 < u) (hv : 0 < v) :
    (A+v)*u*step A c u v = A*c+v*u := by
  have hd : A+v ≠ 0 := (add_pos hA hv).ne'
  unfold step
  field_simp [hu.ne', hd]
  ring

/-- The reciprocal of a positive weighted arithmetic mean is bounded by the
weighted mean of the reciprocals. Here the two inputs are 1 and c/u. -/
lemma reciprocal_step {A c u v : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) :
    c / step A c u v ≤ (v*c+A*u)/(A+v) := by
  have hd : 0 < A+v := add_pos hA hv
  have hz : 0 < step A c u v := step_pos hA hc hu hv
  have hid : (v*c+A*u)*(v+A*(c/u))-c*(A+v)^2 =
      A*v*(u-c)^2/u := by
    field_simp [hu.ne']
    ring
  have hnn : 0 ≤ A*v*(u-c)^2/u := by positivity
  have hp : c*(A+v)^2 ≤ (v*c+A*u)*(v+A*(c/u)) := by
    apply sub_nonneg.mp
    rw [hid]
    exact hnn
  apply (div_le_iff₀ hz).2
  calc
    c ≤ ((v*c+A*u)*(v+A*(c/u)))/(A+v)^2 :=
      (le_div_iff₀ (by positivity : 0 < (A+v)^2)).2 hp
    _ = ((v*c+A*u)/(A+v))*step A c u v := by
      unfold step
      field_simp [hd.ne']

/-- The manuscript's logarithmic trapping argument in algebraic coordinates. -/
lemma step_radius {A c u v R H : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (h1 : 1 ≤ H) (hcH : c ≤ H)
    (hr : radius c u ≤ R) :
    radius c (step A c u v) ≤ (v*H+A*R)/(A+v) := by
  have hd : 0 < A+v := add_pos hA hv
  have huR : u ≤ R := (le_max_left u (c/u)).trans hr
  have hcR : c/u ≤ R := (le_max_right u (c/u)).trans hr
  unfold radius
  apply max_le
  · unfold step
    apply (div_le_div_iff_of_pos_right hd).2
    have hleft := mul_le_mul_of_nonneg_left h1 hv.le
    have hright := mul_le_mul_of_nonneg_left hcR hA.le
    linarith
  · apply (reciprocal_step hA hc hu hv).trans
    apply (div_le_div_iff_of_pos_right hd).2
    have hleft := mul_le_mul_of_nonneg_left hcH hv.le
    have hright := mul_le_mul_of_nonneg_left huR hA.le
    linarith

/-- A positive bounded trapping interval and convergence of its radius to
max(1,c). In particular every cluster value lies between min(1,c) and max(1,c). -/
lemma orbit_box {A c : ℝ} {x : ℕ → ℝ} (hA : 0 < A) (hc : 0 < c)
    (hx : ∀ n, 0 < x n)
    (hr : ∀ n, x (n+2) = step A c (x n) (x (n+1))) :
    ∃ (m M : ℝ) (R : ℕ → ℝ),
      0 < m ∧ (∀ n, m ≤ x n ∧ x n ≤ M) ∧
      Tendsto R atTop (𝓝 (max 1 c)) ∧
      (∀ n, 0 < R n ∧ c/R n ≤ x n ∧ x n ≤ R n) := by
  let H : ℝ := max 1 c
  let R : ℕ → ℝ := fun n => max H (max (radius c (x n)) (radius c (x (n+1))))
  have h1 : 1 ≤ H := le_max_left _ _
  have hcH : c ≤ H := le_max_right _ _
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one h1
  have hH (n : ℕ) : H ≤ R n := le_max_left _ _
  have hRpos (n : ℕ) : 0 < R n := hHp.trans_le (hH n)
  have hrad (n : ℕ) : radius c (x n) ≤ R n :=
    (le_max_left _ _).trans (le_max_right H _)
  have hrad' (n : ℕ) : radius c (x (n+1)) ≤ R n :=
    (le_max_right _ _).trans (le_max_right H _)
  have hnew (n : ℕ) : radius c (x (n+2)) ≤
      (x (n+1)*H+A*R n)/(A+x (n+1)) := by
    rw [hr n]
    -- Use the recurrence only on the new entry; R is left opaque.
    exact step_radius hA hc (hx n) (hx (n+1)) h1 hcH (hrad n)
  have hsucc (n : ℕ) : R (n+1) ≤ R n := by
    have hnew' : radius c (x (n+2)) ≤ R n := by
      apply (hnew n).trans
      apply (div_le_iff₀ (add_pos hA (hx (n+1)))).2
      have hh := mul_le_mul_of_nonneg_left (hH n) (hx (n+1)).le
      nlinarith only [hh]
    change max H (max (radius c (x (n+1))) (radius c (x (n+2)))) ≤ R n
    exact max_le (hH n) (max_le (hrad' n) hnew')
  have hanti : Antitone R := antitone_nat_of_succ_le hsucc
  have hu (n : ℕ) : x n ≤ R n := (le_max_left _ _).trans (hrad n)
  have hl (n : ℕ) : c/R n ≤ x n := by
    have h := (div_le_iff₀ (hx n)).1 ((le_max_right (x n) (c/x n)).trans (hrad n))
    apply (div_le_iff₀ (hRpos n)).2
    simpa only [mul_comm] using h
  let M : ℝ := R 0
  let m : ℝ := c/M
  have hMp : 0 < M := hRpos 0
  have hm : 0 < m := div_pos hc hMp
  have hR0 (n : ℕ) : R n ≤ M := hanti (Nat.zero_le n)
  have hb (n : ℕ) : m ≤ x n ∧ x n ≤ M := by
    constructor
    · exact (div_le_div_of_nonneg_left hc.le (hRpos n) (hR0 n)).trans (hl n)
    · exact (hu n).trans (hR0 n)
  let q : ℝ := A/(A+m)
  have hq : 0 < q := div_pos hA (add_pos hA hm)
  have hq1 : q < 1 := (div_lt_iff₀ (add_pos hA hm)).2 (by linarith)
  have hcontract (n : ℕ) : radius c (x (n+2)) ≤ H+q*(R n-H) := by
    calc
      _ ≤ (x (n+1)*H+A*R n)/(A+x (n+1)) := hnew n
      _ = H+(A/(A+x (n+1)))*(R n-H) := by
        field_simp [(add_pos hA (hx (n+1))).ne']
        ring
      _ ≤ H+q*(R n-H) := by
        have hq' : A/(A+x (n+1)) ≤ q :=
          div_le_div_of_nonneg_left hA.le (add_pos hA hm)
            (add_le_add_right (hb (n+1)).1 A)
        exact add_le_add_right (mul_le_mul_of_nonneg_right hq' (sub_nonneg.mpr (hH n))) H
  have htwo (n : ℕ) : R (n+2) ≤ H+q*(R n-H) := by
    have hh : H ≤ H+q*(R n-H) := by
      have := mul_nonneg hq.le (sub_nonneg.mpr (hH n))
      linarith
    have h3 : radius c (x (n+3)) ≤ H+q*(R n-H) := by
      apply (hcontract (n+1)).trans
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hsucc n) H) hq.le) H
    change max H (max (radius c (x (n+2))) (radius c (x (n+3)))) ≤ _
    exact max_le hh (max_le (hcontract n) h3)
  let L : ℝ := ⨅ n : ℕ, R n
  have hLb : BddBelow (Set.range R) := ⟨H, by
    rintro _ ⟨n, rfl⟩
    exact hH n⟩
  have hlim : Tendsto R atTop (𝓝 L) := tendsto_atTop_ciInf hanti hLb
  have hlim2 : Tendsto (fun n : ℕ => R (n+2)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 2).2 hlim
  have hright : Tendsto (fun n : ℕ => H+q*(R n-H)) atTop (𝓝 (H+q*(L-H))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim.sub tendsto_const_nhds))
  have hHL : H ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hH)
  have hineq : L ≤ H+q*(L-H) := le_of_tendsto_of_tendsto hlim2 hright
    (Eventually.of_forall htwo)
  have heq : L = H := by
    apply le_antisymm _ hHL
    by_contra hnot
    have hLH : H < L := lt_of_not_ge hnot
    have hprod := mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hLH)
    nlinarith only [hprod, hineq]
  have hlimH : Tendsto R atTop (𝓝 H) := by
    simpa only [heq] using hlim
  exact ⟨m, M, R, hm, hb, hlimH, fun n => ⟨hRpos n, hl n, hu n⟩⟩

lemma D_tendsto {c t : ℝ} {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 t)) :
    Tendsto (fun n => D c (f n)) atTop (𝓝 (D c t)) := by
  unfold D
  exact ((hf.pow 2).sub (tendsto_const_nhds.mul hf)).add tendsto_const_nhds

/-- Convexity of D, in elementary algebraic form. -/
lemma D_le_endpoints {c l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    D c t ≤ max (D c l) (D c u) := by
  by_cases h : t ≤ c
  · apply le_trans _ (le_max_left (D c l) (D c u))
    have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl)
      (show t+l-2*c ≤ 0 by linarith)
    unfold D
    nlinarith only [hprod]
  · apply le_trans _ (le_max_right (D c l) (D c u))
    have htc : c < t := lt_of_not_ge h
    have hprod := mul_nonneg (sub_nonneg.mpr hu)
      (show u+t-2*c ≥ 0 by linarith)
    unfold D
    nlinarith only [hprod]

/-- Away from c=1, D has a uniform nonzero sign on the orbit's tail. -/
lemma eventual_D {c : ℝ} {x R : ℕ → ℝ} (hc : 0 < c) (hne : c ≠ 1)
    (hR : Tendsto R atTop (𝓝 (max 1 c)))
    (hb : ∀ n, 0 < R n ∧ c/R n ≤ x n ∧ x n ≤ R n) :
    ∃ (s δ : ℝ), (s = 1 ∨ s = -1) ∧ 0 < δ ∧
      ∀ᶠ n in atTop, δ ≤ s*D c (x n) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨1, c*(1-c), Or.inl rfl, mul_pos hc (sub_pos.mpr hlt), ?_⟩
    exact Eventually.of_forall (fun n => by
      unfold D
      nlinarith only [sq_nonneg (x n-c)])
  · let δ : ℝ := (c-1)/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hR' : Tendsto R atTop (𝓝 c) := by simpa [max_eq_right hgt.le] using hR
    have hl : Tendsto (fun n : ℕ => c/R n) atTop (𝓝 (1:ℝ)) := by
      have hh := (tendsto_const_nhds (x := c)).div hR' hc.ne'
      change Tendsto (fun n : ℕ => c / R n) atTop (𝓝 (c/c)) at hh
      simpa [hc.ne'] using hh
    have hDL : D c 1 < -δ := by dsimp [D, δ]; nlinarith
    have hDU : D c c < -δ := by
      dsimp [D, δ]
      nlinarith [sq_nonneg (c-1)]
    have el := (tendsto_order.1 (D_tendsto (c := c) hl)).2 (-δ) hDL
    have eu := (tendsto_order.1 (D_tendsto (c := c) hR')).2 (-δ) hDU
    refine ⟨-1, δ, Or.inr rfl, hδ, ?_⟩
    filter_upwards [el, eu] with n hln hun
    have h := D_le_endpoints (c := c) (hb n).2.1 (hb n).2.2
    have hh : max (D c (c/R n)) (D c (R n)) ≤ -δ := max_le hln.le hun.le
    have hfin := h.trans hh
    linarith

/-- Exact rescaling of the manuscript's dissipation identity. -/
lemma V_diff {A c u v z : ℝ} (hr : (A+v)*u*z = A*c+v*u)
    (hu : D c u ≠ 0) (hv : D c v ≠ 0) (hz : D c z ≠ 0) :
    V A c v z - V A c u v =
      c*v^2*(z-u)^2/(D c u*D c v*D c z) := by
  have hnum : v*z*(2*A*c+v*z)*D c u - u*v*(2*A*c+u*v)*D c z =
      c*v^2*(z-u)^2 := by
    calc
      _ = c*v^2*(z-u)^2 - 2*c*v*(z-u)*((A+v)*u*z-(A*c+v*u)) := by
        unfold D
        ring
      _ = _ := by rw [hr, sub_self, mul_zero, sub_zero]
  calc
    V A c v z - V A c u v =
        (v*z*(2*A*c+v*z)*D c u-u*v*(2*A*c+u*v)*D c z)/
          (D c u*D c v*D c z) := by
      unfold V
      field_simp [hu, hv, hz]
    _ = _ := by rw [hnum]

lemma root_unique {A c u v : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v)
    (hru : u^2*(A+u-1) = A*c) (hrv : v^2*(A+v-1) = A*c) : u = v := by
  have hpos : 0 < A*c := mul_pos hA hc
  have aux : ∀ p q : ℝ, 0 < p → 0 < q →
      p^2*(A+p-1) = A*c → q^2*(A+q-1) = A*c → p < q → False := by
    intro p q hp hq hpR hqR hpq
    have hp2 : 0 < p^2 := by positivity
    have hpF : 0 < A+p-1 := by
      by_contra h
      have hn := mul_nonpos_of_nonneg_of_nonpos hp2.le (le_of_not_gt h)
      linarith
    have hpq2 : p^2 < q^2 := by
      have hh := mul_pos (sub_pos.mpr hpq) (add_pos hq hp)
      nlinarith only [hh]
    have hlt : p^2*(A+p-1) < q^2*(A+q-1) :=
      (mul_lt_mul_of_pos_right hpq2 hpF).trans
        (mul_lt_mul_of_pos_left (by linarith : A+p-1 < A+q-1) (by positivity : 0 < q^2))
    rw [hpR, hqR] at hlt
    exact (lt_irrefl _ hlt)
  rcases lt_trichotomy u v with h | h | h
  · exact (aux u v hu hv hru hrv h).elim
  · exact h
  · exact (aux v u hv hu hrv hru h).elim

lemma step_tendsto {A c u v : ℝ} {f g : ℕ → ℝ} (hA : 0 < A)
    (hu : 0 < u) (hv : 0 < v)
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v)) :
    Tendsto (fun n => step A c (f n) (g n)) atTop (𝓝 (step A c u v)) := by
  unfold step
  exact (hg.add (tendsto_const_nhds.mul (tendsto_const_nhds.div hf hu.ne'))).div
    (tendsto_const_nhds.add hg) (add_pos hA hv).ne'

/-- On a compact positive tail where D is separated from zero, the signed
potential is monotone and bounded. Its vanishing increments force every
limiting window to be a constant equilibrium window. -/
lemma converge_tail {A c m M s δ : ℝ} {x : ℕ → ℝ}
    (hA : 0 < A) (hc : 0 < c) (hm : 0 < m)
    (hb : ∀ n, m ≤ x n ∧ x n ≤ M)
    (hr : ∀ n, x (n+2) = step A c (x n) (x (n+1)))
    (hs : s = 1 ∨ s = -1) (hδ : 0 < δ)
    (hD : ∀ n, δ ≤ s*D c (x n)) :
    ∃ r : ℝ, Tendsto x atTop (𝓝 r) := by
  classical
  have hx (n : ℕ) : 0 < x n := hm.trans_le (hb n).1
  have hM : 0 < M := (hx 0).trans_le (hb 0).2
  have hs2 : s*s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsp (n : ℕ) : 0 < s*D c (x n) := hδ.trans_le (hD n)
  have hd (n : ℕ) : D c (x n) ≠ 0 := by
    intro hh
    have hp := hsp n
    simp [hh] at hp
  have hpair (n : ℕ) : δ^2 ≤ D c (x n)*D c (x (n+1)) := by
    calc
      δ^2 = δ*δ := by ring
      _ ≤ (s*D c (x n))*(s*D c (x (n+1))) :=
        mul_le_mul (hD n) (hD (n+1)) hδ.le (hsp n).le
      _ = (s*s)*(D c (x n)*D c (x (n+1))) := by ring
      _ = _ := by rw [hs2, one_mul]
  have hpairp (n : ℕ) : 0 < D c (x n)*D c (x (n+1)) :=
    lt_of_lt_of_le (by positivity : 0 < δ^2) (hpair n)
  let W : ℕ → ℝ := fun n => s*V A c (x n) (x (n+1))
  let C : ℝ := M*M*(2*A*c+M*M)/δ^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV0 (n : ℕ) : 0 ≤ V A c (x n) (x (n+1)) := by
    have hxn := hx n
    have hx1 := hx (n+1)
    unfold V
    exact div_nonneg (by positivity) (hpairp n).le
  have hVb (n : ℕ) : V A c (x n) (x (n+1)) ≤ C := by
    have hxn := hx n
    have hx1 := hx (n+1)
    have hp : x n*x (n+1) ≤ M*M :=
      mul_le_mul (hb n).2 (hb (n+1)).2 (hx (n+1)).le hM.le
    have hnum : x n*x (n+1)*(2*A*c+x n*x (n+1)) ≤ M*M*(2*A*c+M*M) :=
      mul_le_mul hp (add_le_add_right hp (2*A*c)) (by positivity) (by positivity)
    dsimp only [V, C]
    calc
      _ ≤ (x n*x (n+1)*(2*A*c+x n*x (n+1)))/δ^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpair n)
      _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  have hWb (n : ℕ) : W n ≤ C := by
    rcases hs with hs | hs
    · simpa [W, hs] using hVb n
    · have h := hV0 n
      dsimp [W]
      rw [hs]
      linarith
  have hcross (n : ℕ) : (A+x (n+1))*x n*x (n+2) = A*c+x (n+1)*x n := by
    -- Rewrite the new value using the recurrence.
    rw [hr n]
    exact step_cross hA (hx n) (hx (n+1))
  have hDen (n : ℕ) : 0 < s*(D c (x n)*D c (x (n+1))*D c (x (n+2))) := by
    rw [show s*(D c (x n)*D c (x (n+1))*D c (x (n+2))) =
      (s*D c (x n))*(D c (x (n+1))*D c (x (n+2))) by ring]
    exact mul_pos (hsp n) (hpairp (n+1))
  have hdiff (n : ℕ) : W (n+1)-W n =
      c*(x (n+1))^2*(x (n+2)-x n)^2/
        (s*(D c (x n)*D c (x (n+1))*D c (x (n+2)))) := by
    change s*V A c (x (n+1)) (x (n+2))-s*V A c (x n) (x (n+1)) = _
    rw [← mul_sub, V_diff (hcross n) (hd n) (hd (n+1)) (hd (n+2))]
    rcases hs with hs | hs
    · simp [hs]
    · rw [hs]
      field_simp [hd n, hd (n+1), hd (n+2)]
  have hmono : Monotone W := monotone_nat_of_le_succ (fun n => by
    have hp : 0 ≤ c*(x (n+1))^2*(x (n+2)-x n)^2/
        (s*(D c (x n)*D c (x (n+1))*D c (x (n+2)))) :=
      div_nonneg (by positivity) (hDen n).le
    have he := hdiff n
    linarith)
  have hwb : BddAbove (Set.range W) := ⟨C, by
    rintro _ ⟨n, rfl⟩
    exact hWb n⟩
  let L : ℝ := ⨆ n : ℕ, W n
  have hlim : Tendsto W atTop (𝓝 L) := tendsto_atTop_ciSup hmono hwb
  have hlim1 : Tendsto (fun n : ℕ => W (n+1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 hlim
  have hinc : Tendsto (fun n : ℕ => W (n+1)-W n) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self] using hlim1.sub hlim
  have heq (n : ℕ) : (W (n+1)-W n)*
      (s*(D c (x n)*D c (x (n+1))*D c (x (n+2)))) =
      c*(x (n+1))^2*(x (n+2)-x n)^2 :=
    (eq_div_iff (hDen n).ne').1 (hdiff n)
  -- Any three consecutive subsequential limits satisfy z=u.
  have hforce : ∀ (φ : ℕ → ℕ) (u v z : ℝ),
      Tendsto φ atTop atTop → 0 < v →
      Tendsto (fun n => x (φ n)) atTop (𝓝 u) →
      Tendsto (fun n => x (φ n+1)) atTop (𝓝 v) →
      Tendsto (fun n => x (φ n+2)) atTop (𝓝 z) → z = u := by
    intro φ u v z hφ hv hu' hv' hz'
    have hprod : Tendsto (fun n : ℕ => s*(D c (x (φ n))*D c (x (φ n+1))*D c (x (φ n+2))))
        atTop (𝓝 (s*(D c u*D c v*D c z))) :=
      tendsto_const_nhds.mul
        (((D_tendsto (c := c) hu').mul (D_tendsto (c := c) hv')).mul (D_tendsto (c := c) hz'))
    have hleft : Tendsto (fun n : ℕ => (W (φ n+1)-W (φ n))*
        (s*(D c (x (φ n))*D c (x (φ n+1))*D c (x (φ n+2))))) atTop (𝓝 (0:ℝ)) := by
      simpa only [Function.comp_apply, zero_mul] using (hinc.comp hφ).mul hprod
    have hright : Tendsto (fun n : ℕ => c*(x (φ n+1))^2*(x (φ n+2)-x (φ n))^2)
        atTop (𝓝 (c*v^2*(z-u)^2)) :=
      (tendsto_const_nhds.mul (hv'.pow 2)).mul ((hz'.sub hu').pow 2)
    have hzlim : Tendsto (fun n : ℕ => c*(x (φ n+1))^2*(x (φ n+2)-x (φ n))^2)
        atTop (𝓝 (0:ℝ)) := hleft.congr (fun n => heq (φ n))
    have hz0 : c*v^2*(z-u)^2 = 0 := tendsto_nhds_unique hright hzlim
    have hcv : 0 < c*v^2 := by positivity
    have hsq : (z-u)^2 = 0 := (mul_eq_zero.mp hz0).resolve_left hcv.ne'
    exact sub_eq_zero.mp (by simpa only [pow_two, mul_eq_zero, or_self] using hsq)
  let K : Set (ℝ × ℝ) := Set.Icc m M ×ˢ Set.Icc m M
  let pseq : ℕ → ℝ × ℝ := fun n => (x n, x (n+1))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hk (n : ℕ) : pseq n ∈ K := ⟨hb n, hb (n+1)⟩
  have hcluster : ∀ (p : ℝ × ℝ) (φ : ℕ → ℕ), p ∈ K → StrictMono φ →
      Tendsto (pseq ∘ φ) atTop (𝓝 p) →
      0 < p.1 ∧ p.1^2*(A+p.1-1) = A*c := by
    intro p φ hp hφ ht
    have hp' : (m ≤ p.1 ∧ p.1 ≤ M) ∧ (m ≤ p.2 ∧ p.2 ≤ M) := hp
    have hu : 0 < p.1 := hm.trans_le hp'.1.1
    have hv : 0 < p.2 := hm.trans_le hp'.2.1
    have hu' : Tendsto (fun n => x (φ n)) atTop (𝓝 p.1) := ht.fst_nhds
    have hv' : Tendsto (fun n => x (φ n+1)) atTop (𝓝 p.2) := ht.snd_nhds
    let z := step A c p.1 p.2
    let t := step A c p.2 z
    have hz : 0 < z := step_pos hA hc hu hv
    have hz' : Tendsto (fun n => x (φ n+2)) atTop (𝓝 z) :=
      (step_tendsto (A := A) (c := c) hA hu hv hu' hv').congr (fun n => (hr (φ n)).symm)
    have ht' : Tendsto (fun n => x (φ n+3)) atTop (𝓝 t) :=
      (step_tendsto (A := A) (c := c) hA hv hz hv' hz').congr (fun n => (hr (φ n+1)).symm)
    have hz_eq : z = p.1 := hforce φ p.1 p.2 z hφ.tendsto_atTop hv hu' hv' hz'
    have hφ1 : StrictMono (fun n => φ n+1) := fun _ _ h => Nat.add_lt_add_right (hφ h) 1
    have ht_eq : t = p.2 := hforce (fun n => φ n+1) p.2 z t hφ1.tendsto_atTop hz hv' hz' ht'
    have hc1 : (A+p.2)*p.1*z = A*c+p.2*p.1 := step_cross hA hu hv
    have hc2 : (A+z)*p.2*t = A*c+z*p.2 := step_cross hA hv hz
    rw [hz_eq] at hc1 hc2
    rw [ht_eq] at hc2
    have hfactor : (p.1-p.2)*(A*(p.1+p.2)+p.1*p.2) = 0 := by
      nlinarith only [hc1, hc2]
    have hpositive : 0 < A*(p.1+p.2)+p.1*p.2 := by positivity
    have huv0 : p.1-p.2 = 0 := (mul_eq_zero.mp hfactor).resolve_right hpositive.ne'
    have huv : p.1 = p.2 := sub_eq_zero.mp huv0
    refine ⟨hu, ?_⟩
    rw [← huv] at hc1
    nlinarith only [hc1]
  obtain ⟨p, hp, φ, hφ, ht⟩ := hK.tendsto_subseq hk
  obtain ⟨hp0, hpr⟩ := hcluster p φ hp hφ ht
  refine ⟨p.1, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    by_contra hnot
    have hf : ∃ᶠ n in atTop, x n ≤ a := by
      simpa only [Filter.Frequently, not_le] using hnot
    have hclosed : IsClosed {q : ℝ × ℝ | q.1 ≤ a} :=
      isClosed_le continuous_fst continuous_const
    have hK' : IsCompact (K ∩ {q : ℝ × ℝ | q.1 ≤ a}) := hK.inter_right hclosed
    have hf' : ∃ᶠ n in atTop, pseq n ∈ K ∩ {q : ℝ × ℝ | q.1 ≤ a} :=
      hf.mono (fun n hn => ⟨hk n, hn⟩)
    obtain ⟨q, hq, ψ, hψ, hqt⟩ := hK'.tendsto_subseq' hf'
    obtain ⟨hq0, hqr⟩ := hcluster q ψ hq.1 hψ hqt
    have hsame := root_unique hA hc hq0 hp0 hqr hpr
    have hqa : q.1 ≤ a := hq.2
    linarith
  · intro a ha
    by_contra hnot
    have hf : ∃ᶠ n in atTop, a ≤ x n := by
      simpa only [Filter.Frequently, not_le] using hnot
    have hclosed : IsClosed {q : ℝ × ℝ | a ≤ q.1} :=
      isClosed_le continuous_const continuous_fst
    have hK' : IsCompact (K ∩ {q : ℝ × ℝ | a ≤ q.1}) := hK.inter_right hclosed
    have hf' : ∃ᶠ n in atTop, pseq n ∈ K ∩ {q : ℝ × ℝ | a ≤ q.1} :=
      hf.mono (fun n hn => ⟨hk n, hn⟩)
    obtain ⟨q, hq, ψ, hψ, hqt⟩ := hK'.tendsto_subseq' hf'
    obtain ⟨hq0, hqr⟩ := hcluster q ψ hq.1 hψ hqt
    have hsame := root_unique hA hc hq0 hp0 hqr hpr
    have hqa : a ≤ q.1 := hq.2
    linarith

/-- All positive solutions, all positive parameter pairs. -/
theorem conjecture23_positive (α A : ℝ) (hα : 0 < α) (hA : 0 < A)
    (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hrec : ∀ n, x (n+2) = (α+x (n+1)*x n)/((A+x (n+1))*x n)) :
    ∃ r : ℝ, Tendsto x atTop (𝓝 r) := by
  let c : ℝ := α/A
  have hc : 0 < c := div_pos hα hA
  have hAc : A*c = α := by
    dsimp [c]
    field_simp [hA.ne']
  have hr (n : ℕ) : x (n+2) = step A c (x n) (x (n+1)) := by
    rw [hrec n, ← hAc]
    unfold step
    field_simp [(hx n).ne', (add_pos hA (hx (n+1))).ne']
    ring
  obtain ⟨m, M, R, hm, hb, hR, hbR⟩ := orbit_box hA hc hx hr
  by_cases he : c = 1
  · have hR1 : Tendsto R atTop (𝓝 (1:ℝ)) := by simpa [he] using hR
    have hl : Tendsto (fun n : ℕ => c/R n) atTop (𝓝 (1:ℝ)) := by
      have hh := (tendsto_const_nhds (x := c)).div hR1 (by norm_num : (1:ℝ) ≠ 0)
      change Tendsto (fun n : ℕ => c / R n) atTop (𝓝 (c/1)) at hh
      simpa [he] using hh
    exact ⟨1, tendsto_of_tendsto_of_tendsto_of_le_of_le hl hR1
      (fun n => (hbR n).2.1) (fun n => (hbR n).2.2)⟩
  · obtain ⟨s, δ, hs, hδ, ht⟩ := eventual_D hc he hR hbR
    obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    let y : ℕ → ℝ := fun n => x (n+N)
    have hyb (n : ℕ) : m ≤ y n ∧ y n ≤ M := hb (n+N)
    have hyr (n : ℕ) : y (n+2) = step A c (y n) (y (n+1)) := by
      dsimp [y]
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr (n+N)
    have hyD (n : ℕ) : δ ≤ s*D c (y n) := hN (n+N) (by omega)
    obtain ⟨r, hrlim⟩ := converge_tail hA hc hm hyb hyr hs hδ hyD
    exact ⟨r, (tendsto_add_atTop_iff_nat N).1 hrlim⟩

/-- Exact original question: nonnegative initial values with positive
 denominators. No extra dynamical hypotheses. Eq. #13 uses α,A > 0.
 x 0 represents x_{-1} in the paper, x 1 represents x_0. -/
theorem conjecture23 (α A : ℝ) (hα : 0 < α) (hA : 0 < A)
    (x : ℕ → ℝ) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1)
    (hden : ∀ n, 0 < (A+x (n+1))*x n)
    (hrec : ∀ n, x (n+2) = (α+x (n+1)*x n)/((A+x (n+1))*x n)) :
    ∃ r : ℝ, Tendsto x atTop (𝓝 r) := by
  have hnn : ∀ n : ℕ, 0 ≤ x n ∧ 0 ≤ x (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change 0 ≤ x (n+2)
      rw [hrec n]
      exact div_nonneg (add_nonneg hα.le (mul_nonneg ih.2 ih.1)) (hden n).le
  have hx (n : ℕ) : 0 < x n := by
    by_contra hn
    have hz : x n = 0 := le_antisymm (le_of_not_gt hn) (hnn n).1
    have h := hden n
    simp [hz] at h
  exact conjecture23_positive α A hα hA x hx hrec

end

end RationalConjecture23

#print axioms RationalConjecture23.conjecture23_positive
#print axioms RationalConjecture23.conjecture23
