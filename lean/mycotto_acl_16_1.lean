/-
Amleh–Camouzis–Ladas (2008), §16, Conjecture 16.1. Manuscript: https://doi.org/10.5281/zenodo.24725340. Global convergence without assuming a unique equilibrium.
Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

open Filter Set
open scoped Topology

namespace Conjecture16_1

noncomputable section

/-- The older entry is `y`, the newer entry is `x`. -/
def F (α β A x y : ℝ) : ℝ := (α + β * x * y + y) / (A + x * y)

/-- The index 0 here denotes the paper's index -1. -/
def Rec (α β A : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ n, u (n + 2) * (A + u (n + 1) * u n) =
    α + β * u (n + 1) * u n + u n

def shiftParam (α β A : ℝ) : ℝ := α + (1 - A) * β

private theorem shift_eq {α β A x y z : ℝ}
    (h : z * (A + x * y) = α + β * x * y + y) :
    (z - β) * (A + x * y) = y - β + shiftParam α β A := by
  unfold shiftParam
  linear_combination h

private theorem no_two_cycle {α β A a b : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (h1 : a * (A + b * a) = α + β * b * a + a)
    (h2 : b * (A + a * b) = α + β * a * b + b) : a = b := by
  have hpos : 0 < α + β * a * b := by positivity
  have he1 : a * (A + a * b - 1) = α + β * a * b := by
    linear_combination h1
  have he2 : b * (A + a * b - 1) = α + β * a * b := by
    linear_combination h2
  have hk : A + a * b - 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at he1
    linarith
  have hz : (a-b)*(A+a*b-1)=0 := by
    linear_combination he1 - he2
  rcases mul_eq_zero.mp hz with hz|hz
  · linarith
  · exact (hk hz).elim

private theorem bounds {α β A : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A)
    (hp : ∀ n, 0 < u n) (hr : Rec α β A u) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n, m ≤ u n ∧ u n ≤ M := by
  let m : ℝ := min (min (u 0) (u 1)) (min (α / A) β)
  have hm : 0 < m := by
    dsimp [m]
    exact lt_min (lt_min (hp 0) (hp 1)) (lt_min (div_pos hα hA) hβ)
  have hm0 : m ≤ u 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ u 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hmα : m * A ≤ α := (le_div_iff₀ hA).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hmβ : m ≤ β := (min_le_right _ _).trans (min_le_right _ _)
  have hlow : ∀ n, m ≤ u n := by
    intro n
    cases n with
    | zero => exact hm0
    | succ n =>
      cases n with
      | zero => exact hm1
      | succ n =>
        have hxy : 0 < u (n+1) * u n := mul_pos (hp _) (hp _)
        have hden : 0 < A + u (n+1) * u n := add_pos hA hxy
        have hmul := mul_le_mul_of_nonneg_right hmβ hxy.le
        apply (le_of_mul_le_mul_right ?_ hden)
        nlinarith only [hr n, hmα, hmul, (hp n).le]
  let B : ℝ := α / (m*m) + β + 1/m
  let M : ℝ := max (max (u 0) (u 1)) B
  have hB : B ≤ M := le_max_right _ _
  have hupp : ∀ n, u n ≤ M := by
    intro n
    cases n with
    | zero => exact (le_max_left _ _).trans (le_max_left _ _)
    | succ n =>
      cases n with
      | zero => exact (le_max_right _ _).trans (le_max_left _ _)
      | succ n =>
        have hxy : 0 < u (n+1) * u n := mul_pos (hp _) (hp _)
        have hmm : 0 < m*m := mul_pos hm hm
        have hprod : m*m ≤ u (n+1)*u n :=
          mul_le_mul (hlow _) (hlow _) hm.le (hp _).le
        have hαdiv : α / (m*m) * (m*m) = α := by
          field_simp [ne_of_gt hm]
        have hαbound : α ≤ α / (m*m) * (u (n+1)*u n) := by
          calc
            α = α / (m*m) * (m*m) := hαdiv.symm
            _ ≤ α / (m*m) * (u (n+1)*u n) :=
              mul_le_mul_of_nonneg_left hprod (div_nonneg hα.le hmm.le)
        have hinv : 1 ≤ (1/m) * u (n+1) := by
          calc
            1 = (1/m)*m := by field_simp [ne_of_gt hm]
            _ ≤ (1/m)*u (n+1) := mul_le_mul_of_nonneg_left (hlow _) (by positivity)
        have hybound := mul_le_mul_of_nonneg_right hinv (hp n).le
        have hAz : 0 ≤ A * u (n+2) := mul_nonneg hA.le (hp _).le
        have hmul : u (n+2)*(u (n+1)*u n) ≤ B*(u (n+1)*u n) := by
          dsimp [B]
          nlinarith only [hr n, hαbound, hybound, hAz]
        exact (le_of_mul_le_mul_right hmul hxy).trans hB
  exact ⟨m, M, hm, fun n => ⟨hlow n, hupp n⟩⟩

/-- An elementary finite-entry lemma. It works for both parities simultaneously. -/
private theorem eventually_above {u : ℕ → ℝ} {m b e : ℝ}
    (he : 0 < e) (hm : ∀ n, m ≤ u n)
    (hstep : ∀ n, min (b+e) (u n+e) ≤ u (n+2)) :
    ∃ N : ℕ, ∀ n ≥ N, b+e ≤ u n := by
  have hiter : ∀ k n : ℕ, min (b+e) (m+(k:ℝ)*e) ≤ u (n+2*k) := by
    intro k
    induction k with
    | zero =>
      intro n
      simpa using (min_le_right (b+e) m).trans (hm n)
    | succ k ih =>
      intro n
      have hs := hstep (n+2*k)
      have hi := ih n
      rw [show n+2*(k+1) = n+2*k+2 by omega]
      push_cast
      by_cases h : b+e ≤ m+(k:ℝ)*e
      · rw [min_eq_left h] at hi
        apply le_trans ?_ hs
        apply le_min
        · exact min_le_left _ _
        · have hh := min_le_left (b+e) (m+((k:ℝ)+1)*e)
          linarith
      · rw [min_eq_right (le_of_not_ge h)] at hi
        apply le_trans ?_ hs
        apply le_min
        · exact min_le_left _ _
        · have hh := min_le_right (b+e) (m+((k:ℝ)+1)*e)
          linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((b+e-m)/e)
  have hk' := (div_lt_iff₀ he).mp hk
  have hlarge : b+e ≤ m+(k:ℝ)*e := by linarith
  refine ⟨2*k, fun n hn => ?_⟩
  have h := hiter k (n-2*k)
  rwa [min_eq_left hlarge, show n-2*k+2*k=n by omega] at h

private theorem enter_above {α β A m M : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (_hβ : 0 < β) (hA : 0 < A)
    (hm : 0 < m) (hb : ∀ n, m ≤ u n ∧ u n ≤ M)
    (hr : Rec α β A u) (hd : 0 < shiftParam α β A) :
    ∃ L : ℝ, β < L ∧ ∃ N : ℕ, ∀ n ≥ N, L ≤ u n := by
  let d := shiftParam α β A
  let c := min α d
  let e := c / (A + M*M)
  have hM : 0 < M := hm.trans_le ((hb 0).1.trans (hb 0).2)
  have hc : 0 < c := lt_min hα hd
  have hD : 0 < A+M*M := by positivity
  have he : 0 < e := div_pos hc hD
  have hed : e*(A+M*M) = c := by
    dsimp [e]
    field_simp [ne_of_gt hD]
  have hp : ∀ n, 0 < u n := fun n => hm.trans_le (hb n).1
  have hs : ∀ n, min (β+e) (u n+e) ≤ u (n+2) := by
    intro n
    let x := u (n+1)
    let y := u n
    let z := u (n+2)
    have hx : 0 < x := hp _
    have hy : 0 < y := hp _
    have hden : 0 < A+x*y := by positivity
    have hxy : x*y ≤ M*M := mul_le_mul (hb (n+1)).2 (hb n).2 hy.le hM.le
    have hrec : z*(A+x*y)=α+β*x*y+y := hr n
    have hshift : (z-β)*(A+x*y)=y-β+d := shift_eq hrec
    have hec : e*(A+x*y) ≤ c := by
      rw [← hed]
      exact mul_le_mul_of_nonneg_left (by linarith) he.le
    change min (β+e) (y+e) ≤ z
    by_cases hyb : β ≤ y
    · have hcd : c ≤ d := min_le_right _ _
      have hz : β+e ≤ z := by
        apply le_of_mul_le_mul_right ?_ hden
        nlinarith only [hshift, hec, hcd, hyb]
      exact (min_le_left _ _).trans hz
    · have hyb' : y ≤ β := le_of_not_ge hyb
      have hlin : c ≤ α+(1-A)*y := by
        by_cases hA1 : A ≤ 1
        · have hnon := mul_nonneg (show 0 ≤ 1-A by linarith) hy.le
          have hca : c ≤ α := min_le_left _ _
          linarith
        · have hnon := mul_nonneg (show 0 ≤ A-1 by linarith) (sub_nonneg.mpr hyb')
          have hcd : c ≤ d := min_le_right _ _
          dsimp [d, shiftParam] at hcd
          nlinarith only [hnon, hcd]
      have hnon : 0 ≤ x*y*(β-y) := mul_nonneg (mul_nonneg hx.le hy.le) (sub_nonneg.mpr hyb')
      have hz : y+e ≤ z := by
        apply le_of_mul_le_mul_right ?_ hden
        nlinarith only [hrec, hlin, hnon, hec]
      exact (min_le_right _ _).trans hz
  obtain ⟨N,hN⟩ := eventually_above he (fun n => (hb n).1) hs
  exact ⟨β+e, by linarith, N, hN⟩

private theorem enter_below {α β A m M : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A)
    (hm : 0 < m) (hb : ∀ n, m ≤ u n ∧ u n ≤ M)
    (hr : Rec α β A u) (hd : shiftParam α β A < 0) :
    ∃ U : ℝ, U < β ∧ ∃ N : ℕ, ∀ n ≥ N, u n ≤ U := by
  let d := shiftParam α β A
  let e := (-d) / (A+M*M)
  have hM : 0 < M := hm.trans_le ((hb 0).1.trans (hb 0).2)
  have hD : 0 < A+M*M := by positivity
  have he : 0 < e := div_pos (neg_pos.mpr hd) hD
  have hed : e*(A+M*M) = -d := by
    dsimp [e]
    field_simp [ne_of_gt hD]
  have hA1 : 1 < A := by
    by_contra! hh
    have hnon := mul_nonneg (show 0 ≤ 1-A by linarith) hβ.le
    unfold shiftParam at hd
    nlinarith only [hd, hα, hnon]
  have hp : ∀ n, 0 < u n := fun n => hm.trans_le (hb n).1
  have hs : ∀ n, min (-β+e) (-u n+e) ≤ -u (n+2) := by
    intro n
    let x := u (n+1)
    let y := u n
    let z := u (n+2)
    have hx : 0 < x := hp _
    have hy : 0 < y := hp _
    have hden : 0 < A+x*y := by positivity
    have hxy : x*y ≤ M*M := mul_le_mul (hb (n+1)).2 (hb n).2 hy.le hM.le
    have hrec : z*(A+x*y)=α+β*x*y+y := hr n
    have hshift : (z-β)*(A+x*y)=y-β+d := shift_eq hrec
    have hec : e*(A+x*y) ≤ -d := by
      rw [← hed]
      exact mul_le_mul_of_nonneg_left (by linarith) he.le
    change min (-β+e) (-y+e) ≤ -z
    by_cases hyb : y ≤ β
    · have hz : z ≤ β-e := by
        apply le_of_mul_le_mul_right ?_ hden
        nlinarith only [hshift, hec, hyb]
      exact (min_le_left _ _).trans (by linarith)
    · have hyb' : β ≤ y := le_of_not_ge hyb
      have hlin : α+(1-A)*y ≤ d := by
        dsimp [d, shiftParam]
        nlinarith only [mul_nonneg (show 0 ≤ A-1 by linarith) (sub_nonneg.mpr hyb')]
      have hnon : 0 ≤ x*y*(y-β) := mul_nonneg (mul_nonneg hx.le hy.le) (sub_nonneg.mpr hyb')
      have hz : z ≤ y-e := by
        apply le_of_mul_le_mul_right ?_ hden
        nlinarith only [hrec, hlin, hnon, hec]
      exact (min_le_right _ _).trans (by linarith)
  obtain ⟨N,hN⟩ := eventually_above (u := fun n => -u n) (m := -M) (b := -β)
    he (fun n => neg_le_neg (hb n).2) hs
  exact ⟨β-e, by linarith, N, fun n hn => by have h := hN n hn; linarith⟩

/-- Polynomial recurrence passes to a limit of triples, without division. -/
private theorem rec_limit {α β A a b c : ℝ} {f g h : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hh : Tendsto h atTop (𝓝 c))
    (hr : ∀ n, h n*(A+g n*f n)=α+β*g n*f n+f n) :
    c*(A+b*a)=α+β*b*a+a := by
  have hleft : Tendsto (fun n => h n*(A+g n*f n)) atTop (𝓝 (c*(A+b*a))) :=
    hh.mul (tendsto_const_nhds.add (hg.mul hf))
  have hright : Tendsto (fun n => α+β*g n*f n+f n) atTop (𝓝 (α+β*b*a+a)) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.mul hg).mul hf)).add hf
  exact tendsto_nhds_unique hleft (hright.congr (fun n => (hr n).symm))

private theorem mono_or_anti_limit {v : ℕ → ℝ} {m M : ℝ}
    (hb : ∀ n, m ≤ v n ∧ v n ≤ M) (h : Monotone v ∨ Antitone v) :
    ∃ r : ℝ, Tendsto v atTop (𝓝 r) := by
  rcases h with h|h
  · exact ⟨_, tendsto_atTop_ciSup h ⟨M, by rintro _ ⟨n,rfl⟩; exact (hb n).2⟩⟩
  · exact ⟨_, tendsto_atTop_ciInf h ⟨m, by rintro _ ⟨n,rfl⟩; exact (hb n).1⟩⟩

private theorem parity_convergence {α β A m M : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    (hb : ∀ n, m ≤ u n ∧ u n ≤ M) (hr : Rec α β A u)
    (he : Monotone (fun n : ℕ => u (2*n)) ∨ Antitone (fun n : ℕ => u (2*n)))
    (ho : Monotone (fun n : ℕ => u (2*n+1)) ∨ Antitone (fun n : ℕ => u (2*n+1))) :
    ∃ r : ℝ, Tendsto u atTop (𝓝 r) := by
  obtain ⟨a,ha⟩ := mono_or_anti_limit (fun n => hb (2*n)) he
  obtain ⟨b,hb'⟩ := mono_or_anti_limit (fun n => hb (2*n+1)) ho
  have ha2 : Tendsto (fun n : ℕ => u (2*n+2)) atTop (𝓝 a) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr ha
    exact h.congr (fun n => congrArg u (by omega))
  have hb2 : Tendsto (fun n : ℕ => u (2*n+3)) atTop (𝓝 b) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr hb'
    exact h.congr (fun n => congrArg u (by omega))
  have hpa : 0 < a := hm.trans_le (ge_of_tendsto ha (Filter.Eventually.of_forall (fun n => (hb (2*n)).1)))
  have hpb : 0 < b := hm.trans_le (ge_of_tendsto hb' (Filter.Eventually.of_forall (fun n => (hb (2*n+1)).1)))
  have h1 := rec_limit ha hb' ha2 (fun n => hr (2*n))
  have h2 := rec_limit hb' ha2 hb2 (fun n => by
    simpa only [show 2*n+1+1=2*n+2 by omega,
      show 2*n+1+2=2*n+3 by omega] using hr (2*n+1))
  have hab := no_two_cycle hα hβ hpa hpb h1 h2
  subst b
  refine ⟨a, ?_⟩
  rw [Metric.tendsto_atTop] at ha hb' ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := ha ε hε
  obtain ⟨K,hK⟩ := hb' ε hε
  refine ⟨2*(N+K), fun n hn => ?_⟩
  have hdiv : N ≤ n/2 ∧ K ≤ n/2 := by omega
  by_cases hmod : n%2=0
  · rw [show n=2*(n/2) by omega]
    exact hN _ hdiv.1
  · rw [show n=2*(n/2)+1 by omega]
    exact hK _ hdiv.2

private theorem shift_back {u : ℕ → ℝ} {N : ℕ} {r : ℝ}
    (h : Tendsto (fun n : ℕ => u (n+N)) atTop (𝓝 r)) : Tendsto u atTop (𝓝 r) :=
  (tendsto_add_atTop_iff_nat N).mp h

private theorem shift_rec {α β A : ℝ} {u : ℕ → ℝ} (hr : Rec α β A u) (N : ℕ) :
    Rec α β A (fun n => u (n+N)) := by
  intro n
  simpa only [show n+2+N=n+N+2 by omega,
    show n+1+N=n+N+1 by omega] using hr (n+N)

/-- For `d=0`, the deviation from β retains its sign and decreases in magnitude. -/
private theorem zero_case {α β A m M : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (hb : ∀ n, m ≤ u n ∧ u n ≤ M)
    (hr : Rec α β A u) (hd : shiftParam α β A = 0) :
    ∃ r : ℝ, Tendsto u atTop (𝓝 r) := by
  have hA1 : 1 < A := by
    by_contra! h
    have hnon := mul_nonneg (show 0 ≤ 1-A by linarith) hβ.le
    unfold shiftParam at hd
    nlinarith only [hd, hα, hnon]
  have hp : ∀ n, 0 < u n := fun n => hm.trans_le (hb n).1
  have hstep : ∀ n, (u n ≤ β → u n ≤ u (n+2) ∧ u (n+2) ≤ β) ∧
      (β ≤ u n → β ≤ u (n+2) ∧ u (n+2) ≤ u n) := by
    intro n
    let D := A+u (n+1)*u n
    have hD : 1 < D := by dsimp [D]; nlinarith only [hA1, mul_pos (hp (n+1)) (hp n)]
    have hD0 : 0 < D := by linarith
    have hs : (u (n+2)-β)*D=u n-β := by
      simpa [D, hd] using shift_eq (hr n)
    constructor
    · intro h
      have hz : u (n+2) ≤ β := by
        by_contra! hh
        have hpz := mul_pos (sub_pos.mpr hh) hD0
        nlinarith only [hs, h, hpz]
      have hprod := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ D-1 by linarith)
      exact ⟨by nlinarith only [hs,hprod], hz⟩
    · intro h
      have hz : β ≤ u (n+2) := by
        by_contra! hh
        have := mul_pos (sub_pos.mpr hh) hD0
        nlinarith only [hs, h, this]
      have hprod := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ D-1 by linarith)
      exact ⟨hz, by nlinarith only [hs,hprod]⟩
  have hpar (p : ℕ) : Monotone (fun n : ℕ => u (2*n+p)) ∨
      Antitone (fun n : ℕ => u (2*n+p)) := by
    by_cases h : u p ≤ β
    · have hall : ∀ n : ℕ, u (2*n+p) ≤ β := by
        intro n
        induction n with
        | zero => simpa using h
        | succ n ih =>
          rw [show 2*(n+1)+p=2*n+p+2 by omega]
          exact ((hstep _).1 ih).2
      left
      apply monotone_nat_of_le_succ
      intro n
      simpa only [show 2*(n+1)+p=2*n+p+2 by omega] using ((hstep _).1 (hall n)).1
    · have hall : ∀ n : ℕ, β ≤ u (2*n+p) := by
        intro n
        induction n with
        | zero => simpa using le_of_not_ge h
        | succ n ih =>
          rw [show 2*(n+1)+p=2*n+p+2 by omega]
          exact ((hstep _).2 ih).1
      right
      apply antitone_nat_of_succ_le
      intro n
      simpa only [show 2*(n+1)+p=2*n+p+2 by omega] using ((hstep _).2 (hall n)).2
  exact parity_convergence hα hβ hm hb hr (by simpa using hpar 0) (hpar 1)

/-- Below β the map increases in both coordinates. Cross multiplication avoids calculus. -/
private theorem below_monotone {α β A x y x' y' z z' : ℝ}
    (_hα : 0 < α) (hβ : 0 < β) (hA : 0 < A)
    (hd : shiftParam α β A < 0)
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hyβ : y ≤ β) (_hyβ' : y' ≤ β)
    (hxx : x ≤ x') (hyy : y ≤ y')
    (hz : z*(A+x*y)=α+β*x*y+y)
    (hz' : z'*(A+x'*y')=α+β*x'*y'+y') : z ≤ z' := by
  have hD : 0 < A+x*y := by positivity
  have hD' : 0 < A+x'*y' := by positivity
  have hDmid : 0 < A+x'*y := by positivity
  have hc : 0 < A*β-α-β := by unfold shiftParam at hd; linarith
  have hnum1 : 0 ≤ (x'-x)*y*(A*β-α-y) := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hxx) hy.le) (by linarith)
  have hnum2 : 0 ≤ (y'-y)*(A+x'*(A*β-α)) := by
    exact mul_nonneg (sub_nonneg.mpr hyy) (by
      have h : 0 ≤ x'*(A*β-α) := mul_nonneg hx'.le (by linarith)
      linarith)
  have h1 : (α+β*x*y+y)/(A+x*y) ≤ (α+β*x'*y+y)/(A+x'*y) := by
    apply (div_le_div_iff₀ hD hDmid).mpr
    nlinarith only [hnum1]
  have h2 : (α+β*x'*y+y)/(A+x'*y) ≤ (α+β*x'*y'+y')/(A+x'*y') := by
    apply (div_le_div_iff₀ hDmid hD').mpr
    nlinarith only [hnum2]
  have hz0 := (eq_div_iff (ne_of_gt hD)).mpr hz
  have hz0' := (eq_div_iff (ne_of_gt hD')).mpr hz'
  rw [hz0,hz0']
  exact h1.trans h2

/-- If two consecutive two-step comparisons have the same direction, the
    direction propagates. Otherwise they alternate and each parity is monotone. -/
private theorem eventual_parity_mono (u : ℕ → ℝ)
    (hup : ∀ n, u n ≤ u (n+2) → u (n+1) ≤ u (n+3) → u (n+2) ≤ u (n+4))
    (hdn : ∀ n, u (n+2) ≤ u n → u (n+3) ≤ u (n+1) → u (n+4) ≤ u (n+2)) :
    ∃ N : ℕ,
      (Monotone (fun k : ℕ => u (2*k+N)) ∨ Antitone (fun k : ℕ => u (2*k+N))) ∧
      (Monotone (fun k : ℕ => u (2*k+1+N)) ∨ Antitone (fun k : ℕ => u (2*k+1+N))) := by
  classical
  by_cases h : ∃ N : ℕ, u N ≤ u (N+2) ∧ u (N+1) ≤ u (N+3)
  · obtain ⟨N,hN⟩ := h
    have hall : ∀ k : ℕ, u (N+k) ≤ u (N+k+2) ∧ u (N+k+1) ≤ u (N+k+3) := by
      intro k
      induction k with
      | zero => simpa using hN
      | succ k ih =>
        have hs := hup (N+k) ih.1 ih.2
        exact ⟨by simpa only [Nat.add_assoc] using ih.2,
          by simpa only [show N+(k+1)+1=N+k+2 by omega,
            show N+(k+1)+3=N+k+4 by omega] using hs⟩
    refine ⟨N, Or.inl ?_, Or.inl ?_⟩
    · apply monotone_nat_of_le_succ
      intro k
      have ht := (hall (2*k)).1
      simpa only [show N+2*k=2*k+N by omega,
        show 2*(k+1)+N=2*k+N+2 by omega] using ht
    · apply monotone_nat_of_le_succ
      intro k
      have ht := (hall (2*k+1)).1
      simpa only [show N+(2*k+1)=2*k+1+N by omega,
        show 2*(k+1)+1+N=2*k+1+N+2 by omega] using ht
  · by_cases h' : ∃ N : ℕ, u (N+2) ≤ u N ∧ u (N+3) ≤ u (N+1)
    · obtain ⟨N,hN⟩ := h'
      have hall : ∀ k : ℕ, u (N+k+2) ≤ u (N+k) ∧ u (N+k+3) ≤ u (N+k+1) := by
        intro k
        induction k with
        | zero => simpa using hN
        | succ k ih =>
          have hs := hdn (N+k) ih.1 ih.2
          exact ⟨by simpa only [Nat.add_assoc] using ih.2,
            by simpa only [show N+(k+1)+1=N+k+2 by omega,
              show N+(k+1)+3=N+k+4 by omega] using hs⟩
      refine ⟨N, Or.inr ?_, Or.inr ?_⟩
      · apply antitone_nat_of_succ_le
        intro k
        have ht := (hall (2*k)).1
        simpa only [show N+2*k=2*k+N by omega,
          show 2*(k+1)+N=2*k+N+2 by omega] using ht
      · apply antitone_nat_of_succ_le
        intro k
        have ht := (hall (2*k+1)).1
        simpa only [show N+(2*k+1)=2*k+1+N by omega,
          show 2*(k+1)+1+N=2*k+1+N+2 by omega] using ht
    · have altUp : ∀ n, u n ≤ u (n+2) → u (n+3) ≤ u (n+1) := by
        intro n hn
        exact le_of_not_ge (fun hn' => h ⟨n, hn, hn'⟩)
      have altDown : ∀ n, u (n+2) ≤ u n → u (n+1) ≤ u (n+3) := by
        intro n hn
        exact le_of_not_ge (fun hn' => h' ⟨n, hn, hn'⟩)
      have hpar (p : ℕ) : Monotone (fun k : ℕ => u (2*k+p)) ∨
          Antitone (fun k : ℕ => u (2*k+p)) := by
        by_cases hp : u p ≤ u (p+2)
        · left
          apply monotone_nat_of_le_succ
          have hi : ∀ k : ℕ, u (2*k+p) ≤ u (2*k+p+2) := by
            intro k
            induction k with
            | zero => simpa using hp
            | succ k ih =>
              have hs := altDown (2*k+p+1) (altUp (2*k+p) ih)
              simpa only [show 2*k+p+1+1=2*(k+1)+p by omega,
                show 2*k+p+1+3=2*(k+1)+p+2 by omega] using hs
          intro k
          simpa only [show 2*(k+1)+p=2*k+p+2 by omega] using hi k
        · right
          apply antitone_nat_of_succ_le
          have hi : ∀ k : ℕ, u (2*k+p+2) ≤ u (2*k+p) := by
            intro k
            induction k with
            | zero => simpa using le_of_not_ge hp
            | succ k ih =>
              have hs := altUp (2*k+p+1) (altDown (2*k+p) ih)
              simpa only [show 2*k+p+1+1=2*(k+1)+p by omega,
                show 2*k+p+1+3=2*(k+1)+p+2 by omega] using hs
          intro k
          simpa only [show 2*(k+1)+p=2*k+p+2 by omega] using hi k
      exact ⟨0, by simpa using hpar 0, by simpa using hpar 1⟩

private theorem negative_case {α β A m M : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hm : 0 < m)
    (hb : ∀ n, m ≤ u n ∧ u n ≤ M) (hr : Rec α β A u)
    (hd : shiftParam α β A < 0) : ∃ r : ℝ, Tendsto u atTop (𝓝 r) := by
  obtain ⟨U,hU,N,hN⟩ := enter_below hα hβ hA hm hb hr hd
  let v : ℕ → ℝ := fun n => u (n+N)
  have hvb : ∀ n, m ≤ v n ∧ v n ≤ M := fun n => hb (n+N)
  have hvp : ∀ n, 0 < v n := fun n => hm.trans_le (hvb n).1
  have hvβ : ∀ n, v n ≤ β := fun n => (hN (n+N) (by omega)).trans hU.le
  have hvr : Rec α β A v := shift_rec hr N
  have hup : ∀ n, v n ≤ v (n+2) → v (n+1) ≤ v (n+3) → v (n+2) ≤ v (n+4) := by
    intro n h1 h2
    exact below_monotone hα hβ hA hd (hvp _) (hvp _) (hvp _) (hvp _)
      (hvβ _) (hvβ _) h2 h1 (hvr n) (hvr (n+2))
  have hdn : ∀ n, v (n+2) ≤ v n → v (n+3) ≤ v (n+1) → v (n+4) ≤ v (n+2) := by
    intro n h1 h2
    exact below_monotone hα hβ hA hd (hvp _) (hvp _) (hvp _) (hvp _)
      (hvβ _) (hvβ _) h2 h1 (hvr (n+2)) (hvr n)
  obtain ⟨K,hKe,hKo⟩ := eventual_parity_mono v hup hdn
  obtain ⟨r,hr'⟩ := parity_convergence hα hβ hm (fun n => hvb (n+K))
    (shift_rec hvr K) hKe hKo
  have hvlim : Tendsto v atTop (𝓝 r) := shift_back hr'
  exact ⟨r, shift_back hvlim⟩

/-- An elementary alternative to the manuscript's logarithmic Taylor estimate.
    Only used on the invariant side x,y > β, where all logarithms are defined. -/
def energy (A β d x y : ℝ) : ℝ :=
  x*y + (A-1+d/β)*(Real.log x+Real.log y) -
    (d/β)*(Real.log (x-β)+Real.log (y-β))

private theorem energy_step {α β A x y z : ℝ}
    (hβ : 0 < β) (hA : 0 < A) (hd : 0 < shiftParam α β A)
    (_hx : β < x) (hy : β < y) (hz : β < z)
    (hr : z*(A+x*y)=α+β*x*y+y) :
    energy A β (shiftParam α β A) x z - energy A β (shiftParam α β A) y x ≤
      -(β*(z-y)^2/(y*z*(z-β))) := by
  let d := shiftParam α β A
  have hy0 : 0 < y := hβ.trans hy
  have hz0 : 0 < z := hβ.trans hz
  have hys : 0 < y-β := sub_pos.mpr hy
  have hzs : 0 < z-β := sub_pos.mpr hz
  have hshift : (z-β)*(A+x*y)=y-β+d := shift_eq hr
  have hxy : A+x*y=(y-β+d)/(z-β) := by
    apply (eq_div_iff (ne_of_gt hzs)).mpr
    simpa [mul_comm] using hshift
  have hx' : x = ((y-β+d)/(z-β)-A)/y := by
    apply (eq_div_iff (ne_of_gt hy0)).mpr
    linear_combination hxy
  have hprod : x*(z-y) = (z-y)*(y-β+d)/(y*(z-β))-A*(z-y)/y := by
    rw [hx']
    field_simp [ne_of_gt hy0, ne_of_gt hzs]
  have hlog1 : Real.log (z/y) ≤ z/y-1 := Real.log_le_sub_one_of_pos (div_pos hz0 hy0)
  have hlog2 : 1-y/z ≤ Real.log (z/y) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy0 hz0)
    rw [Real.log_div (ne_of_gt hy0) (ne_of_gt hz0)] at h
    rw [Real.log_div (ne_of_gt hz0) (ne_of_gt hy0)]
    linarith
  have hlog3 : β*(z-y)/(y*(z-β)) ≤ Real.log ((z-β)/(y-β))-Real.log (z/y) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hys hz0) (mul_pos hzs hy0))
    rw [Real.log_div (ne_of_gt (mul_pos hys hz0)) (ne_of_gt (mul_pos hzs hy0)),
      Real.log_mul (ne_of_gt hys) (ne_of_gt hz0), Real.log_mul (ne_of_gt hzs) (ne_of_gt hy0)] at h
    rw [Real.log_div (ne_of_gt hzs) (ne_of_gt hys), Real.log_div (ne_of_gt hz0) (ne_of_gt hy0)]
    have heq : β*(z-y)/(y*(z-β)) = 1-(y-β)*z/((z-β)*y) := by
      field_simp [ne_of_gt hy0, ne_of_gt hzs]
      ring
    rw [heq]
    linarith
  have h1 := mul_nonpos_of_nonneg_of_nonpos hA.le (show Real.log (z/y)-(z/y-1) ≤ 0 by linarith only [hlog1])
  have h2 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hd.le hβ.le)
    (show β*(z-y)/(y*(z-β))-(Real.log ((z-β)/(y-β))-Real.log (z/y)) ≤ 0 by linarith only [hlog3])
  change energy A β d x z-energy A β d y x ≤ -(β*(z-y)^2/(y*z*(z-β)))
  have hid : energy A β d x z-energy A β d y x =
      A*(Real.log (z/y)-(z/y-1)) + (1-y/z-Real.log (z/y)) +
      (d/β)*(β*(z-y)/(y*(z-β))-(Real.log ((z-β)/(y-β))-Real.log (z/y))) -
      β*(z-y)^2/(y*z*(z-β)) := by
    calc
      _ = x*(z-y)+(A-1)*Real.log (z/y)-(d/β)*(Real.log ((z-β)/(y-β))-Real.log (z/y)) := by
        unfold energy
        rw [Real.log_div (ne_of_gt hz0) (ne_of_gt hy0), Real.log_div (ne_of_gt hzs) (ne_of_gt hys)]
        ring
      _ = _ := by
        rw [hprod]
        field_simp [ne_of_gt hβ, ne_of_gt hy0, ne_of_gt hz0, ne_of_gt hzs]
        ring
  rw [hid]
  nlinarith only [h1, h2, hlog2]

private theorem energy_strict {α β A x y z : ℝ}
    (hβ : 0 < β) (hA : 0 < A) (hd : 0 < shiftParam α β A)
    (hx : β < x) (hy : β < y) (hz : β < z)
    (hr : z*(A+x*y)=α+β*x*y+y)
    (he : energy A β (shiftParam α β A) x z = energy A β (shiftParam α β A) y x) : z = y := by
  have h := energy_step hβ hA hd hx hy hz hr
  rw [he, sub_self] at h
  by_contra hne
  have hsq : 0 < (z-y)^2 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt|hgt
    · have hh := mul_pos (neg_pos.mpr hlt) (neg_pos.mpr hlt)
      nlinarith only [hh]
    · exact pow_pos hgt 2
  have hp : 0 < β*(z-y)^2/(y*z*(z-β)) :=
    div_pos (mul_pos hβ hsq) (mul_pos (mul_pos (hβ.trans hy) (hβ.trans hz)) (sub_pos.mpr hz))
  linarith

private theorem energy_tendsto {A β d a b : ℝ} {f g : ℕ → ℝ}
    (hβ : 0 < β) (ha : β < a) (hb : β < b)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => energy A β d (f n) (g n)) atTop (𝓝 (energy A β d a b)) := by
  have hlf : Tendsto (fun n => Real.log (f n)) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log (ne_of_gt (hβ.trans ha))).tendsto.comp hf
  have hlg : Tendsto (fun n => Real.log (g n)) atTop (𝓝 (Real.log b)) :=
    (Real.continuousAt_log (ne_of_gt (hβ.trans hb))).tendsto.comp hg
  have hlsf : Tendsto (fun n => Real.log (f n-β)) atTop (𝓝 (Real.log (a-β))) :=
    (Real.continuousAt_log (ne_of_gt (sub_pos.mpr ha))).tendsto.comp (hf.sub tendsto_const_nhds)
  have hlsg : Tendsto (fun n => Real.log (g n-β)) atTop (𝓝 (Real.log (b-β))) :=
    (Real.continuousAt_log (ne_of_gt (sub_pos.mpr hb))).tendsto.comp (hg.sub tendsto_const_nhds)
  exact ((hf.mul hg).add (tendsto_const_nhds.mul (hlf.add hlg))).sub
    (tendsto_const_nhds.mul (hlsf.add hlsg))

private theorem unique_above {α β A a b : ℝ} (hβ : 0 < β)
    (hd : 0 < shiftParam α β A) (ha : β < a) (hb : β < b)
    (h1 : a*(A+a*a)=α+β*a*a+a)
    (h2 : b*(A+b*b)=α+β*b*b+b) : a = b := by
  have hfa : (a-β)*(A+a*a-1)=shiftParam α β A := by
    have h := shift_eq h1
    linear_combination h
  have hfb : (b-β)*(A+b*b-1)=shiftParam α β A := by
    have h := shift_eq h2
    linear_combination h
  have hpa : 0 < A+a*a-1 := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ha).le h
    nlinarith only [hfa,hd,h']
  have hpb : 0 < A+b*b-1 := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hb).le h
    nlinarith only [hfb,hd,h']
  rcases lt_trichotomy a b with h|h|h
  · have hsq : a*a < b*b := by
      have h' := mul_pos (sub_pos.mpr h) (show 0 < a+b by linarith)
      nlinarith only [h']
    have hlt : (a-β)*(A+a*a-1) < (b-β)*(A+b*b-1) :=
      (mul_lt_mul_of_pos_right (sub_lt_sub_right h β) hpa).trans_le
        (mul_le_mul_of_nonneg_left (by linarith only [hsq]) (sub_pos.mpr hb).le)
    nlinarith only [hlt,hfa,hfb]
  · exact h
  · have hsq : b*b < a*a := by
      have h' := mul_pos (sub_pos.mpr h) (show 0 < a+b by linarith)
      nlinarith only [h']
    have hlt : (b-β)*(A+b*b-1) < (a-β)*(A+a*a-1) :=
      (mul_lt_mul_of_pos_right (sub_lt_sub_right h β) hpb).trans_le
        (mul_le_mul_of_nonneg_left (by linarith only [hsq]) (sub_pos.mpr ha).le)
    nlinarith only [hlt,hfa,hfb]

private theorem positive_core {α β A L M : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A)
    (hL : β < L) (hb : ∀ n, L ≤ u n ∧ u n ≤ M)
    (hr : Rec α β A u) (hd : 0 < shiftParam α β A) :
    ∃ r : ℝ, Tendsto u atTop (𝓝 r) := by
  let d := shiftParam α β A
  let C := A-1+d/β
  let E : ℕ → ℝ := fun n => energy A β d (u n) (u (n+1))
  have hL0 : 0 < L := hβ.trans hL
  have hp : ∀ n, 0 < u n := fun n => hL0.trans_le (hb n).1
  have hu : ∀ n, β < u n := fun n => hL.trans_le (hb n).1
  have hmono : Antitone E := by
    apply antitone_nat_of_succ_le
    intro n
    have hs := energy_step hβ hA hd (hu (n+1)) (hu n) (hu (n+2)) (hr n)
    have hnon : 0 ≤ β*(u (n+2)-u n)^2/(u n*u (n+2)*(u (n+2)-β)) := by
      exact div_nonneg (mul_nonneg hβ.le (sq_nonneg _))
        (mul_nonneg (mul_nonneg (hp n).le (hp (n+2)).le) (sub_nonneg.mpr (hu (n+2)).le))
    change energy A β d (u (n+1)) (u (n+2)) ≤ energy A β d (u n) (u (n+1))
    linarith only [hs,hnon]
  have hbound : BddBelow (Set.range E) := by
    refine ⟨min (C*(2*Real.log L)) (C*(2*Real.log M)) - (d/β)*(2*Real.log (M-β)), ?_⟩
    rintro _ ⟨n,rfl⟩
    have hlo : 2*Real.log L ≤ Real.log (u n)+Real.log (u (n+1)) := by
      linarith only [Real.log_le_log hL0 (hb n).1, Real.log_le_log hL0 (hb (n+1)).1]
    have hhi : Real.log (u n)+Real.log (u (n+1)) ≤ 2*Real.log M := by
      linarith only [Real.log_le_log (hp n) (hb n).2, Real.log_le_log (hp (n+1)) (hb (n+1)).2]
    have hterm : min (C*(2*Real.log L)) (C*(2*Real.log M)) ≤ C*(Real.log (u n)+Real.log (u (n+1))) := by
      by_cases hC : 0 ≤ C
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo hC)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi (le_of_not_ge hC))
    have hshiftlog : Real.log (u n-β)+Real.log (u (n+1)-β) ≤ 2*Real.log (M-β) := by
      have h1 := Real.log_le_log (sub_pos.mpr (hu n)) (sub_le_sub_right (hb n).2 β)
      have h2 := Real.log_le_log (sub_pos.mpr (hu (n+1))) (sub_le_sub_right (hb (n+1)).2 β)
      linarith only [h1,h2]
    have hterm2 := mul_le_mul_of_nonneg_left hshiftlog (div_nonneg hd.le hβ.le)
    change min (C*(2*Real.log L)) (C*(2*Real.log M)) - (d/β)*(2*Real.log (M-β)) ≤
      u n*u (n+1)+C*(Real.log (u n)+Real.log (u (n+1)))-(d/β)*(Real.log (u n-β)+Real.log (u (n+1)-β))
    linarith only [hterm,hterm2,mul_nonneg (hp n).le (hp (n+1)).le]
  let ell : ℝ := ⨅ n, E n
  have hE : Tendsto E atTop (𝓝 ell) := tendsto_atTop_ciInf hmono hbound
  have hE1 : Tendsto (fun n : ℕ => E (n+1)) atTop (𝓝 ell) := (tendsto_add_atTop_iff_nat 1).mpr hE
  have hE2 : Tendsto (fun n : ℕ => E (n+2)) atTop (𝓝 ell) := (tendsto_add_atTop_iff_nat 2).mpr hE
  let I : Set ℝ := Icc L M
  let K : Set (ℝ × ℝ × ℝ × ℝ) := I ×ˢ (I ×ˢ (I ×ˢ I))
  have hI : IsCompact I := isCompact_Icc
  have hK : IsCompact K := hI.prod (hI.prod (hI.prod hI))
  have extract (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ r : ℝ, β < r ∧ r*(A+r*r)=α+β*r*r+r ∧
        ∃ ms : ℕ → ℕ, Tendsto (fun n => u (ns (ms n))) atTop (𝓝 r) := by
    let q : ℕ → ℝ × ℝ × ℝ × ℝ := fun n =>
      (u (ns n), u (ns n+1), u (ns n+2), u (ns n+3))
    have hq : ∀ n, q n ∈ K := fun n =>
      ⟨hb (ns n), hb (ns n+1), hb (ns n+2), hb (ns n+3)⟩
    obtain ⟨p,hpK,ms,hms,ht⟩ := hK.tendsto_subseq hq
    rcases p with ⟨a,b,c,e⟩
    change (a ∈ I) ∧ (b ∈ I) ∧ (c ∈ I) ∧ (e ∈ I) at hpK
    have ha : β < a := hL.trans_le hpK.1.1
    have hb' : β < b := hL.trans_le hpK.2.1.1
    have hc : β < c := hL.trans_le hpK.2.2.1.1
    have he : β < e := hL.trans_le hpK.2.2.2.1
    change Tendsto (fun n => (u (ns (ms n)), u (ns (ms n)+1),
      u (ns (ms n)+2), u (ns (ms n)+3))) atTop (𝓝 (a,b,c,e)) at ht
    have ht0 : Tendsto (fun n => u (ns (ms n))) atTop (𝓝 a) := by
      simpa [Function.comp_def] using (continuous_fst.tendsto (a,b,c,e)).comp ht
    have ht1 : Tendsto (fun n => u (ns (ms n)+1)) atTop (𝓝 b) := by
      simpa [Function.comp_def] using (continuous_fst.comp continuous_snd).tendsto (a,b,c,e) |>.comp ht
    have ht2 : Tendsto (fun n => u (ns (ms n)+2)) atTop (𝓝 c) := by
      simpa [Function.comp_def] using (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto (a,b,c,e) |>.comp ht
    have ht3 : Tendsto (fun n => u (ns (ms n)+3)) atTop (𝓝 e) := by
      simpa [Function.comp_def] using (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto (a,b,c,e) |>.comp ht
    have hidx : Tendsto (fun n => ns (ms n)) atTop atTop := hns.comp hms.tendsto_atTop
    have hr0 := rec_limit ht0 ht1 ht2 (fun n => hr (ns (ms n)))
    have hr1 := rec_limit ht1 ht2 ht3 (fun n => hr (ns (ms n)+1))
    have h0 := tendsto_nhds_unique (energy_tendsto (A:=A) (d:=d) hβ ha hb' ht0 ht1) (hE.comp hidx)
    have h1 := tendsto_nhds_unique (energy_tendsto (A:=A) (d:=d) hβ hb' hc ht1 ht2) (hE1.comp hidx)
    have h2 := tendsto_nhds_unique (energy_tendsto (A:=A) (d:=d) hβ hc he ht2 ht3) (hE2.comp hidx)
    have hca : c=a := energy_strict hβ hA hd hb' ha hc hr0 (h1.trans h0.symm)
    have heb : e=b := energy_strict hβ hA hd hc hb' he hr1 (h2.trans h1.symm)
    have hab : a=b := no_two_cycle hα hβ (hβ.trans ha) (hβ.trans hb')
      (by simpa only [hca] using hr0) (by simpa only [hca,heb] using hr1)
    refine ⟨a,ha,?_,ms,ht0⟩
    simpa only [hca,← hab] using hr0
  obtain ⟨r,hrβ,hrEq,ms0,ht0⟩ := extract (fun n => n) tendsto_id
  refine ⟨r, Filter.tendsto_of_subseq_tendsto ?_⟩
  intro ns hns
  obtain ⟨s,hsβ,hsEq,ms,ht⟩ := extract ns hns
  have hsr := unique_above hβ hd hsβ hrβ hsEq hrEq
  exact ⟨ms, hsr ▸ ht⟩

private theorem positive_case {α β A m M : ℝ} {u : ℕ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hm : 0 < m)
    (hb : ∀ n, m ≤ u n ∧ u n ≤ M) (hr : Rec α β A u)
    (hd : 0 < shiftParam α β A) : ∃ r : ℝ, Tendsto u atTop (𝓝 r) := by
  obtain ⟨L,hL,N,hN⟩ := enter_above hα hβ hA hm hb hr hd
  obtain ⟨r,ht⟩ := positive_core hα hβ hA hL
    (fun n => ⟨hN (n+N) (by omega), (hb (n+N)).2⟩) (shift_rec hr N) hd
  exact ⟨r,shift_back ht⟩

/-- The full original positive-solution assertion, in denominator-cleared form. -/
theorem positive_solution {α β A : ℝ} (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A)
    (u : ℕ → ℝ) (hp : ∀ n, 0 < u n) (hr : Rec α β A u) :
    ∃ r : ℝ, 0 < r ∧ Tendsto u atTop (𝓝 r) ∧
      r^3-β*r^2+(A-1)*r-α=0 := by
  obtain ⟨m,M,hm,hb⟩ := bounds hα hβ hA hp hr
  have hlim : ∃ r : ℝ, Tendsto u atTop (𝓝 r) := by
    rcases lt_trichotomy (shiftParam α β A) 0 with hd|hd|hd
    · exact negative_case hα hβ hA hm hb hr hd
    · exact zero_case hα hβ hm hb hr hd
    · exact positive_case hα hβ hA hm hb hr hd
  obtain ⟨r,ht⟩ := hlim
  have hr0 : 0 < r := hm.trans_le (ge_of_tendsto ht (Filter.Eventually.of_forall (fun n => (hb n).1)))
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr ht
  have h2 := (tendsto_add_atTop_iff_nat 2).mpr ht
  have hfix := rec_limit ht h1 h2 hr
  refine ⟨r,hr0,ht,?_⟩
  linear_combination hfix

/-- Full conjecture 16.1, also including the manuscript's nonnegative initial values.
    No parameter restrictions beyond α>0, β>0, A>0. -/
theorem conjecture_16_1 {α β A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A)
    (u : ℕ → ℝ) (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1)
    (hr : ∀ n : ℕ, u (n+2) = (α+β*u (n+1)*u n+u n)/(A+u (n+1)*u n)) :
    ∃ r : ℝ, 0 < r ∧ Tendsto u atTop (𝓝 r) ∧
      r^3-β*r^2+(A-1)*r-α=0 := by
  have hpair : ∀ n : ℕ, 0 ≤ u n ∧ 0 ≤ u (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      have hn := ih.1
      have hn1 := ih.2
      refine ⟨hn1,?_⟩
      rw [hr n]
      exact (div_pos (by positivity) (by positivity)).le
  have hpos : ∀ n : ℕ, 0 < u (n+2) := by
    intro n
    have hn := (hpair n).1
    have hn1 := (hpair n).2
    rw [hr n]
    exact div_pos (by positivity) (by positivity)
  have hrec : Rec α β A u := by
    intro n
    have hn := (hpair n).1
    have hn1 := (hpair n).2
    have hden : 0 < A+u (n+1)*u n := by positivity
    exact (eq_div_iff (ne_of_gt hden)).mp (hr n)
  obtain ⟨r,hp,ht,hfix⟩ := positive_solution hα hβ hA (fun n => u (n+2)) hpos (shift_rec hrec 2)
  exact ⟨r,hp,shift_back ht,hfix⟩

#print axioms positive_solution
#print axioms conjecture_16_1

end

end Conjecture16_1
