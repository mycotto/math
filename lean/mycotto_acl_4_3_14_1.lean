import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic

/-!
Amleh, Camouzis and Ladas, IJDE 3 (2008), 195–225, Conjectures 4.3 and 14.1.
Manuscript: https://doi.org/10.5281/zenodo.24725301.
Ma Yicen’s manuscript formalized with ChatGPT GPT-6.2 Extra High and independently checked.
Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
Run this standalone file with lake env lean in a project pinned to that revision.
-/
namespace Mycotto.Recurrence
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- The first coordinate is the old value, the second is the current value. -/
def next (α B A γ u v : ℝ) : ℝ := (α + γ*u)/(A + B*v*u + u)
def step (α B A γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, next α B A γ p.1 p.2)
def energy (α B A γ u v : ℝ) : ℝ :=
  B*u*v + u + v + α/u + α/v + (A-γ)*(Real.log u + Real.log v)
def loss (A γ u z : ℝ) : ℝ :=
  A*(z/u-1-Real.log (z/u)) + γ*(u/z-1-Real.log (u/z))

private theorem next_pos {α B A γ u v : ℝ}
    (ha : 0 < α) (hb : 0 ≤ B) (hA : 0 ≤ A) (hg : 0 ≤ γ)
    (hu : 0 < u) (hv : 0 < v) : 0 < next α B A γ u v := by
  unfold next
  positivity

private theorem loss_nonneg {A γ u z : ℝ}
    (hA : 0 ≤ A) (hg : 0 ≤ γ) (hu : 0 < u) (hz : 0 < z) :
    0 ≤ loss A γ u z := by
  have h1 : 0 ≤ z/u-1-Real.log (z/u) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hz hu))
  have h2 : 0 ≤ u/z-1-Real.log (u/z) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hu hz))
  exact add_nonneg (mul_nonneg hA h1) (mul_nonneg hg h2)

private theorem loss_strict {A γ u z : ℝ}
    (hA : 0 ≤ A) (hg : 0 ≤ γ) (hAg : 0 < A+γ)
    (hu : 0 < u) (hz : 0 < z) (hne : z ≠ u) : 0 < loss A γ u z := by
  have hne1 : z/u ≠ 1 := by
    intro h
    apply hne
    have he := (div_eq_iff hu.ne').mp h
    simpa using he
  have hne2 : u/z ≠ 1 := by
    intro h
    apply hne
    have he := (div_eq_iff hz.ne').mp h
    simpa using he.symm
  have h1 : 0 < z/u-1-Real.log (z/u) :=
    sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos hz hu) hne1)
  have h2 : 0 < u/z-1-Real.log (u/z) :=
    sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos hu hz) hne2)
  unfold loss
  by_cases h : 0 < A
  · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg hg h2.le)
  · have hg' : 0 < γ := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hA h1.le) (mul_pos hg' h2)

/-- Exact identity, not just a bound on the energy difference. -/
theorem energy_identity {α B A γ u v z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z)
    (h : z*(A+B*v*u+u) = α+γ*u) :
    energy α B A γ v z - energy α B A γ u v = - loss A γ u z := by
  have hc : B*v+1 = α/(u*z)+γ/z-A/u := by
    field_simp [hu.ne', hz.ne']
    nlinarith only [h]
  calc
    energy α B A γ v z - energy α B A γ u v =
        (z-u)*(B*v+1-α/(u*z)) + (A-γ)*(Real.log z-Real.log u) := by
          unfold energy
          field_simp [hu.ne', hv.ne', hz.ne'] <;> ring
    _ = - loss A γ u z := by
      rw [hc]
      unfold loss
      rw [Real.log_div hz.ne' hu.ne', Real.log_div hu.ne' hz.ne']
      field_simp [hu.ne', hz.ne'] <;> ring

private theorem step_cross {α B A γ u v : ℝ}
    (hb : 0 ≤ B) (hA : 0 ≤ A) (hu : 0 < u) (hv : 0 < v) :
    next α B A γ u v * (A+B*v*u+u) = α+γ*u := by
  unfold next
  have hd : 0 < A+B*v*u+u := by positivity
  exact div_mul_cancel₀ _ hd.ne'

private theorem step_energy_le {α B A γ u v : ℝ}
    (ha : 0 < α) (hb : 0 ≤ B) (hA : 0 ≤ A) (hg : 0 ≤ γ)
    (hu : 0 < u) (hv : 0 < v) :
    energy α B A γ v (next α B A γ u v) ≤ energy α B A γ u v := by
  have hz := next_pos ha hb hA hg hu hv
  have hid := energy_identity hu hv hz (step_cross (α:=α) (γ:=γ) hb hA hu hv)
  linarith [loss_nonneg hA hg hu hz]

private theorem equal_energy_step {α B A γ u v : ℝ}
    (ha : 0 < α) (hb : 0 ≤ B) (hA : 0 ≤ A) (hg : 0 ≤ γ)
    (hAg : 0 < A+γ) (hu : 0 < u) (hv : 0 < v)
    (he : energy α B A γ v (next α B A γ u v) = energy α B A γ u v) :
    next α B A γ u v = u := by
  by_contra hn
  have hz := next_pos ha hb hA hg hu hv
  have hid := energy_identity hu hv hz (step_cross (α:=α) (γ:=γ) hb hA hu hv)
  have hs := loss_strict hA hg hAg hu hz hn
  linarith

/-- Explicit coercivity constant for the one-coordinate contribution. -/
def offset (α A γ : ℝ) : ℝ :=
  A*(Real.log (α/(2*(A+1)))+1) + γ*(1-Real.log (2*(γ+1)))

private theorem coordinate_bound {α A γ u : ℝ}
    (ha : 0 < α) (hA : 0 ≤ A) (hg : 0 ≤ γ) (hu : 0 < u) :
    u/2+(α/u)/2+offset α A γ ≤ u+α/u+(A-γ)*Real.log u := by
  let c : ℝ := α/(2*(A+1))
  let d : ℝ := 2*(γ+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hc hu)
  rw [Real.log_div hc.ne' hu.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (div_pos hu hd)
  rw [Real.log_div hu.ne' hd.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hA
  have h4 := mul_le_mul_of_nonneg_left h2 hg
  have hAc : A*c ≤ α/2 := by
    dsimp [c]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*(A+1))).2
    nlinarith only [ha]
  have hGd : γ/d ≤ 1/2 := by
    apply (div_le_iff₀ hd).2
    dsimp [d]
    linarith
  have h5 : A*(c/u) ≤ (α/u)/2 := calc
    A*(c/u) = (A*c)/u := by ring
    _ ≤ (α/2)/u := div_le_div_of_nonneg_right hAc hu.le
    _ = (α/u)/2 := by ring
  have h6 : γ*(u/d) ≤ u/2 := calc
    γ*(u/d) = u*(γ/d) := by ring
    _ ≤ u*(1/2) := mul_le_mul_of_nonneg_left hGd hu.le
    _ = u/2 := by ring
  change u/2+(α/u)/2+(A*(Real.log c+1)+γ*(1-Real.log d)) ≤ _
  nlinarith only [h3,h4,h5,h6]

private theorem energy_bound {α B A γ u v : ℝ}
    (ha : 0 < α) (hb : 0 ≤ B) (hA : 0 ≤ A) (hg : 0 ≤ γ)
    (hu : 0 < u) (hv : 0 < v) :
    u/2+(α/u)/2+v/2+(α/v)/2+2*offset α A γ ≤ energy α B A γ u v := by
  have hp : 0 ≤ B*u*v := by positivity
  unfold energy
  nlinarith only [coordinate_bound ha hA hg hu, coordinate_bound ha hA hg hv, hp]

private theorem continuous_energy {α B A γ : ℝ} {p : ℝ × ℝ}
    (hu : 0 < p.1) (hv : 0 < p.2) :
    ContinuousAt (fun q : ℝ × ℝ => energy α B A γ q.1 q.2) p := by
  unfold energy
  fun_prop (disch := positivity)

private theorem continuous_step {α B A γ : ℝ} {p : ℝ × ℝ}
    (hb : 0 ≤ B) (hA : 0 ≤ A) (hu : 0 < p.1) (hv : 0 < p.2) :
    ContinuousAt (step α B A γ) p := by
  unfold step next
  fun_prop (disch := positivity)

private theorem cycle_equation {α B A γ u v : ℝ}
    (hb : 0 ≤ B) (hA : 0 ≤ A) (hu : 0 < u) (hv : 0 < v)
    (h : next α B A γ u v = u) :
    B*u*v+u+A-γ-α/u = 0 := by
  have he := step_cross (α:=α) (γ:=γ) hb hA hu hv
  rw [h] at he
  field_simp [hu.ne']
  nlinarith only [he]

private theorem no_two_cycle {α B A γ u v : ℝ}
    (ha : 0 < α) (hb : 0 ≤ B) (hA : 0 ≤ A) (hu : 0 < u) (hv : 0 < v)
    (h1 : next α B A γ u v = u) (h2 : next α B A γ v u = v) : u = v := by
  have e1 := cycle_equation hb hA hu hv h1
  have e2 := cycle_equation hb hA hv hu h2
  rcases lt_trichotomy u v with h | h | h
  · have hd := div_lt_div_of_pos_left ha hu h
    nlinarith only [e1,e2,hd,h]
  · exact h
  · have hd := div_lt_div_of_pos_left ha hv h
    nlinarith only [e1,e2,hd,h]

private theorem equilibrium_unique {α B A γ r s : ℝ}
    (ha : 0 < α) (hb : 0 ≤ B) (hA : 0 ≤ A) (hr : 0 < r) (hs : 0 < s)
    (er : next α B A γ r r = r) (es : next α B A γ s s = s) : r = s := by
  have e1 := cycle_equation hb hA hr hr er
  have e2 := cycle_equation hb hA hs hs es
  rcases lt_trichotomy r s with h | h | h
  · have hd := div_lt_div_of_pos_left ha hr h
    have hsq : r*r ≤ s*s := mul_le_mul h.le h.le hr.le hs.le
    have hm := mul_le_mul_of_nonneg_left hsq hb
    nlinarith only [e1,e2,hd,hm,h]
  · exact h
  · have hd := div_lt_div_of_pos_left ha hs h
    have hsq : s*s ≤ r*r := mul_le_mul h.le h.le hs.le hr.le
    have hm := mul_le_mul_of_nonneg_left hsq hb
    nlinarith only [e1,e2,hd,hm,h]

/-- The full positive-orbit convergence theorem, with existence and uniqueness
    of the positive limiting equilibrium. No assumed boundedness or convergence. -/
theorem converge_positive (α B A γ : ℝ)
    (ha : 0 < α) (hb : 0 ≤ B) (hA : 0 ≤ A) (hg : 0 ≤ γ) (hAg : 0 < A+γ)
    (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hr : ∀ n, x (n+2) = next α B A γ (x n) (x (n+1))) :
    ∃ r : ℝ, 0 < r ∧ next α B A γ r r = r ∧
      Tendsto x atTop (𝓝 r) ∧ (∀ s : ℝ, 0 < s → next α B A γ s s = s → s = r) := by
  let W : ℕ → ℝ × ℝ := fun n => (x n,x (n+1))
  let T : (ℝ × ℝ) → ℝ × ℝ := step α B A γ
  let E : (ℝ × ℝ) → ℝ := fun p => energy α B A γ p.1 p.2
  let V : ℕ → ℝ := E ∘ W
  let k : ℝ := offset α A γ
  have hw (n : ℕ) : W (n+1) = T (W n) := by
    change (x (n+1), x (n+1+1)) = (x (n+1), next α B A γ (x n) (x (n+1)))
    rw [show n+1+1 = n+2 by omega, hr n]
  have hmono : Antitone V := by
    apply antitone_nat_of_succ_le
    intro n
    change E (W (n+1)) ≤ E (W n)
    rw [hw]
    exact step_energy_le ha hb hA hg (hx n) (hx (n+1))
  have hbound (n : ℕ) : x n/2+(α/x n)/2+x (n+1)/2+(α/x (n+1))/2+2*k ≤ V n :=
    energy_bound ha hb hA hg (hx n) (hx (n+1))
  have hlow (n : ℕ) : 2*k ≤ V n := by
    have hxn := hx n
    have hxn1 := hx (n+1)
    have h1 : 0 ≤ x n/2 := by positivity
    have h2 : 0 ≤ (α/x n)/2 := by positivity
    have h3 : 0 ≤ x (n+1)/2 := by positivity
    have h4 : 0 ≤ (α/x (n+1))/2 := by positivity
    linarith [hbound n]
  have hV : Tendsto V atTop (𝓝 (⨅ n, V n)) := by
    apply tendsto_atTop_ciInf hmono
    refine ⟨2*k, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact hlow n
  let L : ℝ := ⨅ n, V n
  let M : ℝ := 2*|V 0-2*k|+1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := α/M
  have hδ : 0 < δ := div_pos ha hM
  have hbox (n : ℕ) : δ ≤ x n ∧ x n ≤ M := by
    have htop : V n ≤ V 0 := hmono (Nat.zero_le n)
    have hxn := hx n
    have hxn1 := hx (n+1)
    have h1 : 0 ≤ x n/2 := by positivity
    have h2 : 0 ≤ (α/x n)/2 := by positivity
    have h3 : 0 ≤ x (n+1)/2 := by positivity
    have h4 : 0 ≤ (α/x (n+1))/2 := by positivity
    have habs := le_abs_self (V 0-2*k)
    have hquot : α/x n ≤ M := by dsimp [M]; linarith [hbound n]
    constructor
    · apply (div_le_iff₀ hM).2
      have hh := (div_le_iff₀ (hx n)).1 hquot
      simpa [mul_comm] using hh
    · dsimp [M]; linarith [hbound n]
  let K : Set (ℝ × ℝ) := Icc δ M ×ˢ Icc δ M
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hWK (n : ℕ) : W n ∈ K := ⟨hbox n, hbox (n+1)⟩
  -- Any convergent subsequence of windows has a constant equilibrium limit.
  have cluster (p : ℝ × ℝ) (hp : p ∈ K) (φ : ℕ → ℕ)
      (hφ : StrictMono φ) (hpconv : Tendsto (W ∘ φ) atTop (𝓝 p)) :
      ∃ r : ℝ, 0 < r ∧ p = (r,r) ∧ next α B A γ r r = r := by
    have hu : 0 < p.1 := lt_of_lt_of_le hδ hp.1.1
    have hv : 0 < p.2 := lt_of_lt_of_le hδ hp.2.1
    have hz : 0 < (T p).2 := next_pos ha hb hA hg hu hv
    have ht1 : 0 < (T p).1 := hv
    have hφ1 : StrictMono (fun n => φ n+1) := by
      intro i j hij
      exact Nat.add_lt_add_right (hφ hij) 1
    have hφ2 : StrictMono (fun n => φ n+1+1) := by
      intro i j hij
      exact Nat.add_lt_add_right (hφ1 hij) 1
    have htconv : Tendsto (fun n => W (φ n+1)) atTop (𝓝 (T p)) := by
      have hh := (continuous_step (α:=α) (γ:=γ) hb hA hu hv).tendsto.comp hpconv
      exact hh.congr (fun n => (hw (φ n)).symm)
    have httconv : Tendsto (fun n => W (φ n+1+1)) atTop (𝓝 (T (T p))) := by
      have hh := (continuous_step (α:=α) (γ:=γ) hb hA ht1 hz).tendsto.comp htconv
      exact hh.congr (fun n => (hw (φ n+1)).symm)
    have e0 : E p = L := by
      have hh := (continuous_energy (α:=α) (B:=B) (A:=A) (γ:=γ) hu hv).tendsto.comp hpconv
      exact tendsto_nhds_unique hh (hV.comp hφ.tendsto_atTop)
    have e1 : E (T p) = L := by
      have hh := (continuous_energy (α:=α) (B:=B) (A:=A) (γ:=γ) ht1 hz).tendsto.comp htconv
      exact tendsto_nhds_unique hh (hV.comp hφ1.tendsto_atTop)
    have hzz : 0 < (T (T p)).2 := next_pos ha hb hA hg ht1 hz
    have e2 : E (T (T p)) = L := by
      have hh := (continuous_energy (α:=α) (B:=B) (A:=A) (γ:=γ) hz hzz).tendsto.comp httconv
      exact tendsto_nhds_unique hh (hV.comp hφ2.tendsto_atTop)
    have hfirst : next α B A γ p.1 p.2 = p.1 :=
      equal_energy_step ha hb hA hg hAg hu hv (e1.trans e0.symm)
    have hsecond' : next α B A γ (T p).1 (T p).2 = (T p).1 :=
      equal_energy_step ha hb hA hg hAg ht1 hz (e2.trans e1.symm)
    have hsecond : next α B A γ p.2 p.1 = p.2 := by
      change next α B A γ p.2 (next α B A γ p.1 p.2) = p.2 at hsecond'
      simpa only [hfirst] using hsecond'
    have heq := no_two_cycle ha hb hA hu hv hfirst hsecond
    refine ⟨p.1,hu, ?_, ?_⟩
    · exact Prod.ext rfl heq.symm
    · simpa only [← heq] using hfirst
  obtain ⟨p,hp,φ,hφ,hlim⟩ := hKc.tendsto_subseq hWK
  obtain ⟨r,hrp,_,hre⟩ := cluster p hp φ hφ hlim
  refine ⟨r,hrp,hre,?_,fun s hs hse => equilibrium_unique ha hb hA hs hrp hse hre⟩
  -- Exclude any subsequence a fixed distance from r using compactness again.
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hbad
  let J : Set (ℝ × ℝ) := K ∩ {q | ε ≤ dist q.1 r}
  have hclosed : IsClosed {q : ℝ × ℝ | ε ≤ dist q.1 r} :=
    isClosed_le continuous_const (continuous_fst.dist continuous_const)
  have hJ : IsCompact J := hKc.inter_right hclosed
  have hfreq : ∃ᶠ n in atTop, W n ∈ J := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n,hn,hn'⟩ := hbad N
    exact ⟨n,hn,hWK n,hn'⟩
  obtain ⟨q,hq,ψ,hψ,hqlim⟩ := hJ.tendsto_subseq' hfreq
  obtain ⟨s,hs,hqs,hse⟩ := cluster q hq.1 ψ hψ hqlim
  have hsr := equilibrium_unique ha hb hA hs hrp hse hre
  have hdist : ε ≤ dist q.1 r := hq.2
  rw [hqs, hsr] at hdist
  have hz : ε ≤ 0 := by simpa using hdist
  exact (not_le_of_gt hε) hz

-- Original equation (4.1) after shifting x_{-1} to x 0.
def ACL43 (α B : ℝ) (x : ℕ → ℝ) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ x 1 ∧
  (∀ n, 0 < (1+B*x (n+1))*x n) ∧
  (∀ n, x (n+2) = (α+x n)/((1+B*x (n+1))*x n))

theorem conjecture43 (α B : ℝ) (ha : 0 < α) (hb : 0 < B)
    (x : ℕ → ℝ) (h : ACL43 α B x) :
    ∃ r : ℝ, 0 < r ∧ B*r^3+r^2-r-α = 0 ∧ Tendsto x atTop (𝓝 r) ∧
      (∀ s : ℝ, 0 < s → B*s^3+s^2-s-α = 0 → s = r) := by
  rcases h with ⟨h0,h1,hd,hrec⟩
  have init0 : 0 < x 0 := by
    by_contra! hle
    have he : x 0 = 0 := le_antisymm hle h0
    have hh := hd 0
    rw [he,mul_zero] at hh
    exact (lt_irrefl 0) hh
  have init1 : 0 < x 1 := by
    by_contra! hle
    have he : x 1 = 0 := le_antisymm hle h1
    have hh := hd 1
    rw [he,mul_zero] at hh
    exact (lt_irrefl 0) hh
  have hp (n : ℕ) : 0 < x n ∧ 0 < x (n+1) := by
    induction n with
    | zero => exact ⟨init0,init1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change 0 < x (n+2)
      rw [hrec n]
      exact div_pos (add_pos ha ih.1) (hd n)
  have hstep (n : ℕ) : x (n+2) = next α B 0 1 (x n) (x (n+1)) := by
    rw [hrec]
    unfold next
    congr 1 <;> ring
  obtain ⟨r,hr,he,ht,hu⟩ := converge_positive α B 0 1 ha hb.le (by norm_num)
    (by norm_num) (by norm_num) x (fun n => (hp n).1) hstep
  have hec : r*(0+B*r*r+r) = α+1*r := by
    have hh := step_cross (α:=α) (γ:=1) hb.le (by norm_num : (0:ℝ) ≤ 0) hr hr
    simpa only [he] using hh
  refine ⟨r,hr,by nlinarith only [hec],ht,?_⟩
  intro s hs hse
  apply hu s hs
  unfold next
  have hpden : 0 < 0+B*s*s+s := by positivity
  apply (div_eq_iff hpden.ne').2
  nlinarith only [hse]

-- Original equation (14.1); the theorem allows γ = 0 as well.
def ACL141 (α B γ : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧
  (∀ n, x (n+2) = (α+γ*x n)/(1+B*x (n+1)*x n+x n))

theorem conjecture141 (α B γ : ℝ) (ha : 0 < α) (hb : 0 < B) (hg : 0 ≤ γ)
    (x : ℕ → ℝ) (h : ACL141 α B γ x) :
    ∃ r : ℝ, 0 < r ∧ B*r^3+r^2+(1-γ)*r-α = 0 ∧ Tendsto x atTop (𝓝 r) ∧
      (∀ s : ℝ, 0 < s → B*s^3+s^2+(1-γ)*s-α = 0 → s = r) := by
  obtain ⟨r,hr,he,ht,hu⟩ := converge_positive α B 1 γ ha hb.le (by norm_num)
    hg (by linarith) x h.1 h.2
  have hec : r*(1+B*r*r+r) = α+γ*r := by
    have hh := step_cross (α:=α) (γ:=γ) hb.le (by norm_num : (0:ℝ) ≤ 1) hr hr
    simpa only [he] using hh
  refine ⟨r,hr,by nlinarith only [hec],ht,?_⟩
  intro s hs hse
  apply hu s hs
  unfold next
  have hpden : 0 < 1+B*s*s+s := by positivity
  apply (div_eq_iff hpden.ne').2
  nlinarith only [hse]

end
end Mycotto.Recurrence

#print axioms Mycotto.Recurrence.conjecture43
#print axioms Mycotto.Recurrence.conjecture141
