import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! The exact hyperplane on page 1 of
24725159-bergman.pdf (zero-based indices 0,1 in place of 1,2).
The one-point compactification packages the actual limit of a sequence. -/

noncomputable section
open Set Filter Topology
namespace Gluck25
universe u

abbrev K := OnePoint ℕ
abbrev E := C(K, ℝ)

def balance : E →L[ℝ] ℝ :=
  ContinuousMap.evalCLM ℝ (OnePoint.infty : K) -
    (1 / 2 : ℝ) • (ContinuousMap.evalCLM ℝ (↑(0 : ℕ) : K) +
      ContinuousMap.evalCLM ℝ (↑(1 : ℕ) : K))

abbrev H : Submodule ℝ E := (balance : E →ₗ[ℝ] ℝ).ker
abbrev X := ↥H

theorem balance_apply (f : E) : balance f =
    f OnePoint.infty - (f (↑(0 : ℕ) : K) + f (↑(1 : ℕ) : K)) / 2 := by
  simp [balance, smul_eq_mul, div_eq_mul_inv] <;> ring

theorem hyperplane_closed : IsClosed (H : Set E) := balance.isClosed_ker

-- These declarations check the actual inherited normed real vector space structures.
def spaceNormed : NormedAddCommGroup X := inferInstance
def spaceReal : NormedSpace ℝ X := inferInstance
def spaceComplete : CompleteSpace X := inferInstance
def spaceOrder : PartialOrder X := inferInstance

def coord (x : X) (n : ℕ) : ℝ := (x : E) (↑n : K)
def lim (x : X) : ℝ := (x : E) OnePoint.infty

@[simp] theorem coord_zero (n : ℕ) : coord (0 : X) n = 0 := rfl
@[simp] theorem coord_add (x y : X) (n : ℕ) :
    coord (x + y) n = coord x n + coord y n := rfl
@[simp] theorem coord_sub (x y : X) (n : ℕ) :
    coord (x - y) n = coord x n - coord y n := rfl
@[simp] theorem coord_smul (a : ℝ) (x : X) (n : ℕ) :
    coord (a • x) n = a * coord x n := rfl
@[simp] theorem coord_neg (x : X) (n : ℕ) : coord (-x) n = -coord x n := rfl

theorem lim_eq (x : X) : lim x = (coord x 0 + coord x 1) / 2 := by
  have h : balance (x : E) = 0 := x.property
  rw [balance_apply] at h
  exact sub_eq_zero.mp h

theorem seq_tendsto (x : X) : Tendsto (coord x) atTop (𝓝 (lim x)) :=
  (OnePoint.continuous_iff_from_nat (x : E)).1 (x : E).continuous

theorem continuous_coord (n : ℕ) : Continuous (fun x : X => coord x n) := by
  exact (ContinuousMap.evalCLM ℝ (M := ℝ) (↑n : K)).continuous.comp continuous_subtype_val

theorem ext_coords {x y : X} (h : ∀ n, coord x n = coord y n) : x = y := by
  apply Subtype.ext
  apply ContinuousMap.ext
  rw [OnePoint.forall]
  constructor
  · change lim x = lim y
    rw [lim_eq x, lim_eq y, h 0, h 1]
  · exact h

/-- Every sequence satisfying the original hyperplane equation gives a point of X. -/
def ofSeq (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 ((f 0 + f 1) / 2))) : X :=
  ⟨OnePoint.continuousMapMkNat f ((f 0 + f 1) / 2) hf, by
    change balance (OnePoint.continuousMapMkNat f ((f 0 + f 1) / 2) hf) = 0
    rw [balance_apply]
    change (f 0 + f 1) / 2 - (f 0 + f 1) / 2 = 0
    ring⟩

@[simp] theorem ofSeq_coord (f : ℕ → ℝ) (hf) (n : ℕ) :
    coord (ofSeq f hf) n = f n := rfl

theorem exact_model (f : ℕ → ℝ) :
    (∃! x : X, ∀ n, coord x n = f n) ↔
      Tendsto f atTop (𝓝 ((f 0 + f 1) / 2)) := by
  constructor
  · rintro ⟨x, hx, _⟩
    have hfun : coord x = f := funext hx
    have ht := seq_tendsto x
    rw [lim_eq, hfun] at ht
    exact ht
  · intro hf
    refine ⟨ofSeq f hf, ?_, ?_⟩
    · intro n; simp
    · intro x hx
      apply ext_coords
      intro n
      simpa using hx n

/-- The actual subtype order agrees with the original order on finite coordinates. -/
theorem le_coords (x y : X) : x ≤ y ↔ ∀ n, coord x n ≤ coord y n := by
  change (x : E) ≤ (y : E) ↔ _
  rw [ContinuousMap.le_def, OnePoint.forall]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    change lim x ≤ lim y
    rw [lim_eq x, lim_eq y]
    linarith [h 0, h 1]

theorem coord_abs_le_norm (x : X) (n : ℕ) : |coord x n| ≤ ‖x‖ := by
  simpa [coord, Real.norm_eq_abs] using
    (ContinuousMap.norm_coe_le_norm (x : E) (↑n : K))

theorem norm_le_coords (x : X) (r : ℝ) : ‖x‖ ≤ r ↔ ∀ n, |coord x n| ≤ r := by
  constructor
  · exact fun h n => (coord_abs_le_norm x n).trans h
  · intro h
    change ‖(x : E)‖ ≤ r
    apply (ContinuousMap.norm_le_of_nonempty (x : E)).2
    rw [OnePoint.forall]
    constructor
    · change ‖lim x‖ ≤ r
      rw [Real.norm_eq_abs, lim_eq, abs_le]
      have h0 := abs_le.mp (h 0)
      have h1 := abs_le.mp (h 1)
      constructor <;> linarith
    · intro n
      simpa [coord, Real.norm_eq_abs] using h n

/-- The inherited norm is precisely the supremum of the finite coordinate norms. -/
theorem norm_isLUB (x : X) : IsLUB (Set.range (fun n => |coord x n|)) ‖x‖ := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact coord_abs_le_norm x n
  · intro r hr
    apply (norm_le_coords x r).2
    intro n
    exact hr (Set.mem_range_self n)

/-- Cone axioms and its normal constant. Pointedness is also a consequence
of the actual PartialOrder instance. -/
theorem cone_closed : IsClosed {x : X | 0 ≤ x} := by
  have heq : {x : X | 0 ≤ x} = ⋂ n : ℕ, {x : X | 0 ≤ coord x n} := by
    ext x
    simp [le_coords]
  rw [heq]
  exact isClosed_iInter (fun n => isClosed_le continuous_const (continuous_coord n))

theorem cone_add {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  apply (le_coords _ _).2
  intro n
  have h₁ := (le_coords _ _).1 hx n
  have h₂ := (le_coords _ _).1 hy n
  simp only [coord_zero, coord_add] at h₁ h₂ ⊢
  linarith

theorem cone_smul {a : ℝ} (ha : 0 ≤ a) {x : X} (hx : 0 ≤ x) : 0 ≤ a • x := by
  apply (le_coords _ _).2
  intro n
  have h := (le_coords _ _).1 hx n
  simp only [coord_zero, coord_smul] at h ⊢
  exact mul_nonneg ha h

theorem cone_pointed {x : X} (hx : 0 ≤ x) (hn : 0 ≤ -x) : x = 0 := by
  apply ext_coords
  intro n
  have h₁ := (le_coords _ _).1 hx n
  have h₂ := (le_coords _ _).1 hn n
  simp only [coord_zero, coord_neg] at h₁ h₂ ⊢
  linarith

theorem order_translation (x y z : X) : x + z ≤ y + z ↔ x ≤ y := by
  simp only [le_coords, coord_add, add_le_add_iff_right]

theorem order_smul {a : ℝ} (ha : 0 ≤ a) {x y : X} (h : x ≤ y) : a • x ≤ a • y := by
  apply (le_coords _ _).2
  intro n
  simp only [coord_smul]
  exact mul_le_mul_of_nonneg_left ((le_coords _ _).1 h n) ha

theorem normal_one {x y : X} (hx : 0 ≤ x) (hxy : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  apply (norm_le_coords x ‖y‖).2
  intro n
  have h₁ : 0 ≤ coord x n := by simpa using (le_coords _ _).1 hx n
  have h₂ := (le_coords _ _).1 hxy n
  rw [abs_of_nonneg h₁]
  exact h₂.trans ((le_abs_self _).trans (coord_abs_le_norm y n))

/-- Construct an eventually constant member, including its limit equation. -/
def ofEventually (f : ℕ → ℝ) (L : ℝ)
    (h : ∃ N : ℕ, ∀ n ≥ N, f n = L) (hb : L = (f 0 + f 1) / 2) : X :=
  ofSeq f (by
    rw [← hb]
    exact tendsto_nhds_of_eventually_eq (eventually_atTop.2 h))

@[simp] theorem ofEventually_coord (f : ℕ → ℝ) (L : ℝ) (h) (hb) (n : ℕ) :
    coord (ofEventually f L h hb) n = f n := rfl

def oneX : X := ofEventually (fun _ => 1) 1 ⟨0, fun _ _ => rfl⟩ (by norm_num)
@[simp] theorem one_coord (n : ℕ) : coord oneX n = 1 := rfl

theorem order_unit (x : X) : (-‖x‖) • oneX ≤ x ∧ x ≤ ‖x‖ • oneX := by
  constructor <;> apply (le_coords _ _).2 <;> intro n
  · rw [coord_smul, one_coord, mul_one]
    exact (abs_le.mp (coord_abs_le_norm x n)).1
  · rw [coord_smul, one_coord, mul_one]
    exact (abs_le.mp (coord_abs_le_norm x n)).2

/-- Coordinate probes: eta times e_k for k >= 2; eta times (e_0-e_1)
for k=0, and eta times (e_1-e_0) for k=1. -/
def probeSeq (k : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  if n = k then η else if (k = 0 ∧ n = 1) ∨ (k = 1 ∧ n = 0) then -η else 0

def probe (k : ℕ) (η : ℝ) : X := ofEventually (probeSeq k η) 0 (by
  refine ⟨k+2, ?_⟩
  intro n hn
  have hne : n ≠ k := by omega
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [probeSeq, hne, h0, h1]) (by
    by_cases hk0 : k = 0
    · subst k; simp [probeSeq]
    · by_cases hk1 : k = 1
      · subst k; simp [probeSeq]
      · have hn0 : (0 : ℕ) ≠ k := Ne.symm hk0
        have hn1 : (1 : ℕ) ≠ k := Ne.symm hk1
        simp [probeSeq, hk0, hk1, hn0, hn1])

@[simp] theorem probe_self (k : ℕ) (η : ℝ) : coord (probe k η) k = η := by
  simp [probe, probeSeq]

theorem probe_other_nonpos {k n : ℕ} (h : n ≠ k) {η : ℝ} (hη : 0 ≤ η) :
    coord (probe k η) n ≤ 0 := by
  simp only [probe, ofEventually_coord, probeSeq, if_neg h]
  split <;> linarith

/-- With zero as greatest lower bound, every coordinate can be made small.
No assumption that the probes themselves are nonnegative is used. -/
theorem coord_small {ι : Type u} (y : ι → X)
    (hpos : ∀ i, 0 ≤ y i)
    (hglb : ∀ b : X, (∀ i, b ≤ y i) → b ≤ 0)
    (k : ℕ) (η : ℝ) (hη : 0 < η) : ∃ i, coord (y i) k < η := by
  by_contra! h
  have hlower : ∀ i, probe k η ≤ y i := by
    intro i
    apply (le_coords _ _).2
    intro n
    by_cases hn : n = k
    · subst n; simpa using h i
    · have hnonneg : 0 ≤ coord (y i) n := by
        simpa using (le_coords _ _).1 (hpos i) n
      exact (probe_other_nonpos hn hη.le).trans hnonneg
  have hcontr := (le_coords _ _).1 (hglb (probe k η) hlower) k
  simp at hcontr
  linarith

/-- Directedness, not a linear order or a countable cofinal subset, is used. -/
theorem finite_small {ι : Type u} [Preorder ι] [Nonempty ι]
    (hdir : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (y : ι → X) (hy : Antitone y) (η : ℝ)
    (hsmall : ∀ n, ∃ i, coord (y i) n < η) (N : ℕ) :
    ∃ i, ∀ n < N, coord (y i) n < η := by
  induction N with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := hsmall N
    obtain ⟨k, hik, hjk⟩ := hdir i j
    refine ⟨k, ?_⟩
    intro n hn
    by_cases h : n < N
    · exact lt_of_le_of_lt ((le_coords _ _).1 (hy hik) n) (hi n h)
    · have he : n = N := by omega
      subst n
      exact lt_of_le_of_lt ((le_coords _ _).1 (hy hjk) N) hj

/-- Main analytic lemma: uniform convergence of the positive decreasing net.
The limit equation controls the entire tail after choosing one index. -/
theorem decreasing_uniform {ι : Type u} [Preorder ι] [Nonempty ι]
    (hdir : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (y : ι → X) (hy : Antitone y) (hpos : ∀ i, 0 ≤ y i)
    (hglb : ∀ b : X, (∀ i, b ≤ y i) → b ≤ 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ i, ∀ j ≥ i, ‖y j‖ < ε := by
  have hsmall : ∀ n, ∃ i, coord (y i) n < ε / 4 :=
    fun n => coord_small y hpos hglb n (ε / 4) (by positivity)
  obtain ⟨i, hi⟩ := finite_small hdir y hy (ε / 4) hsmall 2
  have hL : lim (y i) < ε / 4 := by
    rw [lim_eq]
    linarith [hi 0 (by decide), hi 1 (by decide)]
  have ht := (Metric.tendsto_nhds.mp (seq_tendsto (y i))) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  obtain ⟨j, hj⟩ := finite_small hdir y hy (ε / 4) hsmall N
  obtain ⟨k, hik, hjk⟩ := hdir i j
  refine ⟨k, ?_⟩
  intro l hkl
  have hbound : ‖y l‖ ≤ ε / 2 := by
    apply (norm_le_coords _ _).2
    intro n
    have hnonneg : 0 ≤ coord (y l) n := by simpa using (le_coords _ _).1 (hpos l) n
    rw [abs_of_nonneg hnonneg]
    by_cases hn : n < N
    · have hle := (le_coords _ _).1 (hy (hjk.trans hkl)) n
      linarith [hj n hn]
    · have hd := hN n (Nat.le_of_not_gt hn)
      rw [Real.dist_eq] at hd
      have hup := (abs_lt.mp hd).2
      have hle := (le_coords _ _).1 (hy (hik.trans hkl)) n
      linarith
  linarith

/-- Original arbitrary-net assertion, in the norm topology. -/
theorem net_sup_tendsto {ι : Type u} [Preorder ι] [Nonempty ι]
    (hdir : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (a : ι → X) (ha : Monotone a) (x : X)
    (hx : IsLUB (Set.range a) x) : Tendsto a atTop (𝓝 x) := by
  let y : ι → X := fun i => x - a i
  have hy : Antitone y := by
    intro i j hij
    apply (le_coords _ _).2
    intro n
    have hh := (le_coords _ _).1 (ha hij) n
    simp [y]
    linarith
  have hpos : ∀ i, 0 ≤ y i := by
    intro i
    apply (le_coords _ _).2
    intro n
    have hh := (le_coords _ _).1 (hx.1 (Set.mem_range_self i)) n
    simp [y]
    linarith
  have hglb : ∀ b : X, (∀ i, b ≤ y i) → b ≤ 0 := by
    intro b hb
    have hub : x - b ∈ upperBounds (Set.range a) := by
      rintro _ ⟨i, rfl⟩
      apply (le_coords _ _).2
      intro n
      have hh := (le_coords _ _).1 (hb i) n
      simp [y] at hh
      simp
      linarith
    have h := hx.2 hub
    apply (le_coords _ _).2
    intro n
    have hh := (le_coords _ _).1 h n
    simp at hh ⊢
    linarith
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨i, hi⟩ := decreasing_uniform hdir y hy hpos hglb ε hε
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [dist_eq_norm, norm_sub_rev]
  exact hi j hj

/-- s_N = e_2 + ... + e_(N+1) in zero-based notation. -/
def sFun (N n : ℕ) : ℝ := if 2 ≤ n ∧ n < N+2 then 1 else 0

def s (N : ℕ) : X := ofEventually (sFun N) 0 (by
  refine ⟨N+2, ?_⟩
  intro n hn
  simp [sFun, Nat.not_lt.mpr hn]) (by norm_num [sFun])

@[simp] theorem s_coord (N n : ℕ) : coord (s N) n = sFun N n := rfl

theorem s_values (N n : ℕ) : coord (s N) n = 0 ∨ coord (s N) n = 1 := by
  rw [s_coord, sFun]
  split <;> simp

theorem s_mono : Monotone s := by
  intro N M hNM
  apply (le_coords _ _).2
  intro n
  simp only [s_coord, sFun]
  by_cases hN : 2 ≤ n ∧ n < N+2
  · have hM : 2 ≤ n ∧ n < M+2 := by omega
    simp [hN, hM]
  · rw [if_neg hN]
    split <;> norm_num

theorem s_bounded (N : ℕ) : 0 ≤ s N ∧ s N ≤ oneX := by
  constructor <;> apply (le_coords _ _).2 <;> intro n <;>
    rcases s_values N n with h | h <;> simp [h]

theorem s_dist {N M : ℕ} (h : N < M) : dist (s M) (s N) = 1 := by
  rw [dist_eq_norm]
  apply le_antisymm
  · apply (norm_le_coords _ _).2
    intro n
    rw [coord_sub]
    rcases s_values M n with hM | hM <;>
      rcases s_values N n with hN | hN <;> norm_num [hM, hN]
  · have hM : coord (s M) (N+2) = 1 := by
      rw [s_coord, sFun, if_pos] <;> omega
    have hN : coord (s N) (N+2) = 0 := by simp [sFun]
    have hnorm := coord_abs_le_norm (s M - s N) (N+2)
    rw [coord_sub, hM, hN] at hnorm
    norm_num at hnorm
    exact hnorm

theorem s_no_norm_limit : ¬ ∃ x : X, Tendsto s atTop (𝓝 x) := by
  rintro ⟨x, hx⟩
  have h := Metric.tendsto_nhds.mp hx (1/3 : ℝ) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h₁ := hN N le_rfl
  have h₂ := hN (N+1) (by omega)
  have ht := dist_triangle (s (N+1)) x (s N)
  rw [s_dist (Nat.lt_succ_self N), dist_comm x (s N)] at ht
  linarith

/-- All u_t from the manuscript, not merely the two endpoint witnesses. -/
def uFun (t : ℝ) (n : ℕ) : ℝ := if n = 0 then t else if n = 1 then 2-t else 1

def uBound (t : ℝ) : X := ofEventually (uFun t) 1 (by
  refine ⟨2, ?_⟩
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [uFun, h0, h1]) (by simp [uFun] <;> ring)

@[simp] theorem u_coord (t : ℝ) (n : ℕ) : coord (uBound t) n = uFun t n := rfl

theorem u_upper {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2) :
    uBound t ∈ upperBounds (Set.range s) := by
  rintro _ ⟨N, rfl⟩
  apply (le_coords _ _).2
  intro n
  by_cases h0 : n = 0
  · subst n; simpa [sFun, uFun] using ht
  · by_cases h1 : n = 1
    · subst n
      have h : 0 ≤ 2-t := by linarith
      simpa [sFun, uFun] using h
    · rw [u_coord, uFun, if_neg h0, if_neg h1]
      rcases s_values N n with h | h <;> simp [h]

theorem u_minimal {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    {v : X} (hv : v ∈ upperBounds (Set.range s)) (hle : v ≤ uBound t) :
    v = uBound t := by
  have htail : ∀ n ≥ 2, coord v n = 1 := by
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have hup := (le_coords _ _).1 hle n
    rw [u_coord, uFun, if_neg h0, if_neg h1] at hup
    have hlow := (le_coords _ _).1 (hv (Set.mem_range_self (n+1))) n
    have hs : coord (s (n+1)) n = 1 := by
      rw [s_coord, sFun, if_pos] <;> omega
    rw [hs] at hlow
    exact le_antisymm hup hlow
  have hlim : lim v = 1 := tendsto_nhds_unique (seq_tendsto v)
    (tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨2, htail⟩))
  have hsum := lim_eq v
  rw [hlim] at hsum
  have h₀ := (le_coords _ _).1 hle 0
  have h₁ := (le_coords _ _).1 hle 1
  simp [uFun] at h₀ h₁
  apply ext_coords
  intro n
  by_cases hn0 : n = 0
  · subst n; simp [uFun]; linarith
  · by_cases hn1 : n = 1
    · subst n; simp [uFun]; linarith
    · have hn : 2 ≤ n := by omega
      simp [uFun, hn0, hn1, htail n hn]

theorem u_incomparable {t r : ℝ} (h : t ≠ r) :
    ¬ uBound t ≤ uBound r ∧ ¬ uBound r ≤ uBound t := by
  constructor <;> intro hle
  · have h₀ := (le_coords _ _).1 hle 0
    have h₁ := (le_coords _ _).1 hle 1
    simp [uFun] at h₀ h₁
    apply h; linarith
  · have h₀ := (le_coords _ _).1 hle 0
    have h₁ := (le_coords _ _).1 hle 1
    simp [uFun] at h₀ h₁
    apply h; linarith

theorem s_no_sup : ¬ ∃ x : X, IsLUB (Set.range s) x := by
  rintro ⟨x, hx⟩
  have e0 := u_minimal (t := 0) (by norm_num) (by norm_num) hx.1
    (hx.2 (u_upper (t := 0) (by norm_num) (by norm_num)))
  have e2 := u_minimal (t := 2) (by norm_num) (by norm_num) hx.1
    (hx.2 (u_upper (t := 2) (by norm_num) (by norm_num)))
  have he := congrArg (fun z : X => coord z 0) (e0.symm.trans e2)
  norm_num [uFun] at he

/-- Full logical counterexample: order-continuity for all increasing nets
having a supremum, but failure of the Levi property. -/
theorem counterexample :
    (∀ (ι : Type u) [Preorder ι] [Nonempty ι],
      (∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k) →
      ∀ (a : ι → X), Monotone a → ∀ x : X,
      IsLUB (Set.range a) x → Tendsto a atTop (𝓝 x)) ∧
    (∃ a : ℕ → X, Monotone a ∧ BddAbove (Set.range a) ∧
      (¬ ∃ x : X, Tendsto a atTop (𝓝 x)) ∧
      (¬ ∃ x : X, IsLUB (Set.range a) x)) := by
  constructor
  · intro ι _ _ hdir a ha x hx
    exact net_sup_tendsto hdir a ha x hx
  · refine ⟨s, s_mono, ?_, s_no_norm_limit, s_no_sup⟩
    refine ⟨oneX, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (s_bounded n).2

#print axioms exact_model
#print axioms spaceNormed
#print axioms spaceReal
#print axioms spaceComplete
#print axioms spaceOrder
#print axioms hyperplane_closed
#print axioms norm_isLUB
#print axioms cone_closed
#print axioms cone_add
#print axioms cone_smul
#print axioms cone_pointed
#print axioms order_translation
#print axioms order_smul
#print axioms normal_one
#print axioms order_unit
#print axioms net_sup_tendsto
#print axioms s_dist
#print axioms s_bounded
#print axioms u_upper
#print axioms u_minimal
#print axioms u_incomparable
#print axioms s_no_norm_limit
#print axioms s_no_sup
#print axioms counterexample

end Gluck25
