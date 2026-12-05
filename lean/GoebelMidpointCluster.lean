import GoebelMidpointFejer
import GoebelMidpointResidualLittleO

/-!
# Strong cluster convergence for the Goebel midpoint iteration

Target Lean: 4.33.1
Target Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474

Both requested upstream sources were inspected. Their actual declarations
are reused, not postulated. The first theorem uses a separate existing fixed
point q; the final theorem removes even that hypothesis. In particular p is
never assumed fixed in either public statement.

Source-level candidate; kernel checking and the printed axiom reports must
be run in the pinned environment. See the accompanying verification record.
-/

open Filter Function
open scoped Topology NNReal

noncomputable section

namespace GoebelMidpointIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The direct Little-O + Fejer argument. The auxiliary fixed point `q`
need not be the subsequential limit `p`. -/
theorem midpoint_iteration_strong_cluster_converges_of_fixed
    (T : E → E) (hT : LipschitzWith 1 T)
    (x p q : E) (hq : T q = q)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hsub : Tendsto (fun k : ℕ => (midpointMap T)^[φ k] x)
      atTop (𝓝 p)) :
    T p = p ∧ Tendsto (fun n : ℕ => (midpointMap T)^[n] x)
      atTop (𝓝 p) := by
  let u : ℕ → E := fun n => (midpointMap T)^[n] x
  let r : ℕ → ℝ := fun n => dist (T (u n)) (u n)
  change Tendsto (fun k => u (φ k)) atTop (𝓝 p) at hsub
  change T p = p ∧ Tendsto u atTop (𝓝 p)
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  have hu (n : ℕ) : u (n + 1) = midpointMap T (u n) :=
    Function.iterate_succ_apply' (midpointMap T) n x

  -- Use the actual upstream strict squared-residual rate with q, not p.
  have hrate : Tendsto (fun n : ℕ => (n : ℝ) * r n ^ 2)
      atTop (𝓝 (0 : ℝ)) :=
    midpoint_iteration_residual_sq_little_o T hT x q hq
  have hrzero : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    refine Metric.tendsto_atTop.mpr ?_
    intro ε hε
    have hε2 : 0 < ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrate (ε ^ 2) hε2
    refine ⟨max N 1, ?_⟩
    intro n hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hr0 : 0 ≤ r n := dist_nonneg
    have hprod0 : 0 ≤ (n : ℝ) * r n ^ 2 := by positivity
    have hsmall : (n : ℝ) * r n ^ 2 < ε ^ 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hprod0]
        using hN n hnN
    have hsquare : r n ^ 2 ≤ (n : ℝ) * r n ^ 2 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hn1R (sq_nonneg (r n))
    have hlt : r n < ε :=
      (sq_lt_sq₀ hr0 hε.le).mp (hsquare.trans_lt hsmall)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hr0] using hlt

  -- The residual is continuous along the strongly convergent subsequence.
  have hTsub : Tendsto (fun k => T (u (φ k))) atTop (𝓝 (T p)) :=
    hT.continuous.continuousAt.tendsto.comp hsub
  have hsubres : Tendsto (fun k => r (φ k)) atTop
      (𝓝 (dist (T p) p)) := hTsub.dist hsub
  have hsubzero : Tendsto (fun k => r (φ k)) atTop (𝓝 (0 : ℝ)) :=
    hrzero.comp hφ.tendsto_atTop
  have hp : T p = p := dist_eq_zero.mp
    (tendsto_nhds_unique hsubres hsubzero)

  -- Only now apply the Fejer theorem with the limit p as the fixed point.
  have hanti : Antitone (fun n : ℕ => dist (u n) p) := by
    apply antitone_nat_of_succ_le
    intro n
    change dist (u (n + 1)) p ≤ dist (u n) p
    have hf := midpointMap_fejer T hdist p hp (u n)
    have hs : dist (u (n + 1)) p ^ 2 ≤ dist (u n) p ^ 2 := by
      rw [hu n]
      linarith only [hf, sq_nonneg (dist (T (u n)) (u n))]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hs
  refine ⟨hp, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub ε hε
  refine ⟨φ K, ?_⟩
  intro n hn
  exact (hanti hn).trans_lt (hK K le_rfl)

/-- Two-point Fejer inequality, obtained by applying the imported Fejer
lemma to the translated map z ↦ T z - T b + b, which fixes b. -/
private theorem cluster_two_point_fejer
    (T : E → E) (hT : ∀ a b : E, dist (T a) (T b) ≤ dist a b)
    (a b : E) :
    dist (midpointMap T a) (midpointMap T b) ^ 2 +
      ‖(T a - a) - (T b - b)‖ ^ 2 / 4 ≤ dist a b ^ 2 := by
  let U : E → E := fun z => T z - T b + b
  have hUb : U b = b := by simp [U]
  have hU : ∀ s t : E, dist (U s) (U t) ≤ dist s t := by
    intro s t
    have hdiff : U s - U t = T s - T t := by
      dsimp [U]
      abel
    calc
      dist (U s) (U t) = dist (T s) (T t) := by
        simp only [dist_eq_norm, hdiff]
      _ ≤ dist s t := hT s t
  have hf := midpointMap_fejer U hU b hUb a
  have hmid : midpointMap U a - b = midpointMap T a - midpointMap T b := by
    unfold midpointMap
    dsimp [U]
    module
  have hres : U a - a = (T a - a) - (T b - b) := by
    dsimp [U]
    abel
  simpa only [dist_eq_norm, hmid, hres] using hf

/-- A strongly convergent subsequence itself guarantees existence of a
fixed point. This argument does not invoke a fixed-point existence axiom.
The orbit starting at p has constant residual, so two-point Fejer forces
constant vector increments. A nonzero increment would cause linear escape,
contradicting the bounded subsequence of the original orbit. -/
private theorem cluster_fixed_point_exists
    (T : E → E) (hT : LipschitzWith 1 T) (x p : E)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hsub : Tendsto (fun k : ℕ => (midpointMap T)^[φ k] x)
      atTop (𝓝 p)) : ∃ q : E, T q = q := by
  let S : E → E := midpointMap T
  let u : ℕ → E := fun n => S^[n] x
  let v : ℕ → E := fun n => S^[n] p
  let r : ℕ → ℝ := fun n => dist (T (u n)) (u n)
  change Tendsto (fun k => u (φ k)) atTop (𝓝 p) at hsub
  have hdist : ∀ a b : E, dist (T a) (T b) ≤ dist a b := by
    intro a b
    simpa using hT.dist_le_mul a b
  have hS : LipschitzWith 1 S := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have hf := cluster_two_point_fejer T hdist a b
    have hs : dist (S a) (S b) ^ 2 ≤ dist a b ^ 2 := by
      change dist (midpointMap T a) (midpointMap T b) ^ 2 ≤ dist a b ^ 2
      linarith only [hf, sq_nonneg ‖(T a - a) - (T b - b)‖]
    have hd : dist (S a) (S b) ≤ dist a b :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mp hs
    simpa using hd
  have hu (n : ℕ) : u (n + 1) = S (u n) :=
    Function.iterate_succ_apply' S n x
  have hv (n : ℕ) : v (n + 1) = S (v n) :=
    Function.iterate_succ_apply' S n p
  have hv0 : v 0 = p := by simp [v]

  -- Shift the strongly convergent subsequence by each fixed j.
  have hshift (j : ℕ) :
      Tendsto (fun k : ℕ => u (φ k + j)) atTop (𝓝 (v j)) := by
    induction j with
    | zero => simpa only [Nat.add_zero, hv0] using hsub
    | succ j ih =>
      have hc : Tendsto (fun k : ℕ => S (u (φ k + j))) atTop
          (𝓝 (S (v j))) := hS.continuous.continuousAt.tendsto.comp ih
      simpa only [Nat.add_succ, hu, hv] using hc

  -- Antitonicity is already available through the Little-O module.
  have hranti : Antitone r := midpoint_iteration_residual_antitone T hT x
  let L : ℝ := ⨅ n : ℕ, r n
  have hbdd : BddBelow (Set.range r) := by
    refine ⟨0, ?_⟩
    rintro y ⟨n, rfl⟩
    exact dist_nonneg
  have hrlim : Tendsto r atTop (𝓝 L) := tendsto_atTop_ciInf hranti hbdd
  have hvres (j : ℕ) : dist (T (v j)) (v j) = L := by
    have hs := hshift j
    have hTs : Tendsto (fun k => T (u (φ k + j))) atTop
        (𝓝 (T (v j))) := hT.continuous.continuousAt.tendsto.comp hs
    have h1 : Tendsto (fun k : ℕ => r (φ k + j)) atTop
        (𝓝 (dist (T (v j)) (v j))) := hTs.dist hs
    have hidx : Tendsto (fun k : ℕ => φ k + j) atTop atTop :=
      (Filter.tendsto_add_atTop_nat j).comp hφ.tendsto_atTop
    have h2 : Tendsto (fun k : ℕ => r (φ k + j)) atTop (𝓝 L) :=
      hrlim.comp hidx
    exact tendsto_nhds_unique h1 h2
  have hsteps (j : ℕ) : dist (v (j + 1)) (v j) = L / 2 := by
    rw [hv j]
    change dist (midpointMap T (v j)) (v j) = L / 2
    rw [midpointMap_dist, hvres j]

  -- The squared-distance terms cancel, forcing the vector residuals equal.
  have heq (j : ℕ) : T (v (j + 1)) - v (j + 1) = T (v j) - v j := by
    have hf := cluster_two_point_fejer T hdist (v (j + 1)) (v j)
    change dist (S (v (j + 1))) (S (v j)) ^ 2 +
      ‖(T (v (j + 1)) - v (j + 1)) - (T (v j) - v j)‖ ^ 2 / 4 ≤
        dist (v (j + 1)) (v j) ^ 2 at hf
    rw [← hv (j + 1), ← hv j, hsteps (j + 1), hsteps j] at hf
    let w : E := (T (v (j + 1)) - v (j + 1)) - (T (v j) - v j)
    change (L / 2) ^ 2 + ‖w‖ ^ 2 / 4 ≤ (L / 2) ^ 2 at hf
    have hzsq : ‖w‖ ^ 2 = 0 :=
      le_antisymm (by linarith only [hf]) (sq_nonneg _)
    have hmul : ‖w‖ * ‖w‖ = 0 := by simpa only [pow_two] using hzsq
    have hz : ‖w‖ = 0 := by
      rcases mul_eq_zero.mp hmul with h | h <;> exact h
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hrvec (j : ℕ) : T (v j) - v j = T p - p := by
    induction j with
    | zero => rw [hv0]
    | succ j ih => exact (heq j).trans ih

  let d : E := (1 / 2 : ℝ) • (T p - p)
  have hstepvec (j : ℕ) : v (j + 1) - v j = d := by
    rw [hv j]
    change midpointMap T (v j) - v j = d
    calc
      midpointMap T (v j) - v j = (1 / 2 : ℝ) • (T (v j) - v j) := by
        unfold midpointMap
        module
      _ = d := by simp only [hrvec j, d]
  have hvaff (j : ℕ) : v j = p + (j : ℝ) • d := by
    induction j with
    | zero => simp [hv0]
    | succ j ih =>
      have hs : v (j + 1) = d + v j := sub_eq_iff_eq_add.mp (hstepvec j)
      rw [hs, ih, Nat.cast_succ, add_smul, one_smul]
      abel
  have hcompare (n : ℕ) : dist (v n) (u n) ≤ dist p x := by
    change dist (S^[n] p) (S^[n] x) ≤ dist p x
    simpa using (hS.iterate n).dist_le_mul p x
  have hlinear (n : ℕ) : dist (v n) p = (n : ℝ) * ‖d‖ := by
    rw [hvaff n, dist_eq_norm]
    have hz : p + (n : ℝ) • d - p = (n : ℝ) • d := by abel
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]

  -- A nonzero d makes the affine orbit escape, impossible along phi.
  have hd : d = 0 := by
    by_contra hne
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hne
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub 1 zero_lt_one
    obtain ⟨N, hN⟩ := exists_nat_gt ((dist p x + 1) / ‖d‖)
    let k : ℕ := max K N
    have hkK : K ≤ k := le_max_left _ _
    have hkN : N ≤ k := le_max_right _ _
    have hkφ : k ≤ φ k := hφ.id_le k
    have hNφ : (N : ℝ) ≤ (φ k : ℝ) := by
      exact_mod_cast hkN.trans hkφ
    have hbig : dist p x + 1 < (φ k : ℝ) * ‖d‖ :=
      (div_lt_iff₀ hdpos).mp (hN.trans_le hNφ)
    have hsmall : dist (v (φ k)) p < dist p x + 1 :=
      (dist_triangle (v (φ k)) (u (φ k)) p).trans_lt
        (add_lt_add_of_le_of_lt (hcompare (φ k)) (hK k hkK))
    rw [hlinear] at hsmall
    exact (not_lt_of_ge hbig.le) hsmall
  -- The fixed point has been constructed, not supplied as a hypothesis.
  refine ⟨p, sub_eq_zero.mp ?_⟩
  change (1 / 2 : ℝ) • (T p - p) = 0 at hd
  have hn : (1 / 2 : ℝ) * ‖T p - p‖ = 0 := by
    simpa only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), norm_zero]
      using congrArg norm hd
  apply norm_eq_zero.mp
  linarith only [hn]

/-- Full strong-cluster convergence: no fixed point is assumed at all.
This is the requested conclusion for every initial point and every strictly
increasing subsequence index. Both imported results are reused. -/
theorem midpoint_iteration_strong_cluster_converges
    (T : E → E) (hT : LipschitzWith 1 T) (x p : E)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hsub : Tendsto (fun k : ℕ => (midpointMap T)^[φ k] x)
      atTop (𝓝 p)) :
    T p = p ∧ Tendsto (fun n : ℕ => (midpointMap T)^[n] x)
      atTop (𝓝 p) := by
  obtain ⟨q, hq⟩ := cluster_fixed_point_exists T hT x p φ hφ hsub
  exact midpoint_iteration_strong_cluster_converges_of_fixed
    T hT x p q hq φ hφ hsub

end GoebelMidpointIteration

#check GoebelMidpointIteration.midpointMap_fejer
#check GoebelMidpointIteration.midpoint_iteration_residual_sq_little_o
#print axioms GoebelMidpointIteration.midpointMap_fejer
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_antitone
#print axioms GoebelMidpointIteration.midpoint_iteration_residual_sq_little_o
#print axioms GoebelMidpointIteration.midpoint_iteration_strong_cluster_converges_of_fixed
#print axioms GoebelMidpointIteration.midpoint_iteration_strong_cluster_converges
