import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# A Sharp Threshold for Total Domination: A Proof of Conjecture 321

Formalization in Lean 4 of the paper:
*A Sharp Threshold for Total Domination: A Proof of Conjecture 321*
(DOI: `10.5281/zenodo.24725408`).

We prove that for every connected simple graph `G` on `n ≥ 2` vertices:
1. If `R(G) ≥ 8 / 25`, then `n ≤ 6` (`card_le_six_of_ratio_ge`).
2. If `R(G) ≥ 8 / 25`, then either `G` is well-totally-dominated or `G ≃g P_5`
   (`graffiti321_sharp`).
3. If `R(G) > 8 / 25` (in particular, if `R(G) ≥ 1 / 3`, resolving Graffiti Conjecture 321),
   then `G` is well-totally-dominated (`graffiti321_strict`, `conjecture_321`).
4. Sharpness: `P_5` has `R(P_5) = 8 / 25` and minimal total dominating sets of sizes 3 and 4
   (`pathGraph5_ratio`, `pathGraph5_not_wellTotallyDominated`).
-/

namespace Graffiti321

open SimpleGraph Finset

section Definitions

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Eccentricity `e(v) = max_{w} d(v, w)`. -/
noncomputable def eccentricity (v : V) : ℕ :=
  Finset.univ.sup (fun w => G.dist v w)

/-- Diameter `D = max_{v, w} d(v, w)`. -/
noncomputable def diam : ℕ :=
  Finset.univ.sup (fun v => eccentricity G v)

/-- Distance sum (transmission) of vertex `v`: `∑ w, d(v, w)`. -/
noncomputable def distSum (v : V) : ℕ :=
  ∑ w : V, G.dist v w

/-- Maximum distance sum `T = max_v ∑_w d(v, w)`. -/
noncomputable def maxDistSum : ℕ :=
  Finset.univ.sup (fun v => distSum G v)

/-- The Graffiti 321 ratio `R(G) = (∑ v, e(v)) / (n * T)`. -/
noncomputable def ratio : ℚ :=
  (∑ v : V, (eccentricity G v : ℚ)) / ((Fintype.card V : ℚ) * (maxDistSum G : ℚ))

/-- A total dominating set `S`: every vertex `v` (including those in `S`) has a neighbor in `S`. -/
def IsTotalDom (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj v u

/-- An inclusion-minimal total dominating set. -/
def IsMinimalTotalDom (S : Finset V) : Prop :=
  IsTotalDom G S ∧ ∀ T ⊂ S, ¬ IsTotalDom G T

/-- A graph is well-totally-dominated if all inclusion-minimal total dominating sets have the same cardinality. -/
def WellTotallyDominated : Prop :=
  ∀ S₁ S₂ : Finset V, IsMinimalTotalDom G S₁ → IsMinimalTotalDom G S₂ → S₁.card = S₂.card

/-- The 5-vertex path graph `P_5` on `Fin 5` (`0 - 1 - 2 - 3 - 4`). -/
def pathGraph5 : SimpleGraph (Fin 5) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- `G` is isomorphic to `P_5`. -/
def IsIsoToPath5 : Prop :=
  Nonempty (G ≃g pathGraph5)

end Definitions

section BasicMetric

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma dist_le_eccentricity (v w : V) : G.dist v w ≤ eccentricity G v :=
  Finset.le_sup (f := fun u => G.dist v u) (Finset.mem_univ w)

lemma eccentricity_le_diam (v : V) : eccentricity G v ≤ diam G :=
  Finset.le_sup (f := fun u => eccentricity G u) (Finset.mem_univ v)

lemma dist_le_diam (v w : V) : G.dist v w ≤ diam G :=
  (dist_le_eccentricity v w).trans (eccentricity_le_diam v)

lemma distSum_le_maxDistSum (v : V) : distSum G v ≤ maxDistSum G :=
  Finset.le_sup (f := fun u => distSum G u) (Finset.mem_univ v)

lemma exists_dist_eq_eccentricity [Nonempty V] (v : V) :
    ∃ w : V, G.dist v w = eccentricity G v := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun w => G.dist v w)
  exact ⟨w, hw.symm⟩

lemma exists_dist_eq_diam [Nonempty V] :
    ∃ a b : V, G.dist a b = diam G := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun v => eccentricity G v)
  obtain ⟨b, hb⟩ := exists_dist_eq_eccentricity (G := G) a
  exact ⟨a, b, hb.trans ha.symm⟩

lemma diam_pos (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) : 1 ≤ diam G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hpos : 0 < G.dist a b := hconn.pos_dist_of_ne hab
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (dist_le_diam a b))

lemma maxDistSum_pos (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) : 1 ≤ maxDistSum G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hpos : 0 < G.dist a b := hconn.pos_dist_of_ne hab
  have h1 : G.dist a b ≤ distSum G a :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos (h1.trans (distSum_le_maxDistSum a)))

lemma card_mul_diam_le_two_mul_maxDistSum (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V * diam G ≤ 2 * maxDistSum G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := G)
  have htri : ∀ v : V, diam G ≤ G.dist a v + G.dist b v := by
    intro v
    rw [← hab]
    calc G.dist a b ≤ G.dist a v + G.dist v b := hconn.dist_triangle
      _ = G.dist a v + G.dist b v := by rw [G.dist_comm (u := v) (v := b)]
  calc Fintype.card V * diam G
      = ∑ _v : V, diam G := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v : V, (G.dist a v + G.dist b v) := Finset.sum_le_sum (fun v _ => htri v)
    _ = distSum G a + distSum G b := by simp [distSum, Finset.sum_add_distrib]
    _ ≤ maxDistSum G + maxDistSum G := add_le_add (distSum_le_maxDistSum a) (distSum_le_maxDistSum b)
    _ = 2 * maxDistSum G := by omega

lemma sum_ecc_le_card_mul_diam :
    ∑ v : V, eccentricity G v ≤ Fintype.card V * diam G := by
  calc ∑ v : V, eccentricity G v
      ≤ ∑ _v : V, diam G := Finset.sum_le_sum (fun v _ => eccentricity_le_diam v)
    _ = Fintype.card V * diam G := by simp [Finset.sum_const, smul_eq_mul]

/-- Section 1: Any connected graph on `n ≥ 2` vertices with `R(G) ≥ 8/25` has `n ≤ 6`. -/
theorem card_le_six_of_ratio_ge (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hR : 8 * Fintype.card V * maxDistSum G ≤ 25 * ∑ v : V, eccentricity G v) :
    Fintype.card V ≤ 6 := by
  have hT : 1 ≤ maxDistSum G := maxDistSum_pos hconn hn
  have h1 : Fintype.card V * diam G ≤ 2 * maxDistSum G :=
    card_mul_diam_le_two_mul_maxDistSum hconn hn
  have h2 : ∑ v : V, eccentricity G v ≤ Fintype.card V * diam G :=
    sum_ecc_le_card_mul_diam
  have h3 : 8 * Fintype.card V * maxDistSum G ≤ 50 * maxDistSum G := by
    calc 8 * Fintype.card V * maxDistSum G
        ≤ 25 * ∑ v : V, eccentricity G v := hR
      _ ≤ 25 * (Fintype.card V * diam G) := Nat.mul_le_mul_left 25 h2
      _ ≤ 25 * (2 * maxDistSum G) := Nat.mul_le_mul_left 25 h1
      _ = 50 * maxDistSum G := by omega
  have h4 : 8 * Fintype.card V ≤ 50 := Nat.le_of_mul_le_mul_right h3 hT
  omega

lemma ratio_ge_iff (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (8 / 25 : ℚ) ≤ ratio G ↔ 8 * Fintype.card V * maxDistSum G ≤ 25 * ∑ v : V, eccentricity G v := by
  have hn_pos : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hT_pos : (0 : ℚ) < maxDistSum G := by exact_mod_cast maxDistSum_pos hconn hn
  have hden : (0 : ℚ) < (Fintype.card V : ℚ) * (maxDistSum G : ℚ) := mul_pos hn_pos hT_pos
  unfold ratio
  rw [div_le_div_iff₀ (by norm_num) hden]
  norm_cast
  constructor <;> intro h <;> linarith

lemma ratio_gt_iff (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (8 / 25 : ℚ) < ratio G ↔ 8 * Fintype.card V * maxDistSum G < 25 * ∑ v : V, eccentricity G v := by
  have hn_pos : (0 : ℚ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hT_pos : (0 : ℚ) < maxDistSum G := by exact_mod_cast maxDistSum_pos hconn hn
  have hden : (0 : ℚ) < (Fintype.card V : ℚ) * (maxDistSum G : ℚ) := mul_pos hn_pos hT_pos
  unfold ratio
  rw [div_lt_div_iff₀ (by norm_num) hden]
  norm_cast
  constructor <;> intro h <;> linarith

end BasicMetric

section ComplementMatchingAndSmallOrders

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma isTotalDom_mono {S T : Finset V} (hST : S ⊆ T) (hS : IsTotalDom G S) : IsTotalDom G T := by
  intro v
  obtain ⟨u, hu, hadj⟩ := hS v
  exact ⟨u, hST hu, hadj⟩

omit [Fintype V] in
lemma isMinimalTotalDom_iff_erase {S : Finset V} :
    IsMinimalTotalDom G S ↔ IsTotalDom G S ∧ ∀ x ∈ S, ¬ IsTotalDom G (S.erase x) := by
  constructor
  · rintro ⟨hS, hmin⟩
    exact ⟨hS, fun x hx => hmin (S.erase x) (Finset.erase_ssubset hx)⟩
  · rintro ⟨hS, herase⟩
    refine ⟨hS, fun T hTS hT => ?_⟩
    obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset hTS
    exact herase x hxS (isTotalDom_mono (Finset.subset_erase.mpr ⟨hTS.subset, hxT⟩) hT)

omit [Fintype V] in
lemma two_le_card_of_isTotalDom [Nonempty V] {S : Finset V} (hS : IsTotalDom G S) :
    2 ≤ S.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x, hxS, _⟩ := hS v
  obtain ⟨y, hyS, hxy⟩ := hS x
  have hne : x ≠ y := G.ne_of_adj hxy
  have hsub : {x, y} ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ S.card := Finset.card_le_card hsub

omit [Fintype V] in
/-- Complement-matching lemma (Section 1): if deleting some vertex `v` from `Gᶜ` leaves a graph
of maximum degree at most `1`, then every total dominating set `S` contains a total dominating pair. -/
lemma complement_matching_lemma {v : V}
    (hmatch : ∀ x : V, x ≠ v → ∀ y₁ y₂ : V, y₁ ≠ v → y₂ ≠ v → y₁ ≠ x → y₂ ≠ x →
      ¬ G.Adj x y₁ → ¬ G.Adj x y₂ → y₁ = y₂)
    {S : Finset V} (hS : IsTotalDom G S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ IsTotalDom G {p, q} := by
  obtain ⟨b, hbS, hvb⟩ := hS v
  have hbv : b ≠ v := (G.ne_of_adj hvb).symm
  by_cases hcase : ∃ c ∈ S, c ≠ v ∧ G.Adj b c
  · obtain ⟨c, hcS, hcv, hbc⟩ := hcase
    refine ⟨b, hbS, c, hcS, G.ne_of_adj hbc, ?_⟩
    intro w
    by_cases hwv : w = v
    · subst hwv; exact ⟨b, by simp, hvb⟩
    · by_cases hwb : w = b
      · subst hwb; exact ⟨c, by simp, hbc⟩
      · by_cases hwc : w = c
        · subst hwc; exact ⟨b, by simp, hbc.symm⟩
        · by_cases hadj : G.Adj w b
          · exact ⟨b, by simp, hadj⟩
          · refine ⟨c, by simp, ?_⟩
            by_contra hnc
            have heq := hmatch w hwv b c hbv hcv (Ne.symm hwb) (Ne.symm hwc) hadj hnc
            exact (G.ne_of_adj hbc) heq
  · push Not at hcase
    -- `b` has no neighbor in `S \ {v}`; hence `v ∈ S` and `{v, b}` is total dominating.
    have hvS : v ∈ S := by
      obtain ⟨u, huS, hbu⟩ := hS b
      by_cases huv : u = v
      · rwa [← huv]
      · exfalso; exact hcase u huS huv hbu
    refine ⟨v, hvS, b, hbS, hbv.symm, ?_⟩
    intro w
    by_cases hwv : w = v
    · subst hwv; exact ⟨b, by simp, hvb⟩
    · by_cases hwb : w = b
      · subst hwb; exact ⟨v, by simp, hvb.symm⟩
      · by_cases hadj : G.Adj w b
        · exact ⟨b, by simp, hadj⟩
        · refine ⟨v, by simp, ?_⟩
          obtain ⟨u, huS, hwu⟩ := hS w
          by_cases huv : u = v
          · rwa [← huv]
          · exfalso
            have hub : u ≠ b := by
              intro h; subst h; exact hadj hwu
            have hnbu : ¬ G.Adj b u := hcase u huS huv
            have heq := hmatch b hbv w u hwv huv hwb hub (fun h => hadj h.symm) hnbu
            exact (G.ne_of_adj hwu) heq

omit [Fintype V] in
lemma wellTotallyDominated_of_complement_matching [Nonempty V] {v : V}
    (hmatch : ∀ x : V, x ≠ v → ∀ y₁ y₂ : V, y₁ ≠ v → y₂ ≠ v → y₁ ≠ x → y₂ ≠ x →
      ¬ G.Adj x y₁ → ¬ G.Adj x y₂ → y₁ = y₂) :
    WellTotallyDominated G := by
  have hcard2 : ∀ S : Finset V, IsMinimalTotalDom G S → S.card = 2 := by
    intro S hS
    obtain ⟨p, hpS, q, hqS, hpq, hpqdom⟩ := complement_matching_lemma hmatch hS.1
    have hsub : {p, q} ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have heq : {p, q} = S := by
      by_contra hne
      have hss : {p, q} ⊂ S := lt_of_le_of_ne hsub hne
      exact hS.2 {p, q} hss hpqdom
    rw [← heq, Finset.card_pair hpq]
  intro S₁ S₂ h₁ h₂
  rw [hcard2 S₁ h₁, hcard2 S₂ h₂]

omit [DecidableEq V] in
lemma connected_exists_adj (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (z : V) :
    ∃ u : V, G.Adj z u := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne z
  obtain ⟨p, _⟩ := hconn.exists_walk_length_eq_dist z y
  cases p with
  | nil => exact absurd rfl hy
  | cons hadj _ => exact ⟨_, hadj⟩

/-- For `n = 4`, there exists a vertex `w` whose removal leaves a total dominating set. -/
lemma exists_erase_isTotalDom_of_card_eq_four (hconn : G.Connected) (hn : Fintype.card V = 4) :
    ∃ w : V, IsTotalDom G (Finset.univ.erase w) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := hne
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨r, Finset.mem_univ r⟩ (fun x => G.dist r x)
  have hmax : ∀ x : V, G.dist r x ≤ G.dist r w := fun x => by
    rw [← hw]
    exact Finset.le_sup (f := fun y => G.dist r y) (Finset.mem_univ x)
  refine ⟨w, ?_⟩
  intro z
  by_cases hzw : z = w
  · subst hzw
    obtain ⟨u, hadj⟩ := connected_exists_adj hconn (by omega) z
    exact ⟨u, Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ _⟩, hadj⟩
  · by_cases hzr : z = r
    · subst hzr
      have hcard : 2 ≤ ((Finset.univ.erase z).erase w).card := by
        have h1 : (Finset.univ.erase z).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hn]
        have h2 : w ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzw, Finset.mem_univ w⟩
        rw [Finset.card_erase_of_mem h2, h1]
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase z).erase w).card)
      have haw : a ≠ w := (Finset.mem_erase.mp ha).1
      have har : a ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      by_cases hadj : G.Adj z a
      · exact ⟨a, Finset.mem_erase.mpr ⟨haw, Finset.mem_univ _⟩, hadj⟩
      · have hda : 2 ≤ G.dist z a := hconn.one_lt_dist_of_ne_of_not_adj har.symm hadj
        have hdw : 2 ≤ G.dist z w := hda.trans (hmax a)
        have hnw : ¬ G.Adj z w := fun h => by
          rw [← G.dist_eq_one_iff_adj] at h; omega
        obtain ⟨u, hadju⟩ := connected_exists_adj hconn (by omega) z
        have huw : u ≠ w := by intro h; subst h; exact hnw hadju
        exact ⟨u, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ _⟩, hadju⟩
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r z
      have hp_rev : p.reverse.length = G.dist r z := by simp [hp]
      cases hpr : p.reverse with
      | nil => exact absurd rfl hzr
      | @cons _ u _ hadj q =>
        have hlen : p.reverse.length = q.length + 1 := by rw [hpr]; simp
        have hdu : G.dist r u < G.dist r z := by
          have h1 : G.dist r u ≤ q.reverse.length := G.dist_le q.reverse
          have h2 : q.reverse.length = q.length := by simp
          omega
        have huw : u ≠ w := by
          intro h; subst h
          have := hmax z
          omega
        exact ⟨u, Finset.mem_erase.mpr ⟨huw, Finset.mem_univ _⟩, hadj⟩

/-- Section 1: Every connected graph on `2 ≤ n ≤ 4` vertices is well-totally-dominated. -/
theorem wellTotallyDominated_of_card_le_four (hconn : G.Connected)
    (hn2 : 2 ≤ Fintype.card V) (hn4 : Fintype.card V ≤ 4) :
    WellTotallyDominated G := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases Nat.lt_trichotomy (Fintype.card V) 3 with hlt3 | heq3 | hgt3
  · -- n = 2
    have hn : Fintype.card V = 2 := by omega
    intro S₁ S₂ h₁ h₂
    have hc1 : S₁.card = 2 := le_antisymm ((Finset.card_le_univ S₁).trans_eq hn) (two_le_card_of_isTotalDom h₁.1)
    have hc2 : S₂.card = 2 := le_antisymm ((Finset.card_le_univ S₂).trans_eq hn) (two_le_card_of_isTotalDom h₂.1)
    omega
  · -- n = 3: complement-matching lemma applies to any vertex `v`
    obtain ⟨v⟩ := hne
    have : Nonempty V := ⟨v⟩
    refine wellTotallyDominated_of_complement_matching (v := v) ?_
    intro x hxv y₁ y₂ hy₁v hy₂v hy₁x hy₂x _ _
    by_contra hy₁₂
    have hsub : ({v, x, y₁, y₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hy₁₂]
      · simp [hy₁x.symm, hy₂x.symm]
      · simp [hxv.symm, hy₁v.symm, hy₂v.symm]
    have hle : ({v, x, y₁, y₂} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  · -- n = 4
    have hn : Fintype.card V = 4 := by omega
    have hcard2 : ∀ S : Finset V, IsMinimalTotalDom G S → S.card = 2 := by
      intro S hS
      have hge2 : 2 ≤ S.card := two_le_card_of_isTotalDom hS.1
      have hle4 : S.card ≤ 4 := (Finset.card_le_univ S).trans_eq hn
      have hne4 : S.card ≠ 4 := by
        intro h4
        have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (h4.trans hn.symm)
        obtain ⟨w, hwdom⟩ := exists_erase_isTotalDom_of_card_eq_four hconn hn
        have hss : Finset.univ.erase w ⊂ S := by
          rw [hSuniv]
          exact Finset.erase_ssubset (Finset.mem_univ w)
        exact hS.2 (Finset.univ.erase w) hss hwdom
      have hne3 : S.card ≠ 3 := by
        intro h3
        have hw_ex : ∃ w : V, w ∉ S := by
          by_contra hall
          push Not at hall
          have hle := Finset.card_le_card (fun x _ => hall x : Finset.univ ⊆ S)
          rw [Finset.card_univ, hn, h3] at hle; omega
        obtain ⟨w, hwS⟩ := hw_ex
        obtain ⟨x, hxS, hwx⟩ := hS.1 w
        obtain ⟨y, hyS, hxy⟩ := hS.1 x
        have hxy_ne : x ≠ y := G.ne_of_adj hxy
        have hcard1 : ((S.erase x).erase y).card = 1 := by
          have h1 : (S.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxS, h3]
          have hy_er : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hyS⟩
          rw [Finset.card_erase_of_mem hy_er, h1]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hz_mem : z ∈ (S.erase x).erase y := by rw [hz]; simp
        have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).1
        have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2
        have hS_eq : S = {x, y, z} := by
          have hsub : {x, y, z} ⊆ S := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
          rw [Finset.card_insert_of_notMem, Finset.card_pair hzy.symm, h3]
          simp [hxy_ne, hzx.symm]
        have huniv : Finset.univ = {w, x, y, z} := by
          refine (Finset.eq_univ_of_card {w, x, y, z} ?_).symm
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hzy.symm, hn]
          · simp [hxy_ne, hzx.symm]
          · simp [show w ≠ x from fun h => hwS (h ▸ hxS),
                  show w ≠ y from fun h => hwS (h ▸ hyS),
                  show w ≠ z from fun h => hwS (h ▸ hzS)]
        obtain ⟨u, huS, hzu⟩ := hS.1 z
        have hzu_ne : z ≠ u := G.ne_of_adj hzu
        have hu_xy : u = x ∨ u = y := by
          rw [hS_eq] at huS
          simp only [Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hzu_ne
        have hxy_dom : IsTotalDom G {x, y} := by
          intro v
          have hv : v ∈ ({w, x, y, z} : Finset V) := by rw [← huniv]; exact Finset.mem_univ v
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨x, by simp, hwx⟩
          · exact ⟨y, by simp, hxy⟩
          · exact ⟨x, by simp, hxy.symm⟩
          · rcases hu_xy with rfl | rfl
            · exact ⟨u, by simp, hzu⟩
            · exact ⟨u, by simp, hzu⟩
        have hss : ({x, y} : Finset V) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          · intro heq
            have : z ∈ ({x, y} : Finset V) := heq ▸ hzS
            simp [hzx, hzy] at this
        exact hS.2 {x, y} hss hxy_dom
      omega
    intro S₁ S₂ h₁ h₂
    rw [hcard2 S₁ h₁, hcard2 S₂ h₂]

end ComplementMatchingAndSmallOrders


section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma wellTotallyDominated_of_diam_eq_one (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hd : diam G = 1) : WellTotallyDominated G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine wellTotallyDominated_of_complement_matching (v := v) ?_
  intro x hxv y₁ y₂ hy₁v hy₂v hy₁x hy₂x hna₁ hna₂
  exfalso
  have h1 : 1 ≤ G.dist x y₁ := hconn.pos_dist_of_ne hy₁x.symm
  have h2 : G.dist x y₁ ≤ 1 := hd ▸ dist_le_diam x y₁
  have heq : G.dist x y₁ = 1 := by omega
  exact hna₁ (G.dist_eq_one_iff_adj.mp heq)

omit [Fintype V] [DecidableEq V] in
lemma walk_getVert_dist_le (hconn : G.Connected) {a b : V} (p : G.Walk a b) (k : ℕ) (hk : k ≤ p.length) :
    G.dist a (p.getVert k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : k ≤ p.length := Nat.le_of_succ_le hk
    have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk
    have htri : G.dist a (p.getVert (k + 1)) ≤
        G.dist a (p.getVert k) + G.dist (p.getVert k) (p.getVert (k + 1)) :=
      hconn.dist_triangle
    rw [G.dist_eq_one_iff_adj.mpr hadj] at htri
    have := ih hle
    omega

omit [Fintype V] [DecidableEq V] in
lemma shortest_path_vertices (hconn : G.Connected) (a b : V) :
    ∃ f : Fin (G.dist a b + 1) → V,
      f 0 = a ∧
      f ⟨G.dist a b, Nat.lt_succ_self _⟩ = b ∧
      Function.Injective f ∧
      (∀ i, G.dist a (f i) = i.val) ∧
      (∀ i, G.dist (f i) b = G.dist a b - i.val) ∧
      (∀ i j, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist a b
  let d := G.dist a b
  let f : Fin (d + 1) → V := fun i => p.getVert i.val
  have hda : ∀ i : Fin (d + 1), G.dist a (f i) = i.val := by
    intro i
    have hi : i.val ≤ p.length := by rw [hp]; exact Nat.lt_succ_iff.mp i.isLt
    have h1 : G.dist a (f i) ≤ i.val := walk_getVert_dist_le hconn p i.val hi
    have h2 : G.dist (f i) b ≤ d - i.val := by
      have hrev : p.reverse.getVert (d - i.val) = f i := by
        simp only [f, Walk.getVert_reverse, hp]
        dsimp only [d]
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp i.isLt)]
      have hle' : d - i.val ≤ p.reverse.length := by
        rw [Walk.length_reverse, hp]; exact Nat.sub_le _ _
      have hle_dist := walk_getVert_dist_le hconn p.reverse (d - i.val) hle'
      rw [hrev, G.dist_comm] at hle_dist
      exact hle_dist
    have htri : d ≤ G.dist a (f i) + G.dist (f i) b := hconn.dist_triangle
    omega
  have hdb : ∀ i : Fin (d + 1), G.dist (f i) b = d - i.val := by
    intro i
    have hi : i.val ≤ p.length := by rw [hp]; exact Nat.lt_succ_iff.mp i.isLt
    have h2 : G.dist (f i) b ≤ d - i.val := by
      have hrev : p.reverse.getVert (d - i.val) = f i := by
        simp only [f, Walk.getVert_reverse, hp]
        dsimp only [d]
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp i.isLt)]
      have hle' : d - i.val ≤ p.reverse.length := by
        rw [Walk.length_reverse, hp]; exact Nat.sub_le _ _
      have hle_dist := walk_getVert_dist_le hconn p.reverse (d - i.val) hle'
      rw [hrev, G.dist_comm] at hle_dist
      exact hle_dist
    have htri : d ≤ G.dist a (f i) + G.dist (f i) b := hconn.dist_triangle
    have := hda i
    omega
  refine ⟨f, by simp [f], by simp [f, ← hp], ?_, hda, hdb, ?_⟩
  · intro i j hij
    have hi : G.dist a (f i) = G.dist a (f j) := by rw [hij]
    rw [hda i, hda j] at hi
    exact Fin.ext hi
  · intro i j
    constructor
    · intro hadj
      have h1 : G.dist a (f j) ≤ G.dist a (f i) + 1 := by
        have := hconn.dist_triangle (u := a) (v := f i) (w := f j)
        rw [G.dist_eq_one_iff_adj.mpr hadj] at this
        exact this
      have h2 : G.dist a (f i) ≤ G.dist a (f j) + 1 := by
        have := hconn.dist_triangle (u := a) (v := f j) (w := f i)
        rw [G.dist_eq_one_iff_adj.mpr hadj.symm] at this
        exact this
      rw [hda i, hda j] at h1 h2
      have hne : i.val ≠ j.val := by
        intro heq
        have : i = j := Fin.ext heq
        subst this
        exact G.loopless.irrefl _ hadj
      omega
    · intro h
      rcases h with h | h
      · have hlt : i.val < p.length := by rw [hp]; omega
        have hadj := p.adj_getVert_succ hlt
        have hj' : j.val = i.val + 1 := by omega
        simpa [f, hj'] using hadj
      · have hlt : j.val < p.length := by rw [hp]; omega
        have hadj := p.adj_getVert_succ hlt
        have hi' : i.val = j.val + 1 := by omega
        simpa [f, hi'] using hadj.symm

section
open Classical in
lemma distSum_add_degree_of_diam_eq_two (hconn : G.Connected) (hd : diam G = 2) (v : V) :
    distSum G v + G.degree v = 2 * (Fintype.card V - 1) := by
  have hval : ∀ w : V, G.dist v w =
      if w = v then 0 else if G.Adj v w then 1 else 2 := by
    intro w
    split_ifs with h1 h2
    · subst h1; simp
    · exact G.dist_eq_one_iff_adj.mpr h2
    · have hge : 2 ≤ G.dist v w := hconn.one_lt_dist_of_ne_of_not_adj (Ne.symm h1) h2
      have hle : G.dist v w ≤ 2 := hd ▸ dist_le_diam v w
      omega
  have hsum : distSum G v = ∑ w : V, if w = v then 0 else if G.Adj v w then 1 else 2 := by
    unfold distSum
    refine Finset.sum_congr rfl (fun w _ => hval w)
  have hadd : ∀ w : V,
      (if w = v then 0 else if G.Adj v w then 1 else 2) + (if G.Adj v w then 1 else 0) =
      if w = v then 0 else 2 := by
    intro w
    split_ifs with h1 h2
    · subst h1; exfalso; exact G.loopless.irrefl _ h2
    · rfl
    · omega
    · rfl
  have hdeg : G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
    rw [← G.card_neighborFinset_eq_degree, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext w; simp [G.mem_neighborFinset]
  rw [hsum, hdeg, ← Finset.sum_add_distrib]
  simp_rw [hadd]
  have hconst : (∑ w : V, if w = v then 0 else 2) = 2 * (Fintype.card V - 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun w : V => w ≠ v)).card = Fintype.card V - 1 := by
      have : Finset.univ.filter (fun w : V => w ≠ v) = Finset.univ.erase v := by
        ext w; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    rw [hcard]
    omega
  exact hconst
end

end GraphHelpers


section IsoAndCycles

/-- `C_5` on `Fin 5`. -/
def cycleGraph5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance : DecidableRel cycleGraph5.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val))

/-- `C_6` on `Fin 6`. -/
def cycleGraph6 : SimpleGraph (Fin 6) where
  Adj i j := (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance : DecidableRel cycleGraph6.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val))

instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Decidable (IsTotalDom G S) :=
  Fintype.decidableForallFintype

instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Decidable (IsMinimalTotalDom G S) :=
  inferInstanceAs (Decidable (IsTotalDom G S ∧ ∀ T ⊂ S, ¬ IsTotalDom G T))

lemma cycleGraph5_wellTotallyDominated : WellTotallyDominated cycleGraph5 := by
  have hcard : ∀ S : Finset (Fin 5), IsMinimalTotalDom cycleGraph5 S → S.card = 3 := by
    decide
  intro S₁ S₂ h₁ h₂
  rw [hcard S₁ h₁, hcard S₂ h₂]

lemma cycleGraph6_wellTotallyDominated : WellTotallyDominated cycleGraph6 := by
  have hge4 : ∀ S : Finset (Fin 6), IsTotalDom cycleGraph6 S →
      2 ≤ (S ∩ ({0, 2, 4} : Finset (Fin 6))).card ∧
      2 ≤ (S ∩ ({1, 3, 5} : Finset (Fin 6))).card := by
    intro S hS
    have h0 := hS 0
    have h1 := hS 1
    have h2 := hS 2
    have h3 := hS 3
    have h4 := hS 4
    have h5 := hS 5
    have adj0 : ∀ u : Fin 6, cycleGraph6.Adj 0 u ↔ u = 1 ∨ u = 5 := by decide
    have adj1 : ∀ u : Fin 6, cycleGraph6.Adj 1 u ↔ u = 0 ∨ u = 2 := by decide
    have adj2 : ∀ u : Fin 6, cycleGraph6.Adj 2 u ↔ u = 1 ∨ u = 3 := by decide
    have adj3 : ∀ u : Fin 6, cycleGraph6.Adj 3 u ↔ u = 2 ∨ u = 4 := by decide
    have adj4 : ∀ u : Fin 6, cycleGraph6.Adj 4 u ↔ u = 3 ∨ u = 5 := by decide
    have adj5 : ∀ u : Fin 6, cycleGraph6.Adj 5 u ↔ u = 4 ∨ u = 0 := by decide
    simp only [adj0] at h0; simp only [adj1] at h1; simp only [adj2] at h2
    simp only [adj3] at h3; simp only [adj4] at h4; simp only [adj5] at h5
    constructor
    · by_cases h0S : (0 : Fin 6) ∈ S <;> by_cases h2S : (2 : Fin 6) ∈ S <;> by_cases h4S : (4 : Fin 6) ∈ S
      · exact le_trans (by decide) (Finset.card_le_card (show ({0, 2} : Finset (Fin 6)) ⊆ S ∩ {0, 2, 4} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exact le_trans (by decide) (Finset.card_le_card (show ({0, 2} : Finset (Fin 6)) ⊆ S ∩ {0, 2, 4} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exact le_trans (by decide) (Finset.card_le_card (show ({0, 4} : Finset (Fin 6)) ⊆ S ∩ {0, 2, 4} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exfalso; rcases h3 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
      · exact le_trans (by decide) (Finset.card_le_card (show ({2, 4} : Finset (Fin 6)) ⊆ S ∩ {0, 2, 4} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exfalso; rcases h5 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
      · exfalso; rcases h1 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
      · exfalso; rcases h1 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
    · by_cases h1S : (1 : Fin 6) ∈ S <;> by_cases h3S : (3 : Fin 6) ∈ S <;> by_cases h5S : (5 : Fin 6) ∈ S
      · exact le_trans (by decide) (Finset.card_le_card (show ({1, 3} : Finset (Fin 6)) ⊆ S ∩ {1, 3, 5} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exact le_trans (by decide) (Finset.card_le_card (show ({1, 3} : Finset (Fin 6)) ⊆ S ∩ {1, 3, 5} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exact le_trans (by decide) (Finset.card_le_card (show ({1, 5} : Finset (Fin 6)) ⊆ S ∩ {1, 3, 5} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exfalso; rcases h4 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
      · exact le_trans (by decide) (Finset.card_le_card (show ({3, 5} : Finset (Fin 6)) ⊆ S ∩ {1, 3, 5} from by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [*]))
      · exfalso; rcases h0 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
      · exfalso; rcases h2 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
      · exfalso; rcases h0 with ⟨u, hu, rfl | rfl⟩ <;> contradiction
  have hdom4 : ∀ a b : Fin 6, a ∈ ({0, 2, 4} : Finset (Fin 6)) → b ∈ ({0, 2, 4} : Finset (Fin 6)) → a ≠ b →
      ∀ c d : Fin 6, c ∈ ({1, 3, 5} : Finset (Fin 6)) → d ∈ ({1, 3, 5} : Finset (Fin 6)) → c ≠ d →
      IsTotalDom cycleGraph6 {a, b, c, d} := by
    decide
  have hcard : ∀ S : Finset (Fin 6), IsMinimalTotalDom cycleGraph6 S → S.card = 4 := by
    intro S ⟨hS, hmin⟩
    obtain ⟨heven, hodd⟩ := hge4 S hS
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ {0, 2, 4}).card)
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ {1, 3, 5}).card)
    have haS : a ∈ S := (Finset.mem_inter.mp ha).1
    have haE : a ∈ ({0, 2, 4} : Finset (Fin 6)) := (Finset.mem_inter.mp ha).2
    have hbS : b ∈ S := (Finset.mem_inter.mp hb).1
    have hbE : b ∈ ({0, 2, 4} : Finset (Fin 6)) := (Finset.mem_inter.mp hb).2
    have hcS : c ∈ S := (Finset.mem_inter.mp hc).1
    have hcO : c ∈ ({1, 3, 5} : Finset (Fin 6)) := (Finset.mem_inter.mp hc).2
    have hdS : d ∈ S := (Finset.mem_inter.mp hd).1
    have hdO : d ∈ ({1, 3, 5} : Finset (Fin 6)) := (Finset.mem_inter.mp hd).2
    have hsub : {a, b, c, d} ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have heq : {a, b, c, d} = S := by
      by_contra hne
      exact hmin {a, b, c, d} (lt_of_le_of_ne hsub hne) (hdom4 a b haE hbE hab c d hcO hdO hcd)
    rw [← heq]
    have hac : a ≠ c := by intro h; subst h; rcases (by simpa using haE : a = 0 ∨ a = 2 ∨ a = 4) with rfl | rfl | rfl <;> simp at hcO
    have had : a ≠ d := by intro h; subst h; rcases (by simpa using haE : a = 0 ∨ a = 2 ∨ a = 4) with rfl | rfl | rfl <;> simp at hdO
    have hbc : b ≠ c := by intro h; subst h; rcases (by simpa using hbE : b = 0 ∨ b = 2 ∨ b = 4) with rfl | rfl | rfl <;> simp at hcO
    have hbd : b ≠ d := by intro h; subst h; rcases (by simpa using hbE : b = 0 ∨ b = 2 ∨ b = 4) with rfl | rfl | rfl <;> simp at hdO
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  intro S₁ S₂ h₁ h₂
  rw [hcard S₁ h₁, hcard S₂ h₂]

lemma wellTotallyDominated_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : WellTotallyDominated H) : WellTotallyDominated G := by
  have hdom : ∀ S : Finset V, IsTotalDom G S ↔ IsTotalDom H (S.map e.toEquiv.toEmbedding) := by
    intro S
    constructor
    · intro hS w
      obtain ⟨u, huS, hadj⟩ := hS (e.symm w)
      refine ⟨e u, Finset.mem_map.mpr ⟨u, huS, rfl⟩, ?_⟩
      simpa using e.map_rel_iff.mpr hadj
    · intro hS v
      obtain ⟨w, hwS, hadj⟩ := hS (e v)
      obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hwS
      exact ⟨u, huS, e.map_rel_iff.mp hadj⟩
  have hmin : ∀ S : Finset V, IsMinimalTotalDom G S →
      IsMinimalTotalDom H (S.map e.toEquiv.toEmbedding) := by
    intro S ⟨hS, hminS⟩
    refine ⟨(hdom S).mp hS, fun T hTS hT => ?_⟩
    let T' := T.map e.symm.toEquiv.toEmbedding
    have hT'sub : T' ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro v hv
        obtain ⟨w, hwT, rfl⟩ := Finset.mem_map.mp hv
        have hw' := hTS.subset hwT
        obtain ⟨u, huS, huw⟩ := Finset.mem_map.mp hw'
        have : e.symm w = u := e.symm_apply_eq.mpr huw.symm
        simpa using this ▸ huS
      · intro heq
        have : T.card = S.card := by
          have := congrArg Finset.card heq
          simpa [T'] using this
        have hlt := Finset.card_lt_card hTS
        simp at hlt
        omega
    have hT'dom : IsTotalDom G T' := by
      rw [hdom T']
      have hmap : T'.map e.toEquiv.toEmbedding = T := by
        ext w
        simp only [T', Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, ⟨a, ha, hax⟩, rfl⟩; rw [← hax, e.apply_symm_apply]; exact ha
        · intro hw; exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
      rwa [hmap]
    exact hminS T' hT'sub hT'dom
  intro S₁ S₂ h₁ h₂
  have hc := hH _ _ (hmin S₁ h₁) (hmin S₂ h₂)
  simpa using hc

end IsoAndCycles


section TwoRegularCycles

lemma walk_exists_crossing {V : Type*} (H : SimpleGraph V) (A : Finset V)
    {u w : V} (p : H.Walk u w) (hu : u ∈ A) (hw : w ∉ A) :
    ∃ x ∈ A, ∃ y ∉ A, H.Adj x y := by
  induction p with
  | nil => exact absurd hu hw
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ A
    · exact ih hv hw
    · exact ⟨u, hu, v, hv, hadj⟩

lemma connected_exists_crossing {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hconn : H.Connected) (A : Finset V) (hAne : A.Nonempty) (hAnuniv : A ≠ Finset.univ) :
    ∃ x ∈ A, ∃ y ∉ A, H.Adj x y := by
  obtain ⟨u, hu⟩ := hAne
  have hw_ex : ∃ w : V, w ∉ A := by
    by_contra hall
    push Not at hall
    exact hAnuniv (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w, hw⟩ := hw_ex
  exact walk_exists_crossing H A (hconn u w).some hu hw

lemma two_regular_connected_card_six_iso_cycle6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (hn : Fintype.card V = 6) (hreg : ∀ v : V, H.degree v = 2) :
    Nonempty (H ≃g cycleGraph6) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hv0_ne : (H.neighborFinset v0).Nonempty :=
    Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree, hreg v0]; omega)
  obtain ⟨v1, hv1_mem⟩ := hv0_ne
  have h01 : H.Adj v0 v1 := (H.mem_neighborFinset v0 v1).mp hv1_mem
  have hv01 : v0 ≠ v1 := H.ne_of_adj h01
  have hdeg1_er : ((H.neighborFinset v1).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v1 v0).mpr h01.symm),
        H.card_neighborFinset_eq_degree, hreg v1]
  obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hdeg1_er
  have hv2_mem : v2 ∈ (H.neighborFinset v1).erase v0 := by rw [hv2_eq]; simp
  have hv20 : v2 ≠ v0 := (Finset.mem_erase.mp hv2_mem).1
  have h12 : H.Adj v1 v2 := (H.mem_neighborFinset v1 v2).mp (Finset.mem_erase.mp hv2_mem).2
  have hv12 : v1 ≠ v2 := H.ne_of_adj h12
  have hdeg2_er : ((H.neighborFinset v2).erase v1).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v2 v1).mpr h12.symm),
        H.card_neighborFinset_eq_degree, hreg v2]
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hdeg2_er
  have hv3_mem : v3 ∈ (H.neighborFinset v2).erase v1 := by rw [hv3_eq]; simp
  have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp hv3_mem).1
  have h23 : H.Adj v2 v3 := (H.mem_neighborFinset v2 v3).mp (Finset.mem_erase.mp hv3_mem).2
  have hv23 : v2 ≠ v3 := H.ne_of_adj h23
  have hv30 : v3 ≠ v0 := by
    intro h
    let A : Finset V := {v0, v1, v2}
    have hAcard : A.card ≤ 3 := by
      have c1 : A.card ≤ ({v1, v2} : Finset V).card + 1 := Finset.card_insert_le v0 {v1, v2}
      have c2 : ({v1, v2} : Finset V).card ≤ 2 := Finset.card_insert_le v1 {v2}
      omega
    have hAnu : A ≠ Finset.univ := fun heq => by
      have := congrArg Finset.card heq; rw [Finset.card_univ, hn] at this; omega
    obtain ⟨x, hxA, y, hyA, hxy⟩ := connected_exists_crossing H hconn A ⟨v0, by simp [A]⟩ hAnu
    have h20 : H.Adj v2 v0 := h ▸ h23
    have hx_sub : H.neighborFinset x ⊆ A := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl
      · have hsub : {v1, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01
          · exact (H.mem_neighborFinset _ _).mpr h20.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv12])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01.symm
          · exact (H.mem_neighborFinset _ _).mpr h12
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv20.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v1} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h20
          · exact (H.mem_neighborFinset _ _).mpr h12.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv01])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
    exact hyA (hx_sub ((H.mem_neighborFinset x y).mpr hxy))
  have hdeg3_er : ((H.neighborFinset v3).erase v2).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v3 v2).mpr h23.symm),
        H.card_neighborFinset_eq_degree, hreg v3]
  obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp hdeg3_er
  have hv4_mem : v4 ∈ (H.neighborFinset v3).erase v2 := by rw [hv4_eq]; simp
  have hv42 : v4 ≠ v2 := (Finset.mem_erase.mp hv4_mem).1
  have h34 : H.Adj v3 v4 := (H.mem_neighborFinset v3 v4).mp (Finset.mem_erase.mp hv4_mem).2
  have hv34 : v3 ≠ v4 := H.ne_of_adj h34
  have hv41 : v4 ≠ v1 := by
    intro h
    have h31 : H.Adj v3 v1 := h ▸ h34
    have hsub : {v0, v2, v3} ⊆ H.neighborFinset v1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (H.mem_neighborFinset _ _).mpr h01.symm
      · exact (H.mem_neighborFinset _ _).mpr h12
      · exact (H.mem_neighborFinset _ _).mpr h31.symm
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, hreg v1, Finset.card_insert_of_notMem,
        Finset.card_pair hv23] at hle
    · omega
    · simp [hv20.symm, hv30.symm]
  have hv40 : v4 ≠ v0 := by
    intro h
    let A : Finset V := {v0, v1, v2, v3}
    have hAcard : A.card ≤ 4 := by
      have c1 : A.card ≤ ({v1, v2, v3} : Finset V).card + 1 := Finset.card_insert_le v0 {v1, v2, v3}
      have c2 : ({v1, v2, v3} : Finset V).card ≤ ({v2, v3} : Finset V).card + 1 := Finset.card_insert_le v1 {v2, v3}
      have c3 : ({v2, v3} : Finset V).card ≤ 2 := Finset.card_insert_le v2 {v3}
      omega
    have hAnu : A ≠ Finset.univ := fun heq => by
      have := congrArg Finset.card heq; rw [Finset.card_univ, hn] at this; omega
    obtain ⟨x, hxA, y, hyA, hxy⟩ := connected_exists_crossing H hconn A ⟨v0, by simp [A]⟩ hAnu
    have h30 : H.Adj v3 v0 := h ▸ h34
    have hx_sub : H.neighborFinset x ⊆ A := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl | rfl
      · have hsub : {v1, v3} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01
          · exact (H.mem_neighborFinset _ _).mpr h30.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv31.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01.symm
          · exact (H.mem_neighborFinset _ _).mpr h12
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv20.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v1, v3} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h12.symm
          · exact (H.mem_neighborFinset _ _).mpr h23
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv31.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h30
          · exact (H.mem_neighborFinset _ _).mpr h23.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv20.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
    exact hyA (hx_sub ((H.mem_neighborFinset x y).mpr hxy))
  have hdeg4_er : ((H.neighborFinset v4).erase v3).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v4 v3).mpr h34.symm),
        H.card_neighborFinset_eq_degree, hreg v4]
  obtain ⟨v5, hv5_eq⟩ := Finset.card_eq_one.mp hdeg4_er
  have hv5_mem : v5 ∈ (H.neighborFinset v4).erase v3 := by rw [hv5_eq]; simp
  have hv53 : v5 ≠ v3 := (Finset.mem_erase.mp hv5_mem).1
  have h45 : H.Adj v4 v5 := (H.mem_neighborFinset v4 v5).mp (Finset.mem_erase.mp hv5_mem).2
  have hv45 : v4 ≠ v5 := H.ne_of_adj h45
  have hv51 : v5 ≠ v1 := by
    intro h
    have h41 : H.Adj v4 v1 := h ▸ h45
    have hsub : {v0, v2, v4} ⊆ H.neighborFinset v1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (H.mem_neighborFinset _ _).mpr h01.symm
      · exact (H.mem_neighborFinset _ _).mpr h12
      · exact (H.mem_neighborFinset _ _).mpr h41.symm
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, hreg v1, Finset.card_insert_of_notMem,
        Finset.card_pair hv42.symm] at hle
    · omega
    · simp [hv20.symm, hv40.symm]
  have hv52 : v5 ≠ v2 := by
    intro h
    have h42 : H.Adj v4 v2 := h ▸ h45
    have hsub : {v1, v3, v4} ⊆ H.neighborFinset v2 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (H.mem_neighborFinset _ _).mpr h12.symm
      · exact (H.mem_neighborFinset _ _).mpr h23
      · exact (H.mem_neighborFinset _ _).mpr h42.symm
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, hreg v2, Finset.card_insert_of_notMem,
        Finset.card_pair hv34] at hle
    · omega
    · simp [hv31.symm, hv41.symm]
  have hv50 : v5 ≠ v0 := by
    intro h
    let A : Finset V := {v0, v1, v2, v3, v4}
    have hAcard : A.card ≤ 5 := by
      have c1 : A.card ≤ ({v1, v2, v3, v4} : Finset V).card + 1 := Finset.card_insert_le v0 {v1, v2, v3, v4}
      have c2 : ({v1, v2, v3, v4} : Finset V).card ≤ ({v2, v3, v4} : Finset V).card + 1 := Finset.card_insert_le v1 {v2, v3, v4}
      have c3 : ({v2, v3, v4} : Finset V).card ≤ ({v3, v4} : Finset V).card + 1 := Finset.card_insert_le v2 {v3, v4}
      have c4 : ({v3, v4} : Finset V).card ≤ 2 := Finset.card_insert_le v3 {v4}
      omega
    have hAnu : A ≠ Finset.univ := fun heq => by
      have := congrArg Finset.card heq; rw [Finset.card_univ, hn] at this; omega
    obtain ⟨x, hxA, y, hyA, hxy⟩ := connected_exists_crossing H hconn A ⟨v0, by simp [A]⟩ hAnu
    have h40 : H.Adj v4 v0 := h ▸ h45
    have hx_sub : H.neighborFinset x ⊆ A := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl | rfl | rfl
      · have hsub : {v1, v4} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01
          · exact (H.mem_neighborFinset _ _).mpr h40.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv41.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01.symm
          · exact (H.mem_neighborFinset _ _).mpr h12
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv20.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v1, v3} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h12.symm
          · exact (H.mem_neighborFinset _ _).mpr h23
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv31.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v2, v4} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h23.symm
          · exact (H.mem_neighborFinset _ _).mpr h34
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv42.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v3} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h40
          · exact (H.mem_neighborFinset _ _).mpr h34.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv30.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
    exact hyA (hx_sub ((H.mem_neighborFinset x y).mpr hxy))
  -- Now `v5` has a neighbor `w ≠ v4`; `w` must be `v0`.
  have hdeg5_er : ((H.neighborFinset v5).erase v4).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v5 v4).mpr h45.symm),
        H.card_neighborFinset_eq_degree, hreg v5]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdeg5_er
  have hw_mem : w ∈ (H.neighborFinset v5).erase v4 := by rw [hw_eq]; simp
  have hw4 : w ≠ v4 := (Finset.mem_erase.mp hw_mem).1
  have h5w : H.Adj v5 w := (H.mem_neighborFinset v5 w).mp (Finset.mem_erase.mp hw_mem).2
  have hw5 : w ≠ v5 := (H.ne_of_adj h5w).symm
  have huniv : Finset.univ = ({v0, v1, v2, v3, v4, v5} : Finset V) := by
    refine (Finset.eq_univ_of_card {v0, v1, v2, v3, v4, v5} ?_).symm
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair hv45, hn]
    · simp [hv53.symm, hv34]
    all_goals simp [hv01, hv20.symm, hv30.symm, hv40.symm, hv50.symm,
                    hv12, hv31.symm, hv41.symm, hv51.symm,
                    hv23, hv42.symm, hv52.symm]
  have hw_v0 : w = v0 := by
    have hmem : w ∈ ({v0, v1, v2, v3, v4, v5} : Finset V) := by rw [← huniv]; exact Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hw0 | hw1 | hw2 | hw3 | hw4' | hw5'
    · exact hw0
    · exfalso
      have h51 : H.Adj v5 v1 := hw1 ▸ h5w
      have hsub : {v0, v2, v5} ⊆ H.neighborFinset v1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (H.mem_neighborFinset _ _).mpr h01.symm
        · exact (H.mem_neighborFinset _ _).mpr h12
        · exact (H.mem_neighborFinset _ _).mpr h51.symm
      have hle := Finset.card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, hreg v1, Finset.card_insert_of_notMem,
          Finset.card_pair hv52.symm] at hle
      · omega
      · simp [hv20.symm, hv50.symm]
    · exfalso
      have h52 : H.Adj v5 v2 := hw2 ▸ h5w
      have hsub : {v1, v3, v5} ⊆ H.neighborFinset v2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (H.mem_neighborFinset _ _).mpr h12.symm
        · exact (H.mem_neighborFinset _ _).mpr h23
        · exact (H.mem_neighborFinset _ _).mpr h52.symm
      have hle := Finset.card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, hreg v2, Finset.card_insert_of_notMem,
          Finset.card_pair hv53.symm] at hle
      · omega
      · simp [hv31.symm, hv51.symm]
    · exfalso
      have h53 : H.Adj v5 v3 := hw3 ▸ h5w
      have hsub : {v2, v4, v5} ⊆ H.neighborFinset v3 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (H.mem_neighborFinset _ _).mpr h23.symm
        · exact (H.mem_neighborFinset _ _).mpr h34
        · exact (H.mem_neighborFinset _ _).mpr h53.symm
      have hle := Finset.card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, hreg v3, Finset.card_insert_of_notMem,
          Finset.card_pair hv45] at hle
      · omega
      · simp [hv42.symm, hv52.symm]
    · exact absurd hw4' hw4
    · exact absurd hw5' hw5
  have h50 : H.Adj v5 v0 := hw_v0 ▸ h5w
  let f : Fin 6 → V := ![v0, v1, v2, v3, v4, v5]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hn]⟩
  let eqv : Fin 6 ≃ V := Equiv.ofBijective f hbij
  have hadj : ∀ i j : Fin 6, H.Adj (eqv i) (eqv j) ↔ cycleGraph6.Adj i j := by
    intro i j
    constructor
    · intro h
      have h_all : ∀ a : Fin 6, H.neighborFinset (eqv a) =
          {eqv ⟨(a.val + 5) % 6, Nat.mod_lt _ (by omega)⟩,
           eqv ⟨(a.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} := by
        intro a
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [H.mem_neighborFinset]; fin_cases a <;> simp [eqv, f]
            · exact h50.symm
            · exact h01.symm
            · exact h12.symm
            · exact h23.symm
            · exact h34.symm
            · exact h45.symm
          · rw [H.mem_neighborFinset]; fin_cases a <;> simp [eqv, f]
            · exact h01
            · exact h12
            · exact h23
            · exact h34
            · exact h45
            · exact h50
        · rw [H.card_neighborFinset_eq_degree, hreg (eqv a), Finset.card_pair]
          intro heq
          have := eqv.injective heq
          fin_cases a <;> simp at this
      have hj_mem : eqv j ∈ H.neighborFinset (eqv i) := (H.mem_neighborFinset _ _).mpr h
      rw [h_all i] at hj_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
      rcases hj_mem with hjl | hjr
      · have heq := eqv.injective hjl
        fin_cases i <;> fin_cases j <;> simp at heq <;> decide
      · have heq := eqv.injective hjr
        fin_cases i <;> fin_cases j <;> simp at heq <;> decide
    · intro h
      fin_cases i <;> fin_cases j <;> simp [cycleGraph6] at h
      all_goals simp [eqv, f]
      · exact h01
      · exact h50.symm
      · exact h01.symm
      · exact h12
      · exact h12.symm
      · exact h23
      · exact h23.symm
      · exact h34
      · exact h34.symm
      · exact h45
      · exact h50
      · exact h45.symm
  exact ⟨(RelIso.mk eqv.symm (fun {a b} => by
    have := hadj (eqv.symm a) (eqv.symm b)
    simpa using this.symm))⟩

end TwoRegularCycles


section SixVertices

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
lemma diam_le_card_sub_one (hconn : G.Connected) (hn : 1 ≤ Fintype.card V) :
    diam G ≤ Fintype.card V - 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := @exists_dist_eq_diam V _ G hne
  obtain ⟨f, _, _, hinj, _⟩ := shortest_path_vertices hconn a b
  have hle : Fintype.card (Fin (G.dist a b + 1)) ≤ Fintype.card V :=
    Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, hab] at hle
  omega

lemma dist_path_le_abs {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ}
    (f : Fin (d + 1) → V) (hadj : ∀ i j : Fin (d + 1), i.val + 1 = j.val → G.Adj (f i) (f j)) :
    ∀ k : ℕ, ∀ i j : Fin (d + 1), (i.val - j.val) + (j.val - i.val) = k → G.dist (f i) (f j) ≤ k := by
  intro k
  induction k with
  | zero =>
    intro i j hk
    have : i = j := Fin.ext (by omega)
    subst this; simp
  | succ k ih =>
    intro i j hk
    by_cases hlt : i.val < j.val
    · let j' : Fin (d + 1) := ⟨j.val - 1, by omega⟩
      have h1 : G.Adj (f j') (f j) := hadj j' j (by simp [j']; omega)
      have h2 : (i.val - j'.val) + (j'.val - i.val) = k := by simp [j']; omega
      have h3 := ih i j' h2
      have htri : G.dist (f i) (f j) ≤ G.dist (f i) (f j') + G.dist (f j') (f j) :=
        hconn.dist_triangle
      rw [G.dist_eq_one_iff_adj.mpr h1] at htri
      omega
    · have hgt : j.val < i.val := by omega
      let i' : Fin (d + 1) := ⟨i.val - 1, by omega⟩
      have h1 : G.Adj (f i') (f i) := hadj i' i (by simp [i']; omega)
      have h2 : (i'.val - j.val) + (j.val - i'.val) = k := by simp [i']; omega
      have h3 := ih i' j h2
      have htri : G.dist (f i) (f j) ≤ G.dist (f i) (f i') + G.dist (f i') (f j) :=
        hconn.dist_triangle
      rw [G.dist_eq_one_iff_adj.mpr h1.symm] at htri
      omega

/-- Section 2: Connected graphs on 6 vertices with `R(G) ≥ 8/25` are well-totally-dominated. -/
theorem wellTotallyDominated_of_card_eq_six (hconn : G.Connected) (hn : Fintype.card V = 6)
    (hR : 8 * 6 * maxDistSum G ≤ 25 * ∑ v : V, eccentricity G v) :
    WellTotallyDominated G := by
  have hd_pos : 1 ≤ diam G := diam_pos hconn (by omega)
  have hd_le5 : diam G ≤ 5 := by
    have := diam_le_card_sub_one hconn (by omega)
    omega
  have hd_ne5 : diam G ≠ 5 := by
    intro hd5
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, b, hab⟩ := @exists_dist_eq_diam V _ G hne
    rw [hd5] at hab
    obtain ⟨f, ha, _, hinj, hda, _, hadj⟩ := shortest_path_vertices hconn a b
    have hbij : Function.Bijective (fun i : Fin 6 => f ⟨i.val, by rw [hab]; exact i.isLt⟩) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hn]⟩
      intro i j hij
      have := hinj hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let g : Fin 6 → V := fun i => f ⟨i.val, by rw [hab]; exact i.isLt⟩
    have hecc_le : ∀ i : Fin 6, eccentricity G (g i) ≤ max i.val (5 - i.val) := by
      intro i
      unfold eccentricity
      refine Finset.sup_le (fun w _ => ?_)
      obtain ⟨j, rfl⟩ := hbij.2 w
      have hdist := dist_path_le_abs hconn g (fun x y hxy => (hadj _ _).mpr (Or.inl hxy))
        ((i.val - j.val) + (j.val - i.val)) i j rfl
      have hmax : (i.val - j.val) + (j.val - i.val) ≤ max i.val (5 - i.val) := by omega
      exact hdist.trans hmax
    have hsum_ecc : ∑ v : V, eccentricity G v ≤ 24 := by
      rw [← Fintype.sum_bijective g hbij _ _ (fun _ => rfl)]
      calc ∑ i : Fin 6, eccentricity G (g i)
          ≤ ∑ i : Fin 6, max i.val (5 - i.val) := Finset.sum_le_sum (fun i _ => hecc_le i)
        _ = 24 := by decide
    have hT_ge15 : 15 ≤ maxDistSum G := by
      have hsum_a : distSum G a = 15 := by
        unfold distSum
        rw [← Fintype.sum_bijective g hbij _ _ (fun _ => rfl)]
        have : ∀ i : Fin 6, G.dist a (g i) = i.val := fun i => hda ⟨i.val, by rw [hab]; exact i.isLt⟩
        simp_rw [this]
        decide
      exact hsum_a ▸ distSum_le_maxDistSum a
    omega
  have hd_le4 : diam G ≤ 4 := by omega
  have hT_ge : 3 * diam G ≤ maxDistSum G := by
    have := card_mul_diam_le_two_mul_maxDistSum hconn (by omega)
    rw [hn] at this; omega
  have hT_le : maxDistSum G ≤ 3 * diam G := by
    have hsum := sum_ecc_le_card_mul_diam (G := G)
    rw [hn] at hsum
    omega
  have hT_eq : maxDistSum G = 3 * diam G := le_antisymm hT_le hT_ge
  have hecc_eq : ∀ v : V, eccentricity G v = diam G := by
    intro v
    by_contra hne
    have hlt : eccentricity G v ≤ diam G - 1 := by
      have := eccentricity_le_diam (G := G) v
      omega
    have hsum : ∑ w : V, eccentricity G w ≤ 6 * diam G - 1 := by
      have hsplit : ∑ w : V, eccentricity G w =
          eccentricity G v + ∑ w ∈ Finset.univ.erase v, eccentricity G w := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
      have hrest : ∑ w ∈ Finset.univ.erase v, eccentricity G w ≤ 5 * diam G := by
        calc ∑ w ∈ Finset.univ.erase v, eccentricity G w
            ≤ ∑ _w ∈ Finset.univ.erase v, diam G := Finset.sum_le_sum (fun w _ => eccentricity_le_diam w)
          _ = (Finset.univ.erase v).card * diam G := by simp [Finset.sum_const, smul_eq_mul]
          _ = 5 * diam G := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
      omega
    omega
  -- Split on D ∈ {1, 2, 3, 4}
  have hd_cases : diam G = 1 ∨ diam G = 2 ∨ diam G = 3 ∨ diam G = 4 := by omega
  rcases hd_cases with hd1 | hd2 | hd3 | hd4
  · exact wellTotallyDominated_of_diam_eq_one hconn (by omega) hd1
  · -- D = 2: T = 6, so deg(v) ≥ 4 for all v, complement has max degree ≤ 1
    classical
    have hT6 : maxDistSum G = 6 := by rw [hT_eq, hd2]
    have hdeg4 : ∀ v : V, 4 ≤ G.degree v := by
      intro v
      have h := distSum_add_degree_of_diam_eq_two hconn hd2 v
      rw [hn] at h
      have hle := distSum_le_maxDistSum (G := G) v
      omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := ‹Nonempty V›
    refine wellTotallyDominated_of_complement_matching (v := v) ?_
    intro x hxv y₁ y₂ _ _ hy₁x hy₂x hna₁ hna₂
    by_contra hy₁₂
    have hsub : G.neighborFinset x ⊆ ((Finset.univ.erase x).erase y₁).erase y₂ := by
      intro z hz
      have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hz
      have hzx : z ≠ x := (G.ne_of_adj hadj).symm
      have hzy₁ : z ≠ y₁ := fun h => hna₁ (h ▸ hadj)
      have hzy₂ : z ≠ y₂ := fun h => hna₂ (h ▸ hadj)
      simp [hzx, hzy₁, hzy₂]
    have hle := Finset.card_le_card hsub
    have hcard : (((Finset.univ.erase x).erase y₁).erase y₂).card = 3 := by
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, hn]
      · simp [hy₁x]
      · simp [hy₂x, Ne.symm hy₁₂]
    rw [G.card_neighborFinset_eq_degree] at hle
    have := hdeg4 x
    omega
  · -- D = 3: T = 9, all eccentricities 3, so G is 2-regular and hence isomorphic to C_6
    classical
    have hT9 : maxDistSum G = 9 := by rw [hT_eq, hd3]
    have hdeg_ge2 : ∀ v : V, 2 ≤ G.degree v := by
      intro v
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨w, hw⟩ := exists_dist_eq_eccentricity (G := G) v
      rw [hecc_eq v, hd3] at hw
      have hw_ne : w ≠ v := by intro h; subst h; simp at hw
      have hw_nadj : ¬ G.Adj v w := by intro h; rw [← G.dist_eq_one_iff_adj] at h; omega
      have hval : ∀ u : V, (if u = v then 0 else if G.Adj v u then 1 else if u = w then 3 else 2) ≤ G.dist v u := by
        intro u
        split_ifs with h1 h2 h3
        · omega
        · rw [G.dist_eq_one_iff_adj.mpr h2]
        · subst h3; rw [hw]
        · exact hconn.one_lt_dist_of_ne_of_not_adj (Ne.symm h1) h2
      have hsum_ge : ∑ u : V, (if u = v then 0 else if G.Adj v u then 1 else if u = w then 3 else 2) ≤ distSum G v :=
        Finset.sum_le_sum (fun u _ => hval u)
      have hsum_le : distSum G v ≤ 9 := hT9 ▸ distSum_le_maxDistSum v
      have hsplit : ∑ u : V, (if u = v then 0 else if G.Adj v u then 1 else if u = w then 3 else 2) +
          G.degree v = 11 := by
        have hdeg : G.degree v = ∑ u : V, if G.Adj v u then 1 else 0 := by
          rw [← G.card_neighborFinset_eq_degree, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext u; simp [G.mem_neighborFinset]
        rw [hdeg, ← Finset.sum_add_distrib]
        have hpt : ∀ u : V, (if u = v then 0 else if G.Adj v u then 1 else if u = w then 3 else 2) +
            (if G.Adj v u then 1 else 0) = if u = v then 0 else if u = w then 3 else 2 := by
          intro u
          by_cases h1 : u = v <;> by_cases h2 : G.Adj v u <;> by_cases h3 : u = w
          · subst h1; exact absurd h2 (G.loopless.irrefl _)
          · subst h1; exact absurd h2 (G.loopless.irrefl _)
          · simp [h1]
          · simp [h1]
          · subst h3; exact absurd h2 hw_nadj
          · simp [h1, h2, h3]
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
        simp_rw [hpt]
        have h1 : (∑ u : V, if u = v then 0 else if u = w then 3 else 2) =
            3 + ∑ u ∈ (Finset.univ.erase v).erase w, 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), if_pos rfl, zero_add]
          have hw_er : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ w⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase v) _ hw_er, if_neg hw_ne, if_pos rfl]
          congr 1
          refine Finset.sum_congr rfl (fun u hu => ?_)
          have huw : u ≠ w := (Finset.mem_erase.mp hu).1
          have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          rw [if_neg huv, if_neg huw]
        rw [h1, Finset.sum_const, smul_eq_mul]
        have hcard : ((Finset.univ.erase v).erase w).card = 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ w⟩),
              Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
        rw [hcard]
      omega
    have hreg : ∀ v : V, G.degree v = 2 := by
      intro v
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨w, hw⟩ := exists_dist_eq_eccentricity (G := G) v
      rw [hecc_eq v, hd3] at hw
      have hw_ne : w ≠ v := by intro h; subst h; simp at hw
      have hdisj : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
        rw [Finset.disjoint_left]
        intro z hzv hzw
        have h1 : G.Adj v z := (G.mem_neighborFinset v z).mp hzv
        have h2 : G.Adj z w := ((G.mem_neighborFinset w z).mp hzw).symm
        have htri : G.dist v w ≤ G.dist v z + G.dist z w := hconn.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr h1, G.dist_eq_one_iff_adj.mpr h2] at htri
        omega
      have hsub : G.neighborFinset v ∪ G.neighborFinset w ⊆ (Finset.univ.erase v).erase w := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzv | hzw
        · have hadj : G.Adj v z := (G.mem_neighborFinset v z).mp hzv
          have hzx : z ≠ v := (G.ne_of_adj hadj).symm
          have hzw' : z ≠ w := by
            intro h; subst h; rw [← G.dist_eq_one_iff_adj] at hadj; omega
          simp [hzx, hzw']
        · have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hzw
          have hzw' : z ≠ w := (G.ne_of_adj hadj).symm
          have hzv' : z ≠ v := by
            intro h; subst h; rw [← G.dist_eq_one_iff_adj, G.dist_comm] at hadj; omega
          simp [hzv', hzw']
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree,
          G.card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ w⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn] at hle
      have := hdeg_ge2 v
      have := hdeg_ge2 w
      omega
    obtain ⟨e⟩ := two_regular_connected_card_six_iso_cycle6 G hconn hn hreg
    exact wellTotallyDominated_of_iso e cycleGraph6_wellTotallyDominated
  · -- D = 4: contradiction
    exfalso
    have hT12 : maxDistSum G = 12 := by rw [hT_eq, hd4]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := G)
    rw [hd4] at hab
    have hsum_ab : ∀ v : V, G.dist a v + G.dist b v = 4 := by
      have hge : ∀ v : V, 4 ≤ G.dist a v + G.dist b v := by
        intro v
        have htri : G.dist a b ≤ G.dist a v + G.dist v b := hconn.dist_triangle
        rw [hab, G.dist_comm (u := v) (v := b)] at htri
        exact htri
      have htot : ∑ v : V, (G.dist a v + G.dist b v) ≤ 24 := by
        rw [Finset.sum_add_distrib]
        have ha : distSum G a ≤ 12 := hT12 ▸ distSum_le_maxDistSum a
        have hb : distSum G b ≤ 12 := hT12 ▸ distSum_le_maxDistSum b
        exact add_le_add ha hb
      intro v
      by_contra hne
      have hgt : 5 ≤ G.dist a v + G.dist b v := by have := hge v; omega
      have hsplit : ∑ w : V, (G.dist a w + G.dist b w) =
          (G.dist a v + G.dist b v) + ∑ w ∈ Finset.univ.erase v, (G.dist a w + G.dist b w) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
      have hrest : 20 ≤ ∑ w ∈ Finset.univ.erase v, (G.dist a w + G.dist b w) := by
        calc 20 = (Finset.univ.erase v).card * 4 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
          _ = ∑ _w ∈ Finset.univ.erase v, 4 := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ w ∈ Finset.univ.erase v, (G.dist a w + G.dist b w) :=
              Finset.sum_le_sum (fun w _ => hge w)
      omega
    obtain ⟨f, ha, hb, hinj, hda, hdb, hadj⟩ := shortest_path_vertices hconn a b
    let g : Fin 5 → V := fun i => f ⟨i.val, by rw [hab]; exact i.isLt⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have := hinj hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have himg_card : (Finset.univ.image g).card = 5 := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hy_ex : ∃ y : V, y ∉ Finset.univ.image g := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card (fun w _ => hall w : Finset.univ ⊆ Finset.univ.image g)
      rw [Finset.card_univ, hn, himg_card] at hle
      omega
    obtain ⟨y, hy_not⟩ := hy_ex
    let x : V := g 2
    obtain ⟨z, hz⟩ := exists_dist_eq_eccentricity (G := G) x
    rw [hecc_eq x, hd4] at hz
    have hdx_le2 : ∀ i : Fin 5, G.dist x (g i) ≤ 2 := by
      intro i
      have hdist := dist_path_le_abs hconn g (fun u v huv => (hadj _ _).mpr (Or.inl huv))
        (((2 : Fin 5).val - i.val) + (i.val - (2 : Fin 5).val)) 2 i rfl
      have hle2 : ((2 : Fin 5).val - i.val) + (i.val - (2 : Fin 5).val) ≤ 2 := by
        fin_cases i <;> decide
      exact hdist.trans hle2
    have hzy : z = y := by
      by_contra hne
      have hz_mem : z ∈ Finset.univ.image g := by
        by_contra hz_not
        have hsub : insert y (Finset.univ.image g) ⊆ Finset.univ := Finset.subset_univ _
        -- Wait: z and y are both outside image g, so card ≥ 7
        have hsub2 : insert z (insert y (Finset.univ.image g)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy_not, himg_card,
            Finset.card_univ, hn] at hle
        · omega
        · simp [hne, hz_not]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_mem
      have := hdx_le2 i
      omega
    rw [hzy] at hz
    have hxa : G.dist x a = 2 := by
      rw [G.dist_comm]
      exact hda ⟨2, by rw [hab]; omega⟩
    have hxb : G.dist x b = 2 := by
      have h := hdb ⟨2, by rw [hab]; omega⟩
      change G.dist x b = G.dist a b - 2 at h
      rw [hab] at h; exact h
    have hday_ge2 : 2 ≤ G.dist a y := by
      by_contra hlt
      have htri : G.dist x y ≤ G.dist x a + G.dist a y := hconn.dist_triangle
      omega
    have hdby_ge2 : 2 ≤ G.dist b y := by
      by_contra hlt
      have htri : G.dist x y ≤ G.dist x b + G.dist b y := hconn.dist_triangle
      omega
    have hday : G.dist a y = 2 := by have := hsum_ab y; omega
    obtain ⟨p, hp0, hp2, _, hpda, _, hpadj⟩ := shortest_path_vertices hconn a y
    let w : V := p ⟨1, by rw [hday]; omega⟩
    have hdw1 : G.dist a w = 1 := hpda ⟨1, by rw [hday]; omega⟩
    have hwy : G.Adj w y := by
      have h := (hpadj ⟨1, by rw [hday]; omega⟩ ⟨G.dist a y, Nat.lt_succ_self _⟩).mpr (Or.inl (by simp [hday]))
      rwa [hp2] at h
    have hw_ne_y : w ≠ y := G.ne_of_adj hwy
    have hw_mem : w ∈ Finset.univ.image g := by
      by_contra hw_not
      have hsub : insert w (insert y (Finset.univ.image g)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy_not, himg_card,
          Finset.card_univ, hn] at hle
      · omega
      · simp [hw_ne_y, hw_not]
    obtain ⟨i, _, hiw⟩ := Finset.mem_image.mp hw_mem
    have hdi : i.val = 1 := by
      have h1 := hda ⟨i.val, by rw [hab]; exact i.isLt⟩
      change G.dist a (g i) = i.val at h1
      rw [hiw, hdw1] at h1
      exact h1.symm
    have hi1 : i = 1 := Fin.ext hdi
    have hxw : G.Adj x w := by
      rw [← hiw, hi1]
      exact (hadj ⟨2, by rw [hab]; omega⟩ ⟨1, by rw [hab]; omega⟩).mpr (Or.inr rfl)
    have hxy_le2 : G.dist x y ≤ 2 := by
      have htri : G.dist x y ≤ G.dist x w + G.dist w y := hconn.dist_triangle
      rw [G.dist_eq_one_iff_adj.mpr hxw, G.dist_eq_one_iff_adj.mpr hwy] at htri
      exact htri
    omega

end SixVertices


section FiveVertices

lemma two_regular_connected_card_five_iso_cycle5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    (hn : Fintype.card V = 5) (hreg : ∀ v : V, H.degree v = 2) :
    Nonempty (H ≃g cycleGraph5) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hv0_ne : (H.neighborFinset v0).Nonempty :=
    Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree, hreg v0]; omega)
  obtain ⟨v1, hv1_mem⟩ := hv0_ne
  have h01 : H.Adj v0 v1 := (H.mem_neighborFinset v0 v1).mp hv1_mem
  have hv01 : v0 ≠ v1 := H.ne_of_adj h01
  have hdeg1_er : ((H.neighborFinset v1).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v1 v0).mpr h01.symm),
        H.card_neighborFinset_eq_degree, hreg v1]
  obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hdeg1_er
  have hv2_mem : v2 ∈ (H.neighborFinset v1).erase v0 := by rw [hv2_eq]; simp
  have hv20 : v2 ≠ v0 := (Finset.mem_erase.mp hv2_mem).1
  have h12 : H.Adj v1 v2 := (H.mem_neighborFinset v1 v2).mp (Finset.mem_erase.mp hv2_mem).2
  have hv12 : v1 ≠ v2 := H.ne_of_adj h12
  have hdeg2_er : ((H.neighborFinset v2).erase v1).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v2 v1).mpr h12.symm),
        H.card_neighborFinset_eq_degree, hreg v2]
  obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hdeg2_er
  have hv3_mem : v3 ∈ (H.neighborFinset v2).erase v1 := by rw [hv3_eq]; simp
  have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp hv3_mem).1
  have h23 : H.Adj v2 v3 := (H.mem_neighborFinset v2 v3).mp (Finset.mem_erase.mp hv3_mem).2
  have hv23 : v2 ≠ v3 := H.ne_of_adj h23
  have hv30 : v3 ≠ v0 := by
    intro h
    let A : Finset V := {v0, v1, v2}
    have hAcard : A.card ≤ 3 := by
      have c1 : A.card ≤ ({v1, v2} : Finset V).card + 1 := Finset.card_insert_le v0 {v1, v2}
      have c2 : ({v1, v2} : Finset V).card ≤ 2 := Finset.card_insert_le v1 {v2}
      omega
    have hAnu : A ≠ Finset.univ := fun heq => by
      have := congrArg Finset.card heq; rw [Finset.card_univ, hn] at this; omega
    obtain ⟨x, hxA, y, hyA, hxy⟩ := connected_exists_crossing H hconn A ⟨v0, by simp [A]⟩ hAnu
    have h20 : H.Adj v2 v0 := h ▸ h23
    have hx_sub : H.neighborFinset x ⊆ A := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl
      · have hsub : {v1, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01
          · exact (H.mem_neighborFinset _ _).mpr h20.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv12])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01.symm
          · exact (H.mem_neighborFinset _ _).mpr h12
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv20.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v1} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h20
          · exact (H.mem_neighborFinset _ _).mpr h12.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv01])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
    exact hyA (hx_sub ((H.mem_neighborFinset x y).mpr hxy))
  have hdeg3_er : ((H.neighborFinset v3).erase v2).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v3 v2).mpr h23.symm),
        H.card_neighborFinset_eq_degree, hreg v3]
  obtain ⟨v4, hv4_eq⟩ := Finset.card_eq_one.mp hdeg3_er
  have hv4_mem : v4 ∈ (H.neighborFinset v3).erase v2 := by rw [hv4_eq]; simp
  have hv42 : v4 ≠ v2 := (Finset.mem_erase.mp hv4_mem).1
  have h34 : H.Adj v3 v4 := (H.mem_neighborFinset v3 v4).mp (Finset.mem_erase.mp hv4_mem).2
  have hv34 : v3 ≠ v4 := H.ne_of_adj h34
  have hv41 : v4 ≠ v1 := by
    intro h
    have h31 : H.Adj v3 v1 := h ▸ h34
    have hsub : {v0, v2, v3} ⊆ H.neighborFinset v1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (H.mem_neighborFinset _ _).mpr h01.symm
      · exact (H.mem_neighborFinset _ _).mpr h12
      · exact (H.mem_neighborFinset _ _).mpr h31.symm
    have hle := Finset.card_le_card hsub
    rw [H.card_neighborFinset_eq_degree, hreg v1, Finset.card_insert_of_notMem,
        Finset.card_pair hv23] at hle
    · omega
    · simp [hv20.symm, hv30.symm]
  have hv40 : v4 ≠ v0 := by
    intro h
    let A : Finset V := {v0, v1, v2, v3}
    have hAcard : A.card ≤ 4 := by
      have c1 : A.card ≤ ({v1, v2, v3} : Finset V).card + 1 := Finset.card_insert_le v0 {v1, v2, v3}
      have c2 : ({v1, v2, v3} : Finset V).card ≤ ({v2, v3} : Finset V).card + 1 := Finset.card_insert_le v1 {v2, v3}
      have c3 : ({v2, v3} : Finset V).card ≤ 2 := Finset.card_insert_le v2 {v3}
      omega
    have hAnu : A ≠ Finset.univ := fun heq => by
      have := congrArg Finset.card heq; rw [Finset.card_univ, hn] at this; omega
    obtain ⟨x, hxA, y, hyA, hxy⟩ := connected_exists_crossing H hconn A ⟨v0, by simp [A]⟩ hAnu
    have h30 : H.Adj v3 v0 := h ▸ h34
    have hx_sub : H.neighborFinset x ⊆ A := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl | rfl
      · have hsub : {v1, v3} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01
          · exact (H.mem_neighborFinset _ _).mpr h30.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv31.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h01.symm
          · exact (H.mem_neighborFinset _ _).mpr h12
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv20.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v1, v3} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h12.symm
          · exact (H.mem_neighborFinset _ _).mpr h23
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv31.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
      · have hsub : {v0, v2} ⊆ H.neighborFinset x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (H.mem_neighborFinset _ _).mpr h30
          · exact (H.mem_neighborFinset _ _).mpr h23.symm
        have heq := Finset.eq_of_subset_of_card_le hsub (by
          rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_pair hv20.symm])
        rw [← heq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [A]
    exact hyA (hx_sub ((H.mem_neighborFinset x y).mpr hxy))
  have hdeg4_er : ((H.neighborFinset v4).erase v3).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset v4 v3).mpr h34.symm),
        H.card_neighborFinset_eq_degree, hreg v4]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdeg4_er
  have hw_mem : w ∈ (H.neighborFinset v4).erase v3 := by rw [hw_eq]; simp
  have hw3 : w ≠ v3 := (Finset.mem_erase.mp hw_mem).1
  have h4w : H.Adj v4 w := (H.mem_neighborFinset v4 w).mp (Finset.mem_erase.mp hw_mem).2
  have hw4 : w ≠ v4 := (H.ne_of_adj h4w).symm
  have huniv : Finset.univ = ({v0, v1, v2, v3, v4} : Finset V) := by
    refine (Finset.eq_univ_of_card {v0, v1, v2, v3, v4} ?_).symm
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hv34, hn]
    all_goals simp [hv01, hv20.symm, hv30.symm, hv40.symm,
                    hv12, hv31.symm, hv41.symm, hv23, hv42.symm]
  have hw_v0 : w = v0 := by
    have hmem : w ∈ ({v0, v1, v2, v3, v4} : Finset V) := by rw [← huniv]; exact Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hw0 | hw1 | hw2 | hw3' | hw4'
    · exact hw0
    · exfalso
      have h41 : H.Adj v4 v1 := hw1 ▸ h4w
      have hsub : {v0, v2, v4} ⊆ H.neighborFinset v1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (H.mem_neighborFinset _ _).mpr h01.symm
        · exact (H.mem_neighborFinset _ _).mpr h12
        · exact (H.mem_neighborFinset _ _).mpr h41.symm
      have hle := Finset.card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, hreg v1, Finset.card_insert_of_notMem,
          Finset.card_pair hv42.symm] at hle
      · omega
      · simp [hv20.symm, hv40.symm]
    · exfalso
      have h42 : H.Adj v4 v2 := hw2 ▸ h4w
      have hsub : {v1, v3, v4} ⊆ H.neighborFinset v2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (H.mem_neighborFinset _ _).mpr h12.symm
        · exact (H.mem_neighborFinset _ _).mpr h23
        · exact (H.mem_neighborFinset _ _).mpr h42.symm
      have hle := Finset.card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, hreg v2, Finset.card_insert_of_notMem,
          Finset.card_pair hv34] at hle
      · omega
      · simp [hv31.symm, hv41.symm]
    · exact absurd hw3' hw3
    · exact absurd hw4' hw4
  have h40 : H.Adj v4 v0 := hw_v0 ▸ h4w
  let f : Fin 5 → V := ![v0, v1, v2, v3, v4]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hn]⟩
  let eqv : Fin 5 ≃ V := Equiv.ofBijective f hbij
  have hadj : ∀ i j : Fin 5, H.Adj (eqv i) (eqv j) ↔ cycleGraph5.Adj i j := by
    intro i j
    constructor
    · intro h
      have h_all : ∀ a : Fin 5, H.neighborFinset (eqv a) =
          {eqv ⟨(a.val + 4) % 5, Nat.mod_lt _ (by omega)⟩,
           eqv ⟨(a.val + 1) % 5, Nat.mod_lt _ (by omega)⟩} := by
        intro a
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [H.mem_neighborFinset]; fin_cases a <;> simp [eqv, f]
            · exact h40.symm
            · exact h01.symm
            · exact h12.symm
            · exact h23.symm
            · exact h34.symm
          · rw [H.mem_neighborFinset]; fin_cases a <;> simp [eqv, f]
            · exact h01
            · exact h12
            · exact h23
            · exact h34
            · exact h40
        · rw [H.card_neighborFinset_eq_degree, hreg (eqv a), Finset.card_pair]
          intro heq
          have := eqv.injective heq
          fin_cases a <;> simp at this
      have hj_mem : eqv j ∈ H.neighborFinset (eqv i) := (H.mem_neighborFinset _ _).mpr h
      rw [h_all i] at hj_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
      rcases hj_mem with hjl | hjr
      · have heq := eqv.injective hjl
        fin_cases i <;> fin_cases j <;> simp at heq <;> decide
      · have heq := eqv.injective hjr
        fin_cases i <;> fin_cases j <;> simp at heq <;> decide
    · intro h
      fin_cases i <;> fin_cases j <;> simp [cycleGraph5] at h
      all_goals simp [eqv, f]
      · exact h01
      · exact h40.symm
      · exact h01.symm
      · exact h12
      · exact h12.symm
      · exact h23
      · exact h23.symm
      · exact h34
      · exact h40
      · exact h34.symm
  exact ⟨(RelIso.mk eqv.symm (fun {a b} => by
    have := hadj (eqv.symm a) (eqv.symm b)
    simpa using this.symm))⟩

lemma complement_cycleGraph5_iso_cycleGraph5 : Nonempty (cycleGraph5ᶜ ≃g cycleGraph5) := by
  let f : Fin 5 → Fin 5 := fun i => ⟨(2 * i.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  let eqv : Fin 5 ≃ Fin 5 := Equiv.ofBijective f hbij
  refine ⟨RelIso.mk eqv (fun {i j} => ?_)⟩
  change cycleGraph5.Adj (f i) (f j) ↔ cycleGraph5ᶜ.Adj i j
  revert i j; decide

/-- Section 3: Connected graphs on 5 vertices with `R(G) ≥ 8/25` are either
well-totally-dominated or isomorphic to `P_5`. -/
theorem wellTotallyDominated_or_iso_path5_of_card_eq_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : Fintype.card V = 5)
    (hR : 8 * 5 * maxDistSum G ≤ 25 * ∑ v : V, eccentricity G v) :
    WellTotallyDominated G ∨ IsIsoToPath5 G := by
  have hd_pos : 1 ≤ diam G := diam_pos hconn (by omega)
  have hd_le4 : diam G ≤ 4 := by
    have := diam_le_card_sub_one hconn (by omega)
    omega
  have hR' : 8 * maxDistSum G ≤ 5 * ∑ v : V, eccentricity G v := by omega
  have hd_cases : diam G = 1 ∨ diam G = 2 ∨ diam G = 3 ∨ diam G = 4 := by omega
  rcases hd_cases with hd1 | hd2 | hd3 | hd4
  · exact Or.inl (wellTotallyDominated_of_diam_eq_one hconn (by omega) hd1)
  · -- D = 2
    classical
    have hT_le6 : maxDistSum G ≤ 6 := by
      by_contra hgt
      have h7 : 7 ≤ maxDistSum G := by omega
      have hsum : ∑ v : V, eccentricity G v ≤ 10 := by
        calc ∑ v : V, eccentricity G v ≤ Fintype.card V * diam G := sum_ecc_le_card_mul_diam
          _ = 10 := by rw [hn, hd2]
      omega
    by_cases hT5 : maxDistSum G ≤ 5
    · left
      have hdeg3 : ∀ v : V, 3 ≤ G.degree v := by
        intro v
        have h := distSum_add_degree_of_diam_eq_two hconn hd2 v
        rw [hn] at h
        have := distSum_le_maxDistSum (G := G) v
        omega
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := ‹Nonempty V›
      refine wellTotallyDominated_of_complement_matching (v := v) ?_
      intro x _ y₁ y₂ _ _ hy₁x hy₂x hna₁ hna₂
      by_contra hy₁₂
      have hsub : G.neighborFinset x ⊆ ((Finset.univ.erase x).erase y₁).erase y₂ := by
        intro z hz
        have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hz
        have hzx : z ≠ x := (G.ne_of_adj hadj).symm
        have hzy₁ : z ≠ y₁ := fun h => hna₁ (h ▸ hadj)
        have hzy₂ : z ≠ y₂ := fun h => hna₂ (h ▸ hadj)
        simp [hzx, hzy₁, hzy₂]
      have hle := Finset.card_le_card hsub
      have hcard : (((Finset.univ.erase x).erase y₁).erase y₂).card = 2 := by
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, hn]
        · simp [hy₁x]
        · simp [hy₂x, Ne.symm hy₁₂]
      rw [G.card_neighborFinset_eq_degree] at hle
      have := hdeg3 x
      omega
    · -- T = 6
      left
      have hT6 : maxDistSum G = 6 := by omega
      have hecc2 : ∀ v : V, eccentricity G v = 2 := by
        intro v
        by_contra hne
        have hle1 : eccentricity G v ≤ 1 := by
          have := eccentricity_le_diam (G := G) v
          omega
        have hsum : ∑ w : V, eccentricity G w ≤ 9 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
          have hrest : ∑ w ∈ Finset.univ.erase v, eccentricity G w ≤ 8 := by
            calc ∑ w ∈ Finset.univ.erase v, eccentricity G w
                ≤ ∑ _w ∈ Finset.univ.erase v, 2 := Finset.sum_le_sum (fun w _ => by
                    have := eccentricity_le_diam (G := G) w; omega)
              _ = (Finset.univ.erase v).card * 2 := by simp [Finset.sum_const, smul_eq_mul]
              _ = 8 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
          omega
        omega
      have hdeg_bounds : ∀ v : V, 2 ≤ G.degree v ∧ G.degree v ≤ 3 := by
        intro v
        have h := distSum_add_degree_of_diam_eq_two hconn hd2 v
        rw [hn] at h
        have h1 : distSum G v ≤ 6 := hT6 ▸ distSum_le_maxDistSum v
        have h2 : G.degree v ≤ 3 := by
          by_contra hgt
          have h4 : G.degree v = 4 := by
            have := G.degree_lt_card_verts v
            omega
          have hsub : Finset.univ.erase v ⊆ G.neighborFinset v := by
            refine Finset.eq_of_subset_of_card_le (fun z hz => by
              have hadj := (G.mem_neighborFinset v z).mp hz
              simp [(G.ne_of_adj hadj).symm]) ?_ |>.ge
            rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
                Finset.card_univ, hn, h4]
          have hecc1 : eccentricity G v ≤ 1 := by
            unfold eccentricity
            refine Finset.sup_le (fun w _ => ?_)
            by_cases hw : w = v
            · subst hw; simp
            · have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp (hsub (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩))
              rw [G.dist_eq_one_iff_adj.mpr hadj]
          have := hecc2 v
          omega
        omega
      let H : SimpleGraph V := Gᶜ
      have hdegH : ∀ v : V, H.degree v + G.degree v = 4 := by
        intro v
        have hunion : H.neighborFinset v ∪ G.neighborFinset v = Finset.univ.erase v := by
          ext w
          simp only [Finset.mem_union, H.mem_neighborFinset, G.mem_neighborFinset, Finset.mem_erase,
            Finset.mem_univ, and_true]
          by_cases h : G.Adj v w
          · simp [h, (G.ne_of_adj h).symm]
          · simp [h, H, compl_adj, ne_comm]
        have hdisj : Disjoint (H.neighborFinset v) (G.neighborFinset v) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have h1 : H.Adj v w := (H.mem_neighborFinset v w).mp hw1
          have h2 : G.Adj v w := (G.mem_neighborFinset v w).mp hw2
          exact h1.2 h2
        have hc := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, H.card_neighborFinset_eq_degree,
            G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, hn] at hc
        exact hc
      have hdegH_12 : ∀ v : V, H.degree v = 1 ∨ H.degree v = 2 := by
        intro v; have := hdeg_bounds v; have := hdegH v; omega
      let D2 : Finset V := Finset.univ.filter (fun v => H.degree v = 2)
      by_cases hD5 : D2.card = 5
      · have hregH : ∀ v : V, H.degree v = 2 := by
          intro v
          have hD_univ : D2 = Finset.univ := Finset.eq_univ_of_card D2 (by rw [hD5, hn])
          have hv : v ∈ D2 := hD_univ ▸ Finset.mem_univ v
          exact (Finset.mem_filter.mp hv).2
        have hconnH : H.Connected := by
          have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          refine Connected.mk (fun u w => ?_)
          by_contra hnr
          let A : Finset V := Finset.univ.filter (fun z => H.Reachable u z)
          have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
          have hwA : w ∉ A := fun h => hnr (Finset.mem_filter.mp h).2
          have hA_sub : insert u (H.neighborFinset u) ⊆ A := by
            intro z hz
            simp only [Finset.mem_insert, H.mem_neighborFinset] at hz
            rcases hz with rfl | hadj
            · exact huA
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hadj.reachable⟩
          have hAc_sub : insert w (H.neighborFinset w) ⊆ Finset.univ \ A := by
            intro z hz
            simp only [Finset.mem_insert, H.mem_neighborFinset] at hz
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzA => ?_⟩
            have hrz := (Finset.mem_filter.mp hzA).2
            rcases hz with rfl | hadj
            · exact hnr hrz
            · exact hnr (hrz.trans hadj.symm.reachable)
          have hc1 : 3 ≤ A.card := by
            have := Finset.card_le_card hA_sub
            rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u |> fun _ => by simp [H.mem_neighborFinset]),
                H.card_neighborFinset_eq_degree, hregH u] at this
            exact this
          have hc2 : 3 ≤ (Finset.univ \ A).card := by
            have := Finset.card_le_card hAc_sub
            rw [Finset.card_insert_of_notMem (by simp [H.mem_neighborFinset]),
                H.card_neighborFinset_eq_degree, hregH w] at this
            exact this
          have hc_sum := Finset.card_sdiff_add_card_inter Finset.univ A
          have hinter : Finset.univ ∩ A = A := Finset.univ_inter A
          rw [hinter, Finset.card_univ, hn] at hc_sum
          omega
        obtain ⟨e1⟩ := two_regular_connected_card_five_iso_cycle5 H hconnH hn hregH
        obtain ⟨e2⟩ := complement_cycleGraph5_iso_cycleGraph5
        have eG : G ≃g Hᶜ :=
          RelIso.mk (Equiv.refl V) (fun {x y} => by
            simp only [Equiv.refl_apply, H, compl_adj]
            exact ⟨fun ⟨hne, hnot⟩ => not_not.mp (fun hng => hnot ⟨hne, hng⟩),
              fun h => ⟨G.ne_of_adj h, fun h2 => h2.2 h⟩⟩)
        have e1c : Hᶜ ≃g cycleGraph5ᶜ :=
          RelIso.mk e1.toEquiv (fun {x y} => by
            simp only [RelIso.coe_fn_toEquiv, compl_adj, e1.map_rel_iff, e1.injective.ne_iff])
        exact wellTotallyDominated_of_iso ((eG.trans e1c).trans e2) cycleGraph5_wellTotallyDominated
      · -- D2.card ≤ 4; parity forces D2.card = 1 or 3
        have hsum_even : Even (∑ v : V, H.degree v) := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges H]
          exact ⟨H.edgeFinset.card, by ring⟩
        have hsum_D2 : ∑ v : V, H.degree v = 5 + D2.card := by
          have hpt : ∀ v : V, H.degree v = 1 + if v ∈ D2 then 1 else 0 := by
            intro v
            rcases hdegH_12 v with h1 | h2
            · have hv : v ∉ D2 := by simp [D2, h1]
              simp [h1, hv]
            · have hv : v ∈ D2 := by simp [D2, h2]
              simp [h2, hv]
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hn, smul_eq_mul, mul_one]
          congr 1
          simp
        have hD_le4 : D2.card ≤ 4 := by
          have := Finset.card_le_univ D2
          rw [hn] at this
          omega
        have hD_odd : D2.card = 1 ∨ D2.card = 3 := by
          obtain ⟨k, hk⟩ := hsum_even
          omega
        have hex_v : ∃ v : V, ∀ x : V, x ≠ v → H.Adj x v ∨ H.degree x = 1 := by
          rcases hD_odd with h1 | h3
          · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
            refine ⟨v, fun x hxv => Or.inr ?_⟩
            have hxD : x ∉ D2 := by rw [hv_eq]; simp [hxv]
            have hne2 : H.degree x ≠ 2 := fun h => hxD (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
            rcases hdegH_12 x with h | h <;> omega
          · by_cases hstar : ∃ v ∈ D2, ∀ x ∈ D2, x ≠ v → H.Adj x v
            · obtain ⟨v, _, hv⟩ := hstar
              refine ⟨v, fun x hxv => ?_⟩
              by_cases hxD : x ∈ D2
              · exact Or.inl (hv x hxD hxv)
              · right
                have hne2 : H.degree x ≠ 2 := fun h => hxD (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
                rcases hdegH_12 x with h | h <;> omega
            · exfalso
              push Not at hstar
              -- Every v ∈ D2 has at most 1 neighbor in D2, hence at least 1 neighbor in univ \ D2.
              let E_cross := (D2 ×ˢ (Finset.univ \ D2)).filter (fun p : V × V => H.Adj p.1 p.2)
              have hge3 : 3 ≤ E_cross.card := by
                have hpt : ∀ v ∈ D2, 1 ≤ ((Finset.univ \ D2).filter (fun a => H.Adj v a)).card := by
                  intro v hvD
                  obtain ⟨x, hxD, hxv, hnadj⟩ := hstar v hvD
                  by_contra h0
                  have hempty : (Finset.univ \ D2).filter (fun a => H.Adj v a) = ∅ :=
                    Finset.card_eq_zero.mp (by omega)
                  have hsub : H.neighborFinset v ⊆ D2.erase v := by
                    intro a ha
                    have hadj : H.Adj v a := (H.mem_neighborFinset v a).mp ha
                    have hav : a ≠ v := (H.ne_of_adj hadj).symm
                    by_cases haD : a ∈ D2
                    · exact Finset.mem_erase.mpr ⟨hav, haD⟩
                    · exfalso
                      have hmem : a ∈ (Finset.univ \ D2).filter (fun b => H.Adj v b) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haD⟩, hadj⟩
                      rw [hempty] at hmem; simp at hmem
                  have hsub2 : H.neighborFinset v ⊆ (D2.erase v).erase x := by
                    intro a ha
                    have ha1 := hsub ha
                    have hax : a ≠ x := fun h => hnadj (h ▸ ((H.mem_neighborFinset v a).mp ha).symm)
                    exact Finset.mem_erase.mpr ⟨hax, ha1⟩
                  have hle := Finset.card_le_card hsub2
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv, hxD⟩),
                      Finset.card_erase_of_mem hvD, h3, H.card_neighborFinset_eq_degree,
                      (Finset.mem_filter.mp hvD).2] at hle
                  omega
                have hsum_ge : 3 ≤ ∑ v ∈ D2, ((Finset.univ \ D2).filter (fun a => H.Adj v a)).card := by
                  calc 3 = D2.card * 1 := by rw [h3]
                    _ = ∑ _v ∈ D2, 1 := by simp [Finset.sum_const, smul_eq_mul]
                    _ ≤ ∑ v ∈ D2, ((Finset.univ \ D2).filter (fun a => H.Adj v a)).card :=
                        Finset.sum_le_sum hpt
                have hcard_eq : E_cross.card = ∑ v ∈ D2, ((Finset.univ \ D2).filter (fun a => H.Adj v a)).card := by
                  rw [← Finset.card_sigma]
                  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
                  · intro p hp
                    simp only [E_cross, Finset.mem_filter, Finset.mem_product] at hp
                    simp [hp.1.1, hp.1.2, hp.2]
                  · intro p₁ _ p₂ _ heq
                    ext <;> simp_all
                  · rintro ⟨v, a⟩ hmem
                    simp only [Finset.mem_sigma, Finset.mem_filter] at hmem
                    exact ⟨(v, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.1, hmem.2.1⟩, hmem.2.2⟩, rfl⟩
                omega
              have hle2 : E_cross.card ≤ 2 := by
                have hpt : ∀ a ∈ Finset.univ \ D2, (D2.filter (fun v => H.Adj v a)).card ≤ 1 := by
                  intro a ha
                  have haD : a ∉ D2 := (Finset.mem_sdiff.mp ha).2
                  have hne2 : H.degree a ≠ 2 := fun h => haD (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
                  have hdeg1 : H.degree a = 1 := by rcases hdegH_12 a with h | h <;> omega
                  have hsub : D2.filter (fun v => H.Adj v a) ⊆ H.neighborFinset a := by
                    intro v hv
                    exact (H.mem_neighborFinset a v).mpr (Finset.mem_filter.mp hv).2.symm
                  have := Finset.card_le_card hsub
                  rwa [H.card_neighborFinset_eq_degree, hdeg1] at this
                have hcard_eq : E_cross.card = ∑ a ∈ Finset.univ \ D2, (D2.filter (fun v => H.Adj v a)).card := by
                  rw [← Finset.card_sigma]
                  refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
                  · intro p hp
                    simp only [E_cross, Finset.mem_filter, Finset.mem_product] at hp
                    simp [hp.1.1, hp.1.2, hp.2]
                  · intro p₁ _ p₂ _ heq
                    ext <;> simp_all
                  · rintro ⟨a, v⟩ hmem
                    simp only [Finset.mem_sigma, Finset.mem_filter] at hmem
                    exact ⟨(v, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.2.1, hmem.1⟩, hmem.2.2⟩, rfl⟩
                have hc_diff : (Finset.univ \ D2).card = 2 := by
                  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hn, h3]
                calc E_cross.card
                    = ∑ a ∈ Finset.univ \ D2, (D2.filter (fun v => H.Adj v a)).card := hcard_eq
                  _ ≤ ∑ _a ∈ Finset.univ \ D2, 1 := Finset.sum_le_sum hpt
                  _ = (Finset.univ \ D2).card * 1 := by simp [Finset.sum_const, smul_eq_mul]
                  _ = 2 := by rw [hc_diff]
              omega
        obtain ⟨v, hv⟩ := hex_v
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        refine wellTotallyDominated_of_complement_matching (v := v) ?_
        intro x hxv y₁ y₂ hy₁v hy₂v hy₁x hy₂x hna₁ hna₂
        have hy₁H : y₁ ∈ (H.neighborFinset x).erase v :=
          Finset.mem_erase.mpr ⟨hy₁v, (H.mem_neighborFinset x y₁).mpr ⟨hy₁x.symm, hna₁⟩⟩
        have hy₂H : y₂ ∈ (H.neighborFinset x).erase v :=
          Finset.mem_erase.mpr ⟨hy₂v, (H.mem_neighborFinset x y₂).mpr ⟨hy₂x.symm, hna₂⟩⟩
        have hcard1 : ((H.neighborFinset x).erase v).card ≤ 1 := by
          rcases hv x hxv with hadj | hdeg1
          · rw [Finset.card_erase_of_mem ((H.mem_neighborFinset x v).mpr hadj),
                H.card_neighborFinset_eq_degree]
            rcases hdegH_12 x with h | h <;> omega
          · exact (Finset.card_erase_le).trans (by rw [H.card_neighborFinset_eq_degree, hdeg1])
        by_contra hy₁₂
        have hsub : {y₁, y₂} ⊆ (H.neighborFinset x).erase v := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hy₁₂] at this
        omega
  · -- D = 3: contradiction
    exfalso
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := G)
    rw [hd3] at hab
    obtain ⟨f, ha, hb, hinj, hda, hdb, hadj⟩ := shortest_path_vertices hconn a b
    let g : Fin 4 → V := fun i => f ⟨i.val, by rw [hab]; exact i.isLt⟩
    have hginj : Function.Injective g := by
      intro i j hij
      exact Fin.ext (by simpa using congrArg Fin.val (hinj hij))
    have himg_card : (Finset.univ.image g).card = 4 := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hx_ex : ∃ x : V, x ∉ Finset.univ.image g := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card (fun w _ => hall w : Finset.univ ⊆ Finset.univ.image g)
      rw [Finset.card_univ, hn, himg_card] at hle
      omega
    obtain ⟨x, hx_not⟩ := hx_ex
    let u : V := g 1
    let v : V := g 2
    have hx_mem_univ : ∀ y : V, y ≠ x → y ∈ Finset.univ.image g := by
      intro y hyx
      by_contra hy_not
      have hsub : insert x (insert y (Finset.univ.image g)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy_not, himg_card,
          Finset.card_univ, hn] at hle
      · omega
      · simp [hyx.symm, hx_not]
    have hux : G.dist u x ≤ 2 := by
      by_contra hgt
      have h3 : G.dist u x = 3 := by
        have := hd3 ▸ dist_le_diam (G := G) u x
        omega
      have hna : ¬ G.Adj x a := by
        intro h
        have hua : G.Adj u a := by
          rw [← ha]
          exact (hadj ⟨1, by rw [hab]; omega⟩ ⟨0, by rw [hab]; omega⟩).mpr (Or.inr rfl)
        have htri : G.dist u x ≤ G.dist u a + G.dist a x := hconn.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr hua, G.dist_eq_one_iff_adj.mpr h.symm] at htri
        omega
      have hnu : ¬ G.Adj x u := by
        intro h; rw [← G.dist_eq_one_iff_adj, G.dist_comm] at h; omega
      have hnv : ¬ G.Adj x v := by
        intro h
        have huv : G.Adj u v := (hadj ⟨1, by rw [hab]; omega⟩ ⟨2, by rw [hab]; omega⟩).mpr (Or.inl rfl)
        have htri : G.dist u x ≤ G.dist u v + G.dist v x := hconn.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr huv, G.dist_eq_one_iff_adj.mpr h.symm] at htri
        omega
      have hnb_only : ∀ y : V, G.Adj x y → y = b := by
        intro y hy
        have hy_mem := hx_mem_univ y (G.ne_of_adj hy).symm
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy_mem
        fin_cases i
        · exfalso; exact hna (by simpa [g, ha] using hy)
        · exfalso; exact hnu hy
        · exfalso; exact hnv hy
        · have hb' : g 3 = b := by have := hb; convert this using 2; exact Fin.ext (by simp [hab])
          exact hb'
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a x
      have hlen_le : p.length ≤ 3 := by
        rw [hp]
        exact hd3 ▸ dist_le_diam a x
      cases hpr : p.reverse with
      | nil =>
        exact hx_not (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [g, ha]⟩)
      | @cons _ y _ hadj_xy q =>
        have hyb : y = b := hnb_only y hadj_xy
        have hq_len : q.length + 1 = p.length := by
          have := congrArg Walk.length hpr
          simp [Walk.length_reverse] at this
          omega
        have hdb_le : G.dist a b ≤ q.length := by
          rw [← hyb, G.dist_comm]
          exact G.dist_le q
        rw [hab] at hdb_le
        omega
    have hvx : G.dist v x ≤ 2 := by
      by_contra hgt
      have h3 : G.dist v x = 3 := by
        have := hd3 ▸ dist_le_diam (G := G) v x
        omega
      have hnb : ¬ G.Adj x b := by
        intro h
        have hvb : G.Adj v b := by
          have h1 := (hadj ⟨2, by rw [hab]; omega⟩ ⟨3, by rw [hab]; omega⟩).mpr (Or.inl rfl)
          have hb' : f ⟨3, by rw [hab]; omega⟩ = b := by
            have := hb; convert this using 2; exact Fin.ext (by simp [hab])
          rwa [hb'] at h1
        have htri : G.dist v x ≤ G.dist v b + G.dist b x := hconn.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr hvb, G.dist_eq_one_iff_adj.mpr h.symm] at htri
        omega
      have hnv : ¬ G.Adj x v := by
        intro h; rw [← G.dist_eq_one_iff_adj, G.dist_comm] at h; omega
      have hnu : ¬ G.Adj x u := by
        intro h
        have hvu : G.Adj v u := (hadj ⟨2, by rw [hab]; omega⟩ ⟨1, by rw [hab]; omega⟩).mpr (Or.inr rfl)
        have htri : G.dist v x ≤ G.dist v u + G.dist u x := hconn.dist_triangle
        rw [G.dist_eq_one_iff_adj.mpr hvu, G.dist_eq_one_iff_adj.mpr h.symm] at htri
        omega
      have hna_only : ∀ y : V, G.Adj x y → y = a := by
        intro y hy
        have hy_mem := hx_mem_univ y (G.ne_of_adj hy).symm
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy_mem
        fin_cases i
        · simp [g, ha]
        · exfalso; exact hnu hy
        · exfalso; exact hnv hy
        · exfalso
          have hb' : g 3 = b := by
            have := hb; convert this using 2; exact Fin.ext (by simp [hab])
          exact hnb (hb' ▸ hy)
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist b x
      have hlen_le : p.length ≤ 3 := by
        rw [hp]
        exact hd3 ▸ dist_le_diam b x
      cases hpr : p.reverse with
      | nil =>
        have hb' : g 3 = b := by
          have := hb; convert this using 2; exact Fin.ext (by simp [hab])
        exact hx_not (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, hb'⟩)
      | @cons _ y _ hadj_xy q =>
        have hya : y = a := hna_only y hadj_xy
        have hda_le : G.dist a b ≤ q.length := by
          rw [← hya]
          exact G.dist_le q
        have hq_len : q.length + 1 = p.length := by
          have := congrArg Walk.length hpr
          simp [Walk.length_reverse] at this
          omega
        rw [hab] at hda_le
        omega
    have hecc_u : eccentricity G u ≤ 2 := by
      unfold eccentricity
      refine Finset.sup_le (fun y _ => ?_)
      by_cases hyx : y = x
      · subst hyx; exact hux
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hx_mem_univ y hyx)
        have hdist := dist_path_le_abs hconn g (fun i j hij => (hadj _ _).mpr (Or.inl hij))
          (((1 : Fin 4).val - i.val) + (i.val - (1 : Fin 4).val)) 1 i rfl
        have hle2 : ((1 : Fin 4).val - i.val) + (i.val - (1 : Fin 4).val) ≤ 2 := by
          fin_cases i <;> decide
        exact hdist.trans hle2
    have hecc_v : eccentricity G v ≤ 2 := by
      unfold eccentricity
      refine Finset.sup_le (fun y _ => ?_)
      by_cases hyx : y = x
      · subst hyx; exact hvx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hx_mem_univ y hyx)
        have hdist := dist_path_le_abs hconn g (fun i j hij => (hadj _ _).mpr (Or.inl hij))
          (((2 : Fin 4).val - i.val) + (i.val - (2 : Fin 4).val)) 2 i rfl
        have hle2 : ((2 : Fin 4).val - i.val) + (i.val - (2 : Fin 4).val) ≤ 2 := by
          fin_cases i <;> decide
        exact hdist.trans hle2
    have hecc_a : eccentricity G a ≤ 3 := hd3 ▸ eccentricity_le_diam a
    have hecc_b : eccentricity G b ≤ 3 := hd3 ▸ eccentricity_le_diam b
    have h0x : g 0 ≠ x := fun h => hx_not (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    have h1x : g 1 ≠ x := fun h => hx_not (h ▸ Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
    have h2x : g 2 ≠ x := fun h => hx_not (h ▸ Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
    have h3x : g 3 ≠ x := fun h => hx_not (h ▸ Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩)
    have h01 : g 0 ≠ g 1 := hginj.ne (by decide)
    have h02 : g 0 ≠ g 2 := hginj.ne (by decide)
    have h03 : g 0 ≠ g 3 := hginj.ne (by decide)
    have h12 : g 1 ≠ g 2 := hginj.ne (by decide)
    have h13 : g 1 ≠ g 3 := hginj.ne (by decide)
    have h23 : g 2 ≠ g 3 := hginj.ne (by decide)
    have huniv : Finset.univ = ({g 0, g 1, g 2, g 3, x} : Finset V) := by
      refine (Finset.eq_univ_of_card {g 0, g 1, g 2, g 3, x} ?_).symm
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair h3x, hn]
      · simp [h23, h2x]
      · simp [h12, h13, h1x]
      · simp [h01, h02, h03, h0x]
    have hg0 : g 0 = a := ha
    have hg3 : g 3 = b := by
      have := hb; convert this using 2; exact Fin.ext (by simp [hab])
    have hsum_fn : ∀ φ : V → ℕ, ∑ w : V, φ w = φ a + φ u + φ v + φ b + φ x := by
      intro φ
      calc ∑ w : V, φ w
          = ∑ w ∈ ({g 0, g 1, g 2, g 3, x} : Finset V), φ w := by rw [← huniv]
        _ = φ (g 0) + (φ (g 1) + (φ (g 2) + (φ (g 3) + φ x))) := by
            rw [Finset.sum_insert (by simp [h01, h02, h03, h0x]),
                Finset.sum_insert (by simp [h12, h13, h1x]),
                Finset.sum_insert (by simp [h23, h2x]),
                Finset.sum_pair h3x]
        _ = φ a + φ u + φ v + φ b + φ x := by
            rw [hg0, hg3]; ring
    have hsum_ecc := hsum_fn (eccentricity G)
    by_cases hx2 : eccentricity G x ≤ 2
    · have hsum_le12 : ∑ w : V, eccentricity G w ≤ 12 := by omega
      have hT_ge8 : 8 ≤ maxDistSum G := by
        have hda_sum : distSum G a = 0 + 1 + 2 + 3 + G.dist a x := by
          unfold distSum
          rw [hsum_fn (G.dist a)]
          have d0 : G.dist a a = 0 := G.dist_self
          have d1 : G.dist a u = 1 := hda ⟨1, by rw [hab]; omega⟩
          have d2 : G.dist a v = 2 := hda ⟨2, by rw [hab]; omega⟩
          have d3 : G.dist a b = 3 := hab
          omega
        have hdb_sum : distSum G b = 3 + 2 + 1 + 0 + G.dist b x := by
          unfold distSum
          rw [hsum_fn (G.dist b)]
          have d0 : G.dist b a = 3 := by rw [G.dist_comm, hab]
          have d1 : G.dist b u = 2 := by
            rw [G.dist_comm]
            have h := hdb ⟨1, by rw [hab]; omega⟩
            change G.dist u b = G.dist a b - 1 at h; rw [hab] at h; exact h
          have d2 : G.dist b v = 1 := by
            rw [G.dist_comm]
            have h := hdb ⟨2, by rw [hab]; omega⟩
            change G.dist v b = G.dist a b - 2 at h; rw [hab] at h; exact h
          have d3 : G.dist b b = 0 := G.dist_self
          omega
        have htri : 3 ≤ G.dist a x + G.dist b x := by
          have := hconn.dist_triangle (u := a) (v := x) (w := b)
          rw [hab, G.dist_comm (u := x) (v := b)] at this
          exact this
        have haT : distSum G a ≤ maxDistSum G := distSum_le_maxDistSum a
        have hbT : distSum G b ≤ maxDistSum G := distSum_le_maxDistSum b
        omega
      omega
    · have hx3 : eccentricity G x = 3 := by
        have := hd3 ▸ eccentricity_le_diam (G := G) x
        omega
      obtain ⟨z, hz⟩ := exists_dist_eq_eccentricity (G := G) x
      rw [hx3] at hz
      have hzx : z ≠ x := by intro h; subst h; simp at hz
      have hza_or_b : z = a ∨ z = b := by
        have hz_mem : z ∈ ({g 0, g 1, g 2, g 3, x} : Finset V) := by rw [← huniv]; exact Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
        rcases hz_mem with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl hg0
        · exfalso; rw [G.dist_comm] at hz; change G.dist u x = 3 at hz; omega
        · exfalso; rw [G.dist_comm] at hz; change G.dist v x = 3 at hz; omega
        · exact Or.inr hg3
        · exact absurd rfl hzx
      have hT_ge9 : 9 ≤ maxDistSum G := by
        rcases hza_or_b with hza | hzb
        · have hda_sum : distSum G a = 9 := by
            unfold distSum
            rw [hsum_fn (G.dist a)]
            have d0 : G.dist a a = 0 := G.dist_self
            have d1 : G.dist a u = 1 := hda ⟨1, by rw [hab]; omega⟩
            have d2 : G.dist a v = 2 := hda ⟨2, by rw [hab]; omega⟩
            have d3 : G.dist a b = 3 := hab
            have d4 : G.dist a x = 3 := by rw [G.dist_comm, ← hza]; exact hz
            omega
          exact hda_sum ▸ distSum_le_maxDistSum a
        · have hdb_sum : distSum G b = 9 := by
            unfold distSum
            rw [hsum_fn (G.dist b)]
            have d0 : G.dist b a = 3 := by rw [G.dist_comm, hab]
            have d1 : G.dist b u = 2 := by
              rw [G.dist_comm]
              have h := hdb ⟨1, by rw [hab]; omega⟩
              change G.dist u b = G.dist a b - 1 at h; rw [hab] at h; exact h
            have d2 : G.dist b v = 1 := by
              rw [G.dist_comm]
              have h := hdb ⟨2, by rw [hab]; omega⟩
              change G.dist v b = G.dist a b - 2 at h; rw [hab] at h; exact h
            have d3 : G.dist b b = 0 := G.dist_self
            have d4 : G.dist b x = 3 := by rw [G.dist_comm, ← hzb]; exact hz
            omega
          exact hdb_sum ▸ distSum_le_maxDistSum b
      have hsum_le13 : ∑ w : V, eccentricity G w ≤ 13 := by omega
      omega
  · -- D = 4: G ≃g P_5
    right
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_dist_eq_diam (G := G)
    rw [hd4] at hab
    obtain ⟨f, _, _, hinj, _, _, hadj⟩ := shortest_path_vertices hconn a b
    let g : Fin 5 → V := fun i => f ⟨i.val, by rw [hab]; exact i.isLt⟩
    have hginj : Function.Injective g := by
      intro i j hij
      exact Fin.ext (by simpa using congrArg Fin.val (hinj hij))
    have hbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp [hn]⟩
    let eqv : Fin 5 ≃ V := Equiv.ofBijective g hbij
    exact ⟨RelIso.mk eqv.symm (fun {x y} => by
      have h := hadj ⟨(eqv.symm x).val, by rw [hab]; exact (eqv.symm x).isLt⟩
        ⟨(eqv.symm y).val, by rw [hab]; exact (eqv.symm y).isLt⟩
      have hx' : f ⟨(eqv.symm x).val, by rw [hab]; exact (eqv.symm x).isLt⟩ = x := eqv.apply_symm_apply x
      have hy' : f ⟨(eqv.symm y).val, by rw [hab]; exact (eqv.symm y).isLt⟩ = y := eqv.apply_symm_apply y
      rw [hx', hy'] at h
      change pathGraph5.Adj (eqv.symm x) (eqv.symm y) ↔ G.Adj x y
      simpa [pathGraph5] using h.symm)⟩

end FiveVertices


section MainTheorems

instance : DecidableRel pathGraph5.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

lemma pathGraph5_connected : pathGraph5.Connected := by
  have h0 : ∀ i : Fin 5, pathGraph5.Reachable 0 i := by
    intro i
    have h01 : pathGraph5.Adj 0 1 := by decide
    have h12 : pathGraph5.Adj 1 2 := by decide
    have h23 : pathGraph5.Adj 2 3 := by decide
    have h34 : pathGraph5.Adj 3 4 := by decide
    fin_cases i
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  exact Connected.mk (fun i j => (h0 i).symm.trans (h0 j))

lemma pathGraph5_walk_abs_le_length {i j : Fin 5} (p : pathGraph5.Walk i j) :
    (i.val - j.val) + (j.val - i.val) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj _ ih =>
    simp only [Walk.length_cons]
    simp only [pathGraph5] at hadj
    omega

lemma pathGraph5_dist_eq (i j : Fin 5) :
    pathGraph5.dist i j = (i.val - j.val) + (j.val - i.val) := by
  apply le_antisymm
  · exact dist_path_le_abs pathGraph5_connected id (fun x y hxy => Or.inl hxy)
      ((i.val - j.val) + (j.val - i.val)) i j rfl
  · obtain ⟨p, hp⟩ := pathGraph5_connected.exists_walk_length_eq_dist i j
    rw [← hp]
    exact pathGraph5_walk_abs_le_length p

lemma pathGraph5_ecc_eq (i : Fin 5) :
    eccentricity pathGraph5 i = max i.val (4 - i.val) := by
  unfold eccentricity
  apply le_antisymm
  · refine Finset.sup_le (fun j _ => ?_)
    rw [pathGraph5_dist_eq]
    omega
  · by_cases h : i.val ≤ 2
    · have h4 : 4 - i.val = max i.val (4 - i.val) := by omega
      rw [← h4, ← show pathGraph5.dist i 4 = 4 - i.val by rw [pathGraph5_dist_eq]; omega]
      exact Finset.le_sup (f := fun j => pathGraph5.dist i j) (Finset.mem_univ 4)
    · have h0 : i.val = max i.val (4 - i.val) := by omega
      rw [← h0, ← show pathGraph5.dist i 0 = i.val by rw [pathGraph5_dist_eq]; omega]
      exact Finset.le_sup (f := fun j => pathGraph5.dist i j) (Finset.mem_univ 0)

lemma pathGraph5_sum_ecc : ∑ i : Fin 5, eccentricity pathGraph5 i = 16 := by
  simp_rw [pathGraph5_ecc_eq]
  decide

lemma pathGraph5_maxDistSum : maxDistSum pathGraph5 = 10 := by
  have hds : ∀ i : Fin 5, distSum pathGraph5 i = ∑ j : Fin 5, ((i.val - j.val) + (j.val - i.val)) := by
    intro i; unfold distSum; simp_rw [pathGraph5_dist_eq]
  unfold maxDistSum
  simp_rw [hds]
  decide

/-- Sharpness (Section 3): `R(P_5) = 8 / 25`. -/
theorem pathGraph5_ratio : ratio pathGraph5 = 8 / 25 := by
  unfold ratio
  rw [← Nat.cast_sum, pathGraph5_sum_ecc, pathGraph5_maxDistSum, Fintype.card_fin]
  norm_num

/-- Sharpness (Section 3): `P_5` is not well-totally-dominated, having minimal total
dominating sets `{1, 2, 3}` (size 3) and `{0, 1, 3, 4}` (size 4). -/
theorem pathGraph5_not_wellTotallyDominated : ¬ WellTotallyDominated pathGraph5 := by
  have h1 : IsMinimalTotalDom pathGraph5 ({1, 2, 3} : Finset (Fin 5)) := by decide
  have h2 : IsMinimalTotalDom pathGraph5 ({0, 1, 3, 4} : Finset (Fin 5)) := by decide
  intro h
  have hc := h {1, 2, 3} {0, 1, 3, 4} h1 h2
  revert hc
  decide

lemma iso_preserves_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  apply le_antisymm
  · by_cases h : G.Reachable u v
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
      let p' : H.Walk (e u) (e v) := p.map e.toHom
      calc H.dist (e u) (e v) ≤ p'.length := H.dist_le p'
        _ = p.length := Walk.length_map _ _
        _ = G.dist u v := hp
    · have h' : ¬ H.Reachable (e u) (e v) := by
        intro hr
        apply h
        obtain ⟨q⟩ := hr
        exact ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
      rw [SimpleGraph.dist_eq_zero_of_not_reachable h']
      exact Nat.zero_le _
  · by_cases h : H.Reachable (e u) (e v)
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
      let p' : G.Walk u v := (p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
      calc G.dist u v ≤ p'.length := G.dist_le p'
        _ = p.length := by simp [p']
        _ = H.dist (e u) (e v) := hp
    · have h' : ¬ G.Reachable u v := by
        intro hr
        apply h
        obtain ⟨q⟩ := hr
        exact ⟨q.map e.toHom⟩
      rw [SimpleGraph.dist_eq_zero_of_not_reachable h']
      exact Nat.zero_le _

lemma ratio_eq_of_iso_path5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hiso : IsIsoToPath5 G) : ratio G = 8 / 25 := by
  obtain ⟨e⟩ := hiso
  have hcard : Fintype.card V = 5 := by
    simpa using Fintype.card_congr e.toEquiv
  have hecc : ∀ v : V, eccentricity G v = eccentricity pathGraph5 (e v) := by
    intro v
    unfold eccentricity
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le (fun w _ => ?_)
      rw [← iso_preserves_dist e v w]
      exact Finset.le_sup (f := fun j => pathGraph5.dist (e v) j) (Finset.mem_univ (e w))
    · refine Finset.sup_le (fun j _ => ?_)
      have hj : pathGraph5.dist (e v) j = G.dist v (e.symm j) := by
        simpa [e.apply_symm_apply] using iso_preserves_dist e v (e.symm j)
      rw [hj]
      exact Finset.le_sup (f := fun w => G.dist v w) (Finset.mem_univ (e.symm j))
  have hsum_ecc : ∑ v : V, eccentricity G v = 16 := by
    simp_rw [hecc]
    change ∑ v : V, eccentricity pathGraph5 (e.toEquiv v) = 16
    rw [Fintype.sum_bijective e.toEquiv e.toEquiv.bijective _ _ (fun _ => rfl)]
    exact pathGraph5_sum_ecc
  have hds : ∀ v : V, distSum G v = distSum pathGraph5 (e v) := by
    intro v
    unfold distSum
    have hpt : ∀ w : V, G.dist v w = pathGraph5.dist (e v) (e w) := fun w => (iso_preserves_dist e v w).symm
    simp_rw [hpt]
    exact Fintype.sum_bijective e.toEquiv e.toEquiv.bijective _ _ (fun _ => rfl)
  have hT : maxDistSum G = 10 := by
    unfold maxDistSum
    simp_rw [hds]
    have heq : Finset.univ.sup (fun v : V => distSum pathGraph5 (e v)) =
        Finset.univ.sup (fun i : Fin 5 => distSum pathGraph5 i) := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le (fun v _ => Finset.le_sup (f := fun i => distSum pathGraph5 i) (Finset.mem_univ (e v)))
      · refine Finset.sup_le (fun i _ => ?_)
        have := Finset.le_sup (f := fun v : V => distSum pathGraph5 (e v)) (Finset.mem_univ (e.symm i))
        simpa [e.apply_symm_apply] using this
    rw [heq]
    exact pathGraph5_maxDistSum
  unfold ratio
  rw [hcard, ← Nat.cast_sum, hsum_ecc, hT]
  norm_num

/-- **Main Theorem (Sharp Threshold `R ≥ 8/25`)**:
For every connected simple graph `G` on `n ≥ 2` vertices with `R(G) ≥ 8 / 25`,
either `G` is well-totally-dominated or `G` is isomorphic to `P_5`. -/
theorem graffiti321_sharp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (hR : (8 / 25 : ℚ) ≤ ratio G) :
    WellTotallyDominated G ∨ IsIsoToPath5 G := by
  have hR_nat : 8 * Fintype.card V * maxDistSum G ≤ 25 * ∑ v : V, eccentricity G v :=
    (ratio_ge_iff hconn hn).mp hR
  have hle6 : Fintype.card V ≤ 6 := card_le_six_of_ratio_ge hconn hn hR_nat
  rcases Nat.lt_trichotomy (Fintype.card V) 5 with hlt5 | heq5 | hgt5
  · exact Or.inl (wellTotallyDominated_of_card_le_four hconn hn (by omega))
  · rw [heq5] at hR_nat
    exact wellTotallyDominated_or_iso_path5_of_card_eq_five hconn heq5 hR_nat
  · have heq6 : Fintype.card V = 6 := by omega
    rw [heq6] at hR_nat
    exact Or.inl (wellTotallyDominated_of_card_eq_six hconn heq6 hR_nat)

/-- **Strict Threshold (`R > 8/25`)**:
For every connected simple graph `G` on `n ≥ 2` vertices with `R(G) > 8 / 25`,
`G` is well-totally-dominated (with no exceptions). -/
theorem graffiti321_strict {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (hR : (8 / 25 : ℚ) < ratio G) :
    WellTotallyDominated G := by
  rcases graffiti321_sharp hconn hn hR.le with h | hiso
  · exact h
  · exfalso
    have heq := ratio_eq_of_iso_path5 hiso
    linarith

/-- **Conjecture 321 (DeLaViña, Written on the Wall II, p. 188)**:
Every connected simple graph `G` on `n ≥ 2` vertices with `R(G) ≥ 1 / 3`
is well-totally-dominated. -/
theorem conjecture_321 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (hR : (1 / 3 : ℚ) ≤ ratio G) :
    WellTotallyDominated G :=
  graffiti321_strict hconn hn (lt_of_lt_of_le (by norm_num) hR)

end MainTheorems

end Graffiti321

-- Axiom audit
#print axioms Graffiti321.card_le_six_of_ratio_ge
#print axioms Graffiti321.graffiti321_sharp
#print axioms Graffiti321.graffiti321_strict
#print axioms Graffiti321.conjecture_321
#print axioms Graffiti321.pathGraph5_ratio
#print axioms Graffiti321.pathGraph5_not_wellTotallyDominated
