import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HexagonalShell

/-- The integral quadratic form of the hexagonal lattice. -/
def K (m n : ℤ) : ℤ := m ^ 2 + m * n + n ^ 2

/-- The full shell, including negative coordinates and zero coordinates. -/
def shell (k : ℤ) : Set (ℤ × ℤ) := {p | K p.1 p.2 = k}

/-- The quadratic-form estimate is derived, not assumed. -/
theorem quadratic_lower_bound (m n : ℤ) :
    m ^ 2 + n ^ 2 ≤ 2 * K m n := by
  unfold K
  nlinarith only [sq_nonneg (m + n)]

/-- An integral box radius, with no real-valued rounding operations. -/
def radius (k : ℤ) : ℕ := Nat.sqrt (2 * k.toNat)

theorem radius_sq_le (k : ℤ) (hk : 0 ≤ k) :
    (radius k : ℤ) ^ 2 ≤ 2 * k := by
  have h : radius k ^ 2 ≤ 2 * k.toNat := Nat.sqrt_le' _
  have hc : (radius k : ℤ) ^ 2 ≤ 2 * (k.toNat : ℤ) := by
    exact_mod_cast h
  rw [Int.toNat_of_nonneg hk] at hc
  exact hc

theorem lt_radius_succ_sq (k : ℤ) (hk : 0 ≤ k) :
    2 * k < ((radius k : ℤ) + 1) ^ 2 := by
  have h : 2 * k.toNat < (radius k + 1) ^ 2 := by
    simpa only [radius, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (2 * k.toNat)
  have hc : 2 * (k.toNat : ℤ) < ((radius k : ℤ) + 1) ^ 2 := by
    exact_mod_cast h
  rw [Int.toNat_of_nonneg hk] at hc
  exact hc

/-- The integer step of size one is essential: a coordinate outside the box
has square at least `(r+1)^2`. -/
theorem int_bounds_of_sq_le (x r B : ℤ) (hr : 0 ≤ r)
    (hB : B < (r + 1) ^ 2) (hx : x ^ 2 ≤ B) :
    -r ≤ x ∧ x ≤ r := by
  constructor
  · by_contra! h
    have h₁ : 0 ≤ -x - (r + 1) := by omega
    have h₂ : 0 ≤ -x + (r + 1) := by omega
    have hp := mul_nonneg h₁ h₂
    nlinarith only [hp, hB, hx]
  · by_contra! h
    have h₁ : 0 ≤ x - (r + 1) := by omega
    have h₂ : 0 ≤ x + (r + 1) := by omega
    have hp := mul_nonneg h₁ h₂
    nlinarith only [hp, hB, hx]

/-- The finite integer box of side length `2*r+1`. -/
def box (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).product
    (Finset.Icc (-(r : ℤ)) (r : ℤ))

theorem shell_subset_box (k : ℤ) (hk : 0 ≤ k) :
    shell k ⊆ (box (radius k) : Set (ℤ × ℤ)) := by
  intro p hp
  change K p.1 p.2 = k at hp
  have hq := quadratic_lower_bound p.1 p.2
  rw [hp] at hq
  have hm : p.1 ^ 2 ≤ 2 * k := by
    nlinarith only [hq, sq_nonneg p.2]
  have hn : p.2 ^ 2 ≤ 2 * k := by
    nlinarith only [hq, sq_nonneg p.1]
  have hr : 0 ≤ (radius k : ℤ) := by positivity
  have hnext := lt_radius_succ_sq k hk
  have hm' := int_bounds_of_sq_le p.1 (radius k : ℤ) (2 * k) hr hnext hm
  have hn' := int_bounds_of_sq_le p.2 (radius k : ℤ) (2 * k) hr hnext hn
  change p ∈ box (radius k)
  unfold box
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm', Finset.mem_Icc.mpr hn'⟩

/-- Count both coordinate intervals and their Cartesian product. -/
theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 2 := by
  have h : ((r : ℤ) + 1 - (-(r : ℤ))).toNat = 2 * r + 1 := by omega
  unfold box
  simp only [Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, h, pow_two]

/-- The rounded box count is at most `16*k`, including the small-radius cases. -/
theorem box_card_le (k : ℤ) (hk : 1 ≤ k) (r : ℕ)
    (hr : (r : ℤ) ^ 2 ≤ 2 * k) : ((box r).card : ℤ) ≤ 16 * k := by
  rw [box_card]
  push_cast
  by_cases hs : r ≤ 1
  · have hr0 : 0 ≤ (r : ℤ) := by positivity
    have hr1 : (r : ℤ) ≤ 1 := by exact_mod_cast hs
    have hp : 0 ≤ (1 - (r : ℤ)) * (1 + (r : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hp, hr1, hk]
  · have hr2 : 2 ≤ (r : ℤ) := by omega
    have hp : 0 ≤ (r : ℤ) * ((r : ℤ) - 2) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hp, hr2, hr]

/-- Main result, for every integer `k ≥ 1`. Finiteness is explicitly proved;
`Set.ncard` is not used on an infinite set as a vacuous zero. -/
theorem shell_finite_and_card_le (k : ℤ) (hk : 1 ≤ k) :
    (shell k).Finite ∧ ((shell k).ncard : ℤ) ≤ 16 * k := by
  have hk0 : 0 ≤ k := by omega
  have hsub := shell_subset_box k hk0
  have hbox : (box (radius k) : Set (ℤ × ℤ)).Finite :=
    (box (radius k)).finite_toSet
  refine ⟨hbox.subset hsub, ?_⟩
  have hcard : (shell k).ncard ≤ (box (radius k)).card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hbox
  have hc : ((shell k).ncard : ℤ) ≤ ((box (radius k)).card : ℤ) := by
    exact_mod_cast hcard
  exact hc.trans (box_card_le k hk (radius k) (radius_sq_le k hk0))

/-- The same bound with the natural-number cardinality on both sides. -/
theorem shell_finite_and_ncard_le (k : ℤ) (hk : 1 ≤ k) :
    (shell k).Finite ∧ (shell k).ncard ≤ 16 * k.toNat := by
  obtain ⟨hf, hc⟩ := shell_finite_and_card_le k hk
  refine ⟨hf, ?_⟩
  have hk0 : 0 ≤ k := by omega
  have h : ((shell k).ncard : ℤ) ≤ 16 * (k.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hk0]
    exact hc
  exact_mod_cast h

end HexagonalShell

#print axioms HexagonalShell.quadratic_lower_bound
#print axioms HexagonalShell.radius_sq_le
#print axioms HexagonalShell.lt_radius_succ_sq
#print axioms HexagonalShell.int_bounds_of_sq_le
#print axioms HexagonalShell.shell_subset_box
#print axioms HexagonalShell.box_card
#print axioms HexagonalShell.box_card_le
#print axioms HexagonalShell.shell_finite_and_card_le
#print axioms HexagonalShell.shell_finite_and_ncard_le
