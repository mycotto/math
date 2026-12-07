import HertlingStrictMonotoneTransportEquality

/-!
# Quantitative gap for strictly monotone squared transport

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Use the original matchingCost (the actual zipped coordinate square sum),
the existing inversion witness, exact swap difference and global minimum.
The positive lower bounds are for all strictly ordered pairs of indices;
no assumption of adjacent spacing or nonempty tuples is needed.
The factor 2 is attained for an actual transposition on Fin 2.
-/

namespace HertlingMonotoneTransportGap

open HertlingStrictMonotoneTransportEquality
open scoped BigOperators

/-- A positive uniform lower bound on all ordered differences implies
strict monotonicity, including the vacuous small-dimensional cases. -/
theorem strictMono_of_positive_gap {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hx : ∀ ⦃i j : Fin n⦄, i < j → δ ≤ x j - x i) :
    StrictMono x := by
  intro i j hij
  exact sub_pos.mp (lt_of_lt_of_le hδ (hx hij))

/-- A single inversion costs at least twice the product of the two
positive spacing lower bounds. The swap is of actual occurrence positions. -/
theorem inversion_swap_cost_gap {n : ℕ} (x y : Fin n → ℝ) (δx δy : ℝ)
    (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i < j)
    (hinv : σ j < σ i) :
    2 * δx * δy ≤
      matchingCost x y σ - matchingCost x y ((Equiv.swap i j).trans σ) := by
  rw [matching_swap_cost_difference x y σ hij.ne]
  have hdx : δx ≤ x j - x i := hx hij
  have hdy : δy ≤ y (σ i) - y (σ j) := hy hinv
  calc
    2 * δx * δy ≤ 2 * (x j - x i) * δy :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdx (by norm_num)) hδy.le
    _ ≤ 2 * (x j - x i) * (y (σ i) - y (σ j)) :=
      mul_le_mul_of_nonneg_left hdy
        (mul_nonneg (by norm_num) (hδx.le.trans hdx))

/-- Every nonidentity matching costs at least `2 * δx * δy` more than
the identity matching. This is the quantitative version of strict uniqueness. -/
theorem matchingCost_gap_of_ne {n : ℕ} (x y : Fin n → ℝ) (δx δy : ℝ)
    (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    2 * δx * δy ≤ matchingCost x y σ - matchingCost x y (Equiv.refl (Fin n)) := by
  obtain ⟨i, j, hij, hinv⟩ := nonidentity_perm_has_strict_inversion σ hσ
  have hmin := matchingCost_identity_le x y
    (strictMono_of_positive_gap x δx hδx hx).monotone
    (strictMono_of_positive_gap y δy hδy hy).monotone
    ((Equiv.swap i j).trans σ)
  exact (inversion_swap_cost_gap x y δx δy hδx hδy hx hy σ hij hinv).trans
    (sub_le_sub_left hmin (matchingCost x y σ))

/-- The same quantitative gap, expressed using the original finite sums. -/
theorem monotone_squared_transport_gap {n : ℕ} (x y : Fin n → ℝ) (δx δy : ℝ)
    (hδx : 0 < δx) (hδy : 0 < δy)
    (hx : ∀ ⦃i j : Fin n⦄, i < j → δx ≤ x j - x i)
    (hy : ∀ ⦃i j : Fin n⦄, i < j → δy ≤ y j - y i)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ Equiv.refl (Fin n)) :
    (∑ k : Fin n, (y k - x k)^2) + 2 * δx * δy ≤
      ∑ k : Fin n, (y (σ k) - x k)^2 := by
  have h := matchingCost_gap_of_ne x y δx δy hδx hδy hx hy σ hσ
  simp only [matchingCost_eq_sum, Equiv.refl_apply] at h
  linarith only [h]

/-! Sharpness: two coordinates with the prescribed positive spacings. -/

/-- The actual two-coordinate tuple `(0, δ)`. -/
noncomputable def twoPointTuple (δ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else δ

private theorem fin_two_ordered_pair {i j : Fin 2} (hij : i < j) :
    i = 0 ∧ j = 1 := by
  have h : i.val < j.val := hij
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · apply Fin.ext
    change i.val = 0
    omega
  · apply Fin.ext
    change j.val = 1
    omega

/-- The only ordered difference in the two-point tuple is exactly `δ`. -/
theorem twoPointTuple_gap (δ : ℝ) {i j : Fin 2} (hij : i < j) :
    twoPointTuple δ j - twoPointTuple δ i = δ := by
  obtain ⟨hi, hj⟩ := fin_two_ordered_pair hij
  subst i
  subst j
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [twoPointTuple, h10]

/-- The nontrivial transposition on two positions attains the lower bound
for arbitrary positive spacings, not merely a numerical example. -/
theorem fin_two_transport_gap_sharp (δx δy : ℝ) (hδx : 0 < δx) (hδy : 0 < δy) :
    StrictMono (twoPointTuple δx) ∧ StrictMono (twoPointTuple δy) ∧
    (∀ ⦃i j : Fin 2⦄, i < j → δx ≤ twoPointTuple δx j - twoPointTuple δx i) ∧
    (∀ ⦃i j : Fin 2⦄, i < j → δy ≤ twoPointTuple δy j - twoPointTuple δy i) ∧
    (Equiv.swap (0 : Fin 2) 1 ≠ Equiv.refl (Fin 2)) ∧
    matchingCost (twoPointTuple δx) (twoPointTuple δy) (Equiv.swap (0 : Fin 2) 1) -
      matchingCost (twoPointTuple δx) (twoPointTuple δy) (Equiv.refl (Fin 2)) =
        2 * δx * δy := by
  have hx : ∀ ⦃i j : Fin 2⦄, i < j → δx ≤ twoPointTuple δx j - twoPointTuple δx i :=
    fun {_ _} hij => (twoPointTuple_gap δx hij).ge
  have hy : ∀ ⦃i j : Fin 2⦄, i < j → δy ≤ twoPointTuple δy j - twoPointTuple δy i :=
    fun {_ _} hij => (twoPointTuple_gap δy hij).ge
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨strictMono_of_positive_gap _ _ hδx hx,
    strictMono_of_positive_gap _ _ hδy hy, hx, hy, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) he
    simp only [Equiv.swap_apply_left, Equiv.refl_apply] at hh
    exact h10 hh
  · have hinvol : (Equiv.swap (0 : Fin 2) 1).trans (Equiv.swap (0 : Fin 2) 1) =
        Equiv.refl (Fin 2) := by
      apply Equiv.ext
      intro i
      by_cases hi : i = 0
      · subst i
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.refl_apply]
      · have hi' : i.val ≠ 0 := by
          intro hv
          apply hi
          exact Fin.ext hv
        have hlt := i.isLt
        have h1 : i = 1 := by
          apply Fin.ext
          change i.val = 1
          omega
        subst i
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.refl_apply]
    have hd := matching_swap_cost_difference (twoPointTuple δx) (twoPointTuple δy)
      (Equiv.swap (0 : Fin 2) 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    rw [hinvol] at hd
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hd
    have h01 : (0 : Fin 2) < 1 := by decide
    rw [twoPointTuple_gap δx h01, twoPointTuple_gap δy h01] at hd
    exact hd

end HertlingMonotoneTransportGap

#print axioms HertlingMonotoneTransportGap.strictMono_of_positive_gap
#print axioms HertlingMonotoneTransportGap.inversion_swap_cost_gap
#print axioms HertlingMonotoneTransportGap.matchingCost_gap_of_ne
#print axioms HertlingMonotoneTransportGap.monotone_squared_transport_gap
#print axioms HertlingMonotoneTransportGap.twoPointTuple_gap
#print axioms HertlingMonotoneTransportGap.fin_two_transport_gap_sharp
