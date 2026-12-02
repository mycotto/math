import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
Fiore, Nasr and Stone, arXiv:2606.20311v1, Conjecture 6.8.
Manuscript: https://doi.org/10.5281/zenodo.24725492.
Ma Yicen’s manuscript formalized with ChatGPT GPT-6.2 Extra High and independently checked.
Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
Run this standalone file with lake env lean in a project pinned to that revision.
-/
namespace Mycotto.Dice
open Polynomial
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev P := Polynomial ℤ

def leftPoly (p q r a b c d : ℕ) : P :=
  X * cyclotomic p ℤ ^ 2 * cyclotomic q ℤ ^ 2 *
    cyclotomic (p*q) ℤ ^ a * cyclotomic (p*r) ℤ ^ b *
    cyclotomic (q*r) ℤ ^ c * cyclotomic (p*q*r) ℤ ^ d

def rightPoly (p q r a b c d : ℕ) : P :=
  X * cyclotomic r ℤ ^ 2 * cyclotomic (p*q) ℤ ^ a *
    cyclotomic (p*r) ℤ ^ b * cyclotomic (q*r) ℤ ^ c *
    cyclotomic (p*q*r) ℤ ^ d

-- Literal first eleven rows, including the repeated 2112 of the printed v1.
def ordinaryRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,0,0,0),(2,1,0,1),(2,0,1,1),(2,1,1,1),(2,1,1,2),
   (2,2,0,2),(2,2,1,2),(2,1,1,2),(2,0,2,2),(2,1,2,2),(2,2,2,2)]

def inTable (p q r a b c d : ℕ) : Prop :=
  (a,b,c,d) ∈ ordinaryRows ∨
    ((a,b,c,d) = (1,1,1,1) ∧ max (max p q) r = r ∧ min (min p q) r = 2)

def admissible (a b c d : ℕ) : Prop :=
  a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 ∧
    a+b+c ≤ 4+d ∧ (2-a)+(2-b)+(2-c) ≤ 2+(2-d)

-- Conjecture 6.8 also explicitly mentions the midpoint with p ≠ 2.
def remaining (p q r a b c d : ℕ) : Prop :=
  admissible a b c d ∧
    (¬ inTable p q r a b c d ∨ ((a,b,c,d) = (1,1,1,1) ∧ p ≠ 2))

def conjecture68 : Prop :=
  ∀ p q r a b c d : ℕ,
    Nat.Prime p → Nat.Prime q → Nat.Prime r → p ≠ q → p ≠ r → q ≠ r →
    remaining p q r a b c d →
    (∃ j : ℕ, (leftPoly p q r a b c d).coeff j < 0) ∨
    (∃ j : ℕ, (rightPoly p q r (2-a) (2-b) (2-c) (2-d)).coeff j < 0)

-- Identify a cyclotomic polynomial from the product over all its proper divisors.
private theorem identify (n : ℕ) (hn : 0 < n) (s : Finset ℕ)
    (hns : n ∉ s) (hs : n.divisors = insert n s) (Q : P)
    (hQ : Q * (∏ i ∈ s, cyclotomic i ℤ) = X ^ n - 1) :
    cyclotomic n ℤ = Q := by
  have h := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  rw [hs, Finset.prod_insert hns] at h
  have hnz : (∏ i ∈ s, cyclotomic i ℤ) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.cyclotomic_ne_zero i ℤ)
  exact mul_right_cancel₀ hnz (h.trans hQ.symm)

private theorem phi2 : cyclotomic 2 ℤ = X + 1 := by
  apply identify 2 (by decide) ({1} : Finset ℕ) (by decide) (by decide)
  simp [Finset.prod_insert, Polynomial.cyclotomic_one] <;> ring

private theorem phi3 : cyclotomic 3 ℤ = X ^ 2 + X + 1 := by
  apply identify 3 (by decide) ({1} : Finset ℕ) (by decide) (by decide)
  simp [Finset.prod_insert, Polynomial.cyclotomic_one] <;> ring

private theorem phi6 : cyclotomic 6 ℤ = X ^ 2 - X + 1 := by
  apply identify 6 (by decide) ({1, 2, 3} : Finset ℕ) (by decide) (by decide)
  simp [Finset.prod_insert, Polynomial.cyclotomic_one, phi2, phi3] <;> ring

private theorem phi7 : cyclotomic 7 ℤ = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  apply identify 7 (by decide) ({1} : Finset ℕ) (by decide) (by decide)
  simp [Finset.prod_insert, Polynomial.cyclotomic_one] <;> ring

private theorem phi14 : cyclotomic 14 ℤ = X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  apply identify 14 (by decide) ({1, 2, 7} : Finset ℕ) (by decide) (by decide)
  simp [Finset.prod_insert, Polynomial.cyclotomic_one, phi2, phi7] <;> ring

private theorem phi21 : cyclotomic 21 ℤ = X ^ 12 - X ^ 11 + X ^ 9 - X ^ 8 + X ^ 6 - X ^ 4 + X ^ 3 - X + 1 := by
  apply identify 21 (by decide) ({1, 3, 7} : Finset ℕ) (by decide) (by decide)
  simp [Finset.prod_insert, Polynomial.cyclotomic_one, phi3, phi7] <;> ring

private theorem phi42 : cyclotomic 42 ℤ = X ^ 12 + X ^ 11 - X ^ 9 - X ^ 8 + X ^ 6 - X ^ 4 - X ^ 3 + X + 1 := by
  apply identify 42 (by decide) ({1, 2, 3, 6, 7, 14, 21} : Finset ℕ) (by decide) (by decide)
  simp [Finset.prod_insert, Polynomial.cyclotomic_one, phi2, phi3, phi6, phi7, phi14, phi21] <;> ring

-- Positive face labels, with multiplicity (each physical face appears once).
def facePoly : List ℕ → P
  | [] => 0
  | a :: l => X ^ a + facePoly l

private theorem coeff_facePoly_nonneg (l : List ℕ) (j : ℕ) :
    0 ≤ (facePoly l).coeff j := by
  induction l with
  | nil => simp [facePoly]
  | cons a l ih =>
    rw [facePoly, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    split_ifs <;> omega

private theorem eval_facePoly_one (l : List ℕ) :
    (facePoly l).eval 1 = (l.length : ℤ) := by
  induction l with
  | nil => simp [facePoly]
  | cons a l ih => simp [facePoly, ih, add_comm]

private theorem coeff_zero_facePoly (l : List ℕ) (h : ∀ a ∈ l, 0 < a) :
    (facePoly l).coeff 0 = 0 := by
  induction l with
  | nil => simp [facePoly]
  | cons a l ih =>
    have ha : a ≠ 0 := (h a (by simp)).ne'
    have ht : ∀ b ∈ l, 0 < b := fun b hb => h b (by simp [hb])
    rw [facePoly, Polynomial.coeff_add, ih ht, Polynomial.coeff_X_pow]
    simp [ha, Ne.symm ha]

def faces36 : List ℕ := [1, 3, 5, 8, 8, 10, 10, 12, 12, 15, 15, 17, 17, 19, 19, 22, 22, 24, 24, 26, 26, 29, 29, 31, 31, 33, 33, 36, 36, 38, 38, 40, 40, 43, 45, 47]

def faces49 : List ℕ := [1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 13, 16, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 22, 22, 25, 30, 30, 31, 31, 31, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37]

def standard (m : ℕ) : P := X * ∑ i ∈ Finset.range m, X ^ i

theorem left_identity : leftPoly 2 3 7 2 2 1 1 = facePoly faces36 := by
  norm_num [leftPoly, phi2, phi3, phi6, phi14, phi21, phi42, faces36, facePoly] <;> ring

theorem right_identity : rightPoly 2 3 7 0 0 1 1 = facePoly faces49 := by
  norm_num [rightPoly, phi7, phi21, phi42, faces49, facePoly] <;> ring

theorem not_listed : ¬ inTable 2 3 7 2 2 1 1 := by
  simp [inTable, ordinaryRows]

theorem not_listed_swap_pq : ¬ inTable 3 2 7 2 1 2 1 := by
  simp [inTable, ordinaryRows]

theorem passes_corollary63 : admissible 2 2 1 1 := by
  norm_num [admissible]

theorem remaining_case : remaining 2 3 7 2 2 1 1 :=
  ⟨passes_corollary63, Or.inl not_listed⟩

theorem nonnegative_left (j : ℕ) :
    0 ≤ (leftPoly 2 3 7 2 2 1 1).coeff j := by
  rw [left_identity]
  exact coeff_facePoly_nonneg _ _

theorem nonnegative_right (j : ℕ) :
    0 ≤ (rightPoly 2 3 7 0 0 1 1).coeff j := by
  rw [right_identity]
  exact coeff_facePoly_nonneg _ _

theorem number_faces :
    (leftPoly 2 3 7 2 2 1 1).eval 1 = 36 ∧
    (rightPoly 2 3 7 0 0 1 1).eval 1 = 49 := by
  rw [left_identity, right_identity, eval_facePoly_one, eval_facePoly_one]
  decide

theorem positive_labels :
    (∀ a ∈ faces36, 0 < a) ∧ (∀ a ∈ faces49, 0 < a) := by
  constructor <;> simp [faces36, faces49] <;> omega

theorem no_zero_label :
    (leftPoly 2 3 7 2 2 1 1).coeff 0 = 0 ∧
    (rightPoly 2 3 7 0 0 1 1).coeff 0 = 0 := by
  rw [left_identity, right_identity]
  exact ⟨coeff_zero_facePoly _ positive_labels.1, coeff_zero_facePoly _ positive_labels.2⟩

theorem frequency_identity :
    leftPoly 2 3 7 2 2 1 1 * rightPoly 2 3 7 0 0 1 1 = standard 42 ^ 2 := by
  have h := Polynomial.prod_cyclotomic_eq_geom_sum (n := 42) (by decide) ℤ
  rw [show (42 : ℕ).divisors.erase 1 = ({2,3,6,7,14,21,42} : Finset ℕ) by decide] at h
  simp [Finset.prod_insert] at h
  unfold standard leftPoly rightPoly
  rw [← h]
  norm_num <;> ring

-- All legality conditions and the counterexample in the original factor family.
theorem legal_counterexample :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 7 ∧ 2 < 3 ∧ 3 < 7 ∧
    remaining 2 3 7 2 2 1 1 ∧
    (∀ j, 0 ≤ (leftPoly 2 3 7 2 2 1 1).coeff j) ∧
    (∀ j, 0 ≤ (rightPoly 2 3 7 0 0 1 1).coeff j) ∧
    (leftPoly 2 3 7 2 2 1 1).coeff 0 = 0 ∧
    (rightPoly 2 3 7 0 0 1 1).coeff 0 = 0 ∧
    (leftPoly 2 3 7 2 2 1 1).eval 1 = 36 ∧
    (rightPoly 2 3 7 0 0 1 1).eval 1 = 49 ∧
    36 = (2*3 : ℕ)^2 ∧ 49 = (7 : ℕ)^2 ∧ 42 = 2*3*7 ∧
    leftPoly 2 3 7 2 2 1 1 * rightPoly 2 3 7 0 0 1 1 = standard 42 ^ 2 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    remaining_case, nonnegative_left, nonnegative_right,
    no_zero_label.1, no_zero_label.2, number_faces.1, number_faces.2,
    by decide, by decide, by decide, frequency_identity⟩

theorem not_conjecture68 : ¬ conjecture68 := by
  intro h
  have hh := h 2 3 7 2 2 1 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) remaining_case
  rcases hh with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact (not_lt_of_ge (nonnegative_left j)) hj
  · exact (not_lt_of_ge (nonnegative_right j)) hj

end
end Mycotto.Dice

#print axioms Mycotto.Dice.legal_counterexample
#print axioms Mycotto.Dice.not_conjecture68
