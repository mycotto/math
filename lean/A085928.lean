/-
OEIS A085928 (https://oeis.org/A085928): a refutation of the claim that only finitely many terms are nonzero. It does not assert that any term vanishes.
Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Preorder.Finite

/-! OEIS A085928: refutation of eventual zero under the stated recurrence.
No claim is made about whether any single term in the orbit is zero. -/

namespace A085928

/-- Decimal digits, least significant first, with zero encoded as the single digit 0. -/
def digits10 (n : ℕ) : List ℕ :=
  if n = 0 then [0] else Nat.digits 10 n

/-- The low-to-high digits of the written concatenation of a followed by b. -/
def concatDigits (a b : ℕ) : List ℕ :=
  digits10 b ++ digits10 a

/-- The absolute difference, with zeros in the written reversal retained as digits. -/
def next (a b : ℕ) : ℕ :=
  let ds := concatDigits a b
  let x := Nat.ofDigits 10 ds
  let y := Nat.ofDigits 10 ds.reverse
  (x - y) + (y - x)

theorem next_zero_iff (a b : ℕ) :
    next a b = 0 ↔
      Nat.ofDigits 10 (concatDigits a b) = Nat.ofDigits 10 (concatDigits a b).reverse := by
  let x := Nat.ofDigits 10 (concatDigits a b)
  let y := Nat.ofDigits 10 (concatDigits a b).reverse
  change (x - y) + (y - x) = 0 ↔ x = y
  omega

/-- Reading the written concatenation agrees with shifting a by the width of b. -/
theorem concat_value (a b : ℕ) :
    Nat.ofDigits 10 (concatDigits a b) = b + 10 ^ (digits10 b).length * a := by
  have eval (n : ℕ) : Nat.ofDigits 10 (digits10 n) = n := by
    by_cases hn : n = 0 <;> simp [digits10, hn, Nat.ofDigits_digits]
  rw [concatDigits, Nat.ofDigits_append, eval, eval]

theorem next_right_zero_ne_zero {a : ℕ} (ha : a ≠ 0) : next a 0 ≠ 0 := by
  intro h
  have he := (next_zero_iff a 0).mp h
  let ds := Nat.digits 10 a
  have hds : concatDigits a 0 = 0 :: ds := by
    simp [concatDigits, digits10, ha, ds]
  rw [hds, Nat.ofDigits_cons, zero_add, Nat.ofDigits_reverse_zero_cons] at he
  have hd : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ha
  let d := ds.getLast hd
  have hd₀ : d ≠ 0 := Nat.getLast_digit_ne_zero 10 ha
  have hd₁ : d < 10 := Nat.digits_lt_base (by decide) (List.getLast_mem hd)
  have hrev : ds.reverse = d :: ds.dropLast.reverse := by
    calc
      ds.reverse = (ds.dropLast ++ [d]).reverse :=
        congrArg List.reverse (List.dropLast_append_getLast hd).symm
      _ = d :: ds.dropLast.reverse := by simp
  change 10 * Nat.ofDigits 10 ds = Nat.ofDigits 10 ds.reverse at he
  rw [hrev, Nat.ofDigits_cons] at he
  omega

/-- State n consists of the terms at OEIS indices n+1 and n+2. -/
def state : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | n + 1 =>
    let p := state n
    (p.2, next p.1 p.2)

def term (n : ℕ) : ℕ := (state n).1

theorem term_succ (n : ℕ) : term (n + 1) = (state n).2 := rfl

theorem term_recurrence (n : ℕ) :
    term (n + 2) = next (term n) (term (n + 1)) := rfl

theorem state_ne_double_zero (n : ℕ) : state n ≠ (0, 0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro h
    have hb : (state n).2 = 0 := congrArg Prod.fst h
    have hn : next (state n).1 (state n).2 = 0 := congrArg Prod.snd h
    have ha : (state n).1 ≠ 0 := by
      intro ha₀
      exact ih (Prod.ext ha₀ hb)
    rw [hb] at hn
    exact next_right_zero_ne_zero ha hn

theorem no_consecutive_zero (n : ℕ) : ¬ (term n = 0 ∧ term (n + 1) = 0) := by
  intro ⟨h₁, h₂⟩
  exact state_ne_double_zero n (Prod.ext h₁ h₂)

theorem infinitely_many_nonzero : Set.Infinite {n : ℕ | term n ≠ 0} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  by_cases h : term (N + 1) = 0
  · exact ⟨N + 2, fun h₂ => no_consecutive_zero (N + 1) ⟨h, h₂⟩, by omega⟩
  · exact ⟨N + 1, h, by omega⟩

theorem disproof : ¬ Set.Finite {n : ℕ | term n ≠ 0} :=
  infinitely_many_nonzero

#eval List.range 8 |>.map term
#print axioms disproof

end A085928
