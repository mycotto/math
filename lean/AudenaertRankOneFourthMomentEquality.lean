import AudenaertRankOneFourthMomentSquare

/-!
# Rank-one fourth-moment scalar equality criterion

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

This module imports the previous scalar lower bound.  It establishes only
its equality criterion when the right-hand side is `20 * b ^ 2`.
No matrix or other Schatten-exponent assertion is made.
-/

namespace AudenaertRankOneFourthMomentEquality

/-- Under the strict variance and fourth-moment constraints, equality with
`20 * b ^ 2` occurs precisely when `a = 0`, `c = 0`, `d = b ^ 2`. -/
theorem rank_one_fourth_moment_equality
    (a b c d : ℝ)
    (hab : a ^ 2 < b)
    (hd : b ^ 2 + (c - a * b) ^ 2 / (b - a ^ 2) ≤ d) :
    (8 * d + 24 * a * c + 12 * b ^ 2 + 24 * a ^ 2 * b + 2 * a ^ 4 =
        20 * b ^ 2) ↔ (a = 0 ∧ c = 0 ∧ d = b ^ 2) := by
  constructor
  · intro heq
    have hb : 0 < b := lt_of_le_of_lt (sq_nonneg a) hab
    have hbound :=
      AudenaertRankOneFourthMomentSquare.rank_one_fourth_moment_square
        a b c d hab hd
    have hsum : 30 * a ^ 2 * b + 20 * a ^ 4 ≤ 0 := by
      linarith only [hbound, heq]
    have ha : a = 0 := by
      by_contra ha0
      have hprod : 0 < a ^ 2 * b :=
        mul_pos (sq_pos_of_ne_zero ha0) hb
      have hfour : 0 ≤ a ^ 4 := by positivity
      linarith only [hsum, hprod, hfour]
    have heq0 : 8 * d + 12 * b ^ 2 = 20 * b ^ 2 := by
      simpa [ha] using heq
    have hdb : d = b ^ 2 := by
      linarith only [heq0]
    have hd0 : b ^ 2 + c ^ 2 / b ≤ b ^ 2 := by
      simpa [ha, hdb] using hd
    have hfrac : c ^ 2 / b ≤ 0 := by
      linarith only [hd0]
    have hcsq : c ^ 2 ≤ 0 := by
      simpa using (div_le_iff₀ hb).mp hfrac
    have hc : c = 0 := by
      nlinarith only [hcsq, sq_nonneg c]
    exact ⟨ha, hc, hdb⟩
  · rintro ⟨ha, hc, hdb⟩
    rw [ha, hc, hdb]
    ring

#print axioms AudenaertRankOneFourthMomentEquality.rank_one_fourth_moment_equality
