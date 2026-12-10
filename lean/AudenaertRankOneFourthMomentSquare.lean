import Mathlib

/-!
# Rank-one eighth-trace fourth-moment scalar inequality

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This file is independent of other Audenaert modules.

Set `delta = b - a^2` and `r = c - a*b`. The hypothesis says
`r^2 <= (d - b^2)*delta` with `delta > 0`.
The exact completion of squares is

  delta * (LHS - RHS)
    = 8 * ((d - b^2)*delta - r^2) + 2 * (2*r + 3*a*delta)^2,

where LHS is the requested large expression and RHS the smaller one.
-/

namespace AudenaertRankOneFourthMomentSquare

theorem rank_one_fourth_moment_square
    (a b c d : ℝ)
    (hab : a ^ 2 < b)
    (hd : b ^ 2 + (c - a * b) ^ 2 / (b - a ^ 2) ≤ d) :
    20 * b ^ 2 + 30 * a ^ 2 * b + 20 * a ^ 4 ≤
      8 * d + 24 * a * c + 12 * b ^ 2 +
        24 * a ^ 2 * b + 2 * a ^ 4 := by
  have hdelta : 0 < b - a ^ 2 := sub_pos.mpr hab
  have hfrac : (c - a * b) ^ 2 / (b - a ^ 2) ≤ d - b ^ 2 := by
    linarith only [hd]
  have hmoment : (c - a * b) ^ 2 ≤ (d - b ^ 2) * (b - a ^ 2) :=
    (div_le_iff₀ hdelta).mp hfrac
  have hgap : 0 ≤ (d - b ^ 2) * (b - a ^ 2) - (c - a * b) ^ 2 :=
    sub_nonneg.mpr hmoment
  have hsq : 0 ≤ (2 * (c - a * b) + 3 * a * (b - a ^ 2)) ^ 2 :=
    sq_nonneg _
  have hsum :
      0 ≤ 8 * ((d - b ^ 2) * (b - a ^ 2) - (c - a * b) ^ 2) +
        2 * (2 * (c - a * b) + 3 * a * (b - a ^ 2)) ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) hgap)
      (mul_nonneg (by norm_num) hsq)
  have hsquare :
      (b - a ^ 2) *
        ((8 * d + 24 * a * c + 12 * b ^ 2 + 24 * a ^ 2 * b + 2 * a ^ 4) -
         (20 * b ^ 2 + 30 * a ^ 2 * b + 20 * a ^ 4)) =
        8 * ((d - b ^ 2) * (b - a ^ 2) - (c - a * b) ^ 2) +
          2 * (2 * (c - a * b) + 3 * a * (b - a ^ 2)) ^ 2 := by
    ring
  have hprod :
      0 ≤ (b - a ^ 2) *
        ((8 * d + 24 * a * c + 12 * b ^ 2 + 24 * a ^ 2 * b + 2 * a ^ 4) -
         (20 * b ^ 2 + 30 * a ^ 2 * b + 20 * a ^ 4)) := by
    rw [hsquare]
    exact hsum
  have hdiff :
      0 ≤ (8 * d + 24 * a * c + 12 * b ^ 2 + 24 * a ^ 2 * b + 2 * a ^ 4) -
        (20 * b ^ 2 + 30 * a ^ 2 * b + 20 * a ^ 4) := by
    by_contra hn
    have hlt :
        (8 * d + 24 * a * c + 12 * b ^ 2 + 24 * a ^ 2 * b + 2 * a ^ 4) -
          (20 * b ^ 2 + 30 * a ^ 2 * b + 20 * a ^ 4) < 0 :=
      lt_of_not_ge hn
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hdelta hlt)
  exact sub_nonneg.mp hdiff

#print axioms AudenaertRankOneFourthMomentSquare.rank_one_fourth_moment_square
