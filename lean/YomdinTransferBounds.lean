import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact coarse-error comparison in §3 of DOI 10.5281/zenodo.24837418. -/
namespace YomdinTransferBounds

noncomputable def roughB (n L : ℝ) : ℝ :=
  6 * n ^ 2 + 12 * n * L + 4 * L * (L - 1)

theorem rough_estimate_of_four_le
    {n L : ℝ} (hn : 4 ≤ n) :
    ((10 : ℝ) / 3) * n * (4 * L + 5) <
      ((9 : ℝ) / 10) * roughB n L := by
  let x : ℝ := n - 4
  have hx : n = x + 4 := by
    dsimp [x]
    linarith
  have hx0 : 0 ≤ x := by
    dsimp [x]
    linarith

  have hid :
      432 * (30 *
        (((9 : ℝ) / 10) * roughB n L -
          ((10 : ℝ) / 3) * n * (4 * L + 5))) =
        (216 * L - (412 + 76 * x)) ^ 2 +
          86000 + 281248 * x + 64208 * x ^ 2 := by
    dsimp [roughB]
    rw [hx]
    ring

  have hsum :
      0 < (216 * L - (412 + 76 * x)) ^ 2 +
        86000 + 281248 * x + 64208 * x ^ 2 := by
    nlinarith [sq_nonneg (216 * L - (412 + 76 * x)), sq_nonneg x, hx0]

  have hlarge :
      0 < 432 * (30 *
        (((9 : ℝ) / 10) * roughB n L -
          ((10 : ℝ) / 3) * n * (4 * L + 5))) := by
    rw [hid]
    exact hsum

  have hgap :
      0 < 30 *
        (((9 : ℝ) / 10) * roughB n L -
          ((10 : ℝ) / 3) * n * (4 * L + 5)) := by
    nlinarith [hlarge]
  linarith

theorem rough_estimate_of_two_or_three
    {n L : ℝ} (hn : n = 2 ∨ n = 3)
    (hL4 : 4 ≤ L) :
    ((10 : ℝ) / 3) * n * (4 * L + 5) <
      ((9 : ℝ) / 10) * roughB n L := by
  have hgap :
      0 < 30 *
        (((9 : ℝ) / 10) * roughB n L -
          ((10 : ℝ) / 3) * n * (4 * L + 5)) := by
    rcases hn with h2 | h3
    · subst n
      dsimp [roughB]
      nlinarith [sq_nonneg (L - 4)]
    · subst n
      dsimp [roughB]
      nlinarith [sq_nonneg (L - 4)]
  linarith

#print axioms rough_estimate_of_four_le
#print axioms rough_estimate_of_two_or_three


open scoped BigOperators

/-- The coefficient sequence `c_j`. -/
def certificateCoeff (j : ℕ) : ℚ :=
  if j = 2 then (10 : ℚ) / 3
  else if j = 3 then (5 : ℚ) / 2
  else (13 : ℚ) / 6

/-- The sequence `t_r`. -/
def certificateTail (r : ℕ) : ℚ :=
  if r = 0 then 1
  else if r = 1 then 3
  else if r = 2 then 6
  else if r = 3 then 9
  else ((2 * r + 5 : ℕ) : ℚ)

/--
Reindex with `r = j - 2`. Thus `r` runs from `0` to `2*k-2`,
and the denominator exponent `r+1` equals `j-1`.
-/
def certificateValue (m k : ℕ) : ℚ :=
  (((m - 1 : ℕ) : ℚ) ^ 2) *
    ∑ r ∈ Finset.range (2 * k - 1),
      certificateCoeff (r + 2) *
        certificateTail (2 * k - (r + 2)) /
        (m : ℚ) ^ (r + 1)

def certificateTarget (m k : ℕ) : ℚ :=
  (9 : ℚ) / 10 *
    (6 * (((m - 1 : ℕ) : ℚ) ^ 2) +
      12 * (((m - 1 : ℕ) : ℚ) * ((k - 1 : ℕ) : ℚ)) +
      4 * ((k - 1 : ℕ) : ℚ) * (((k - 1 : ℕ) : ℚ) - 1))

theorem eight_rational_certificates :
    ((4 : ℚ) < certificateValue 3 1 ∧
        certificateValue 3 1 ≤ 5 ∧
        (5 : ℚ) < certificateTarget 3 1) ∧
    ((30 : ℚ) < certificateValue 3 2 ∧
        certificateValue 3 2 ≤ 31 ∧
        (31 : ℚ) < certificateTarget 3 2) ∧
    ((70 : ℚ) < certificateValue 3 3 ∧
        certificateValue 3 3 ≤ 71 ∧
        (71 : ℚ) < certificateTarget 3 3) ∧
    ((97 : ℚ) < certificateValue 3 4 ∧
        certificateValue 3 4 ≤ 98 ∧
        (98 : ℚ) < certificateTarget 3 4) ∧
    ((7 : ℚ) < certificateValue 4 1 ∧
        certificateValue 4 1 ≤ 8 ∧
        (8 : ℚ) < certificateTarget 4 1) ∧
    ((49 : ℚ) < certificateValue 4 2 ∧
        certificateValue 4 2 ≤ 50 ∧
        (50 : ℚ) < certificateTarget 4 2) ∧
    ((112 : ℚ) < certificateValue 4 3 ∧
        certificateValue 4 3 ≤ 113 ∧
        (113 : ℚ) < certificateTarget 4 3) ∧
    ((153 : ℚ) < certificateValue 4 4 ∧
        certificateValue 4 4 ≤ 154 ∧
        (154 : ℚ) < certificateTarget 4 4) := by
  norm_num [certificateValue, certificateCoeff, certificateTail,
    certificateTarget, Finset.sum_range_succ]

#print axioms eight_rational_certificates

end YomdinTransferBounds
