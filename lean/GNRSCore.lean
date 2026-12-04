import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Four-variable real inequality in `lem:transport` of
24776572-gnrs-k33-l1.tex (mycotto/math, blob
91cdb47c8cadc83e492b6147e257111fa52b10a4).
Only the scalar inequality and its specified sharp example are formalized.
-/

set_option autoImplicit false

namespace GNRSCore
noncomputable section

/-- The two possible pairings, with weight one half. -/
def W (a b c e : ℝ) : ℝ := min (a + e) (b + c) / 2

/-- The transport cost in the distance-to-s coordinate. -/
def ws (a b L : ℝ) : ℝ := (min a b + |max a b - L|) / 2

/-- The transport cost in the distance-to-t coordinate. -/
def wt (c e L : ℝ) : ℝ := (min c e + |max c e - L|) / 2

/-- The exact scalar core, with every hypothesis in the requested statement.
The nonnegativity of L is retained even though the proof does not need it. -/
theorem transport_one_third
    (a b c e L : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (_hL : 0 ≤ L) (hLac : L ≤ a + c) (hLbe : L ≤ b + e) :
    W a b c e / 3 ≤ (ws a b L + wt c e L) / 2 := by
  by_cases hab : a ≤ b
  · by_cases hce : c ≤ e
    · -- Both minima are in the first column. Use L ≤ a+c.
      simp only [W, ws, wt, min_eq_left hab, max_eq_right hab,
        min_eq_left hce, max_eq_right hce]
      linarith only [min_le_left (a + e) (b + c),
        min_le_right (a + e) (b + c), le_abs_self (b - L),
        le_abs_self (e - L), abs_nonneg (b - L), abs_nonneg (e - L),
        hLac]
    · -- The two minima are in different columns: use the a+e pairing.
      have hec : e ≤ c := le_of_lt (lt_of_not_ge hce)
      simp only [W, ws, wt, min_eq_left hab, max_eq_right hab,
        min_eq_right hec, max_eq_left hec]
      linarith only [min_le_left (a + e) (b + c), ha, he,
        abs_nonneg (b - L), abs_nonneg (c - L)]
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    by_cases hce : c ≤ e
    · -- The two minima are in different columns: use the b+c pairing.
      simp only [W, ws, wt, min_eq_right hba, max_eq_left hba,
        min_eq_left hce, max_eq_right hce]
      linarith only [min_le_right (a + e) (b + c), hb, hc,
        abs_nonneg (a - L), abs_nonneg (e - L)]
    · -- Both minima are in the second column. Use L ≤ b+e.
      have hec : e ≤ c := le_of_lt (lt_of_not_ge hce)
      simp only [W, ws, wt, min_eq_right hba, max_eq_left hba,
        min_eq_right hec, max_eq_left hec]
      linarith only [min_le_left (a + e) (b + c),
        min_le_right (a + e) (b + c), le_abs_self (a - L),
        le_abs_self (c - L), abs_nonneg (a - L), abs_nonneg (c - L),
        hLbe]

/-- The proposed example satisfies all the hypotheses and gives equality.
The tuple (a,b,c,e,L) is (1,2,1,2,2). -/
theorem sharp_example :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧
    (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 1 + 1 ∧
    (2 : ℝ) ≤ 2 + 2 ∧
    W 1 2 1 2 = 3 / 2 ∧ ws 1 2 2 = 1 / 2 ∧ wt 1 2 2 = 1 / 2 ∧
    W 1 2 1 2 / 3 = (ws 1 2 2 + wt 1 2 2) / 2 := by
  norm_num [W, ws, wt, min_def, max_def]

end
end GNRSCore

-- Run the actual dependency audit after elaboration.
#print axioms GNRSCore.transport_one_third
#print axioms GNRSCore.sharp_example
