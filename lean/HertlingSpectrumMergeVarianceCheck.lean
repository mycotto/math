import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance decomposition for concatenated real spectra

Target environment:
* Lean 4.33.1
* Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

Lists preserve multiplicities. Variance is population variance (division by
length, not length minus one). The theorem requires both lists to be nonempty.
This file proves an algebraic identity only, not a spectral variance bound.
Compilation and the kernel axiom audit have not been run in the delivery
container, which has no Lean toolchain installed.
-/

namespace HertlingSpectrumMergeVariance

noncomputable section

/-- Arithmetic mean of a list, with the usual totalized real division. -/
def mean (S : List ℝ) : ℝ :=
  S.sum / (S.length : ℝ)

/-- Unnormalized sum of squared deviations about a given center. -/
def centeredSqSum (S : List ℝ) (a : ℝ) : ℝ :=
  (S.map (fun x => (x - a) ^ 2)).sum

/-- Population variance: divide by the number of entries, including repeats. -/
def populationVariance (S : List ℝ) : ℝ :=
  centeredSqSum S (mean S) / (S.length : ℝ)

/-- The fraction of the concatenated list contributed by its first list. -/
def mergeWeight (S T : List ℝ) : ℝ :=
  (S.length : ℝ) / ((S.length : ℝ) + (T.length : ℝ))

private theorem length_real_pos (S : List ℝ) (hS : S ≠ []) :
    0 < (S.length : ℝ) := by
  cases S with
  | nil => exact (hS rfl).elim
  | cons x xs =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    positivity

private theorem length_mul_mean (S : List ℝ) (hS : S ≠ []) :
    (S.length : ℝ) * mean S = S.sum := by
  have hn : (S.length : ℝ) ≠ 0 := ne_of_gt (length_real_pos S hS)
  unfold mean
  field_simp [hn] <;> ring

/-- Change of center for squared deviations, retaining the linear term.
    This identity also holds for the empty list. -/
theorem centeredSqSum_shift (S : List ℝ) (a b : ℝ) :
    centeredSqSum S a =
      centeredSqSum S b +
        2 * (b - a) * (S.sum - (S.length : ℝ) * b) +
        (S.length : ℝ) * (b - a) ^ 2 := by
  induction S with
  | nil => simp [centeredSqSum]
  | cons x xs ih =>
    simp only [centeredSqSum, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, Nat.cast_succ] at ih ⊢
    rw [ih]
    ring

/-- Centering at the mean eliminates the linear term exactly. -/
theorem centeredSqSum_at_mean (S : List ℝ) (hS : S ≠ []) (a : ℝ) :
    centeredSqSum S a =
      centeredSqSum S (mean S) +
        (S.length : ℝ) * (mean S - a) ^ 2 := by
  rw [centeredSqSum_shift S a (mean S), length_mul_mean S hS, sub_self]
  ring

/-- Concatenation adds the two unnormalized deviation sums. -/
theorem centeredSqSum_append (S T : List ℝ) (a : ℝ) :
    centeredSqSum (S ++ T) a = centeredSqSum S a + centeredSqSum T a := by
  simp [centeredSqSum, List.map_append, List.sum_append]

private theorem length_append_real (S T : List ℝ) :
    ((S ++ T).length : ℝ) = (S.length : ℝ) + (T.length : ℝ) := by
  simp only [List.length_append, Nat.cast_add]

/-- The mean of the concatenation is the length-weighted mean. -/
theorem mean_append (S T : List ℝ) (hS : S ≠ []) (hT : T ≠ []) :
    mean (S ++ T) =
      ((S.length : ℝ) * mean S + (T.length : ℝ) * mean T) /
        ((S.length : ℝ) + (T.length : ℝ)) := by
  rw [length_mul_mean S hS, length_mul_mean T hT]
  simp only [mean, List.sum_append, length_append_real]

/-- Scalar algebra for the between-group term. All denominators are nonzero. -/
private theorem weightedVariance_algebra
    (n m u v A B : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) (hnm : n + m ≠ 0) :
    ((A + n * (u - (n * u + m * v) / (n + m)) ^ 2) +
      (B + m * (v - (n * u + m * v) / (n + m)) ^ 2)) / (n + m) =
      (n / (n + m)) * (A / n) +
        (1 - n / (n + m)) * (B / m) +
        (n / (n + m)) * (1 - n / (n + m)) * (u - v) ^ 2 := by
  field_simp [hn, hm, hnm] <;> ring

/-- Population variance of the concatenation of two nonempty real lists.
    Here `mergeWeight S T = |S| / (|S| + |T|)`.
    No assumptions on order, distinctness, or spectral origin are imposed. -/
theorem populationVariance_append (S T : List ℝ) (hS : S ≠ []) (hT : T ≠ []) :
    populationVariance (S ++ T) =
      mergeWeight S T * populationVariance S +
        (1 - mergeWeight S T) * populationVariance T +
        mergeWeight S T * (1 - mergeWeight S T) * (mean S - mean T) ^ 2 := by
  have hn : 0 < (S.length : ℝ) := length_real_pos S hS
  have hm : 0 < (T.length : ℝ) := length_real_pos T hT
  unfold populationVariance mergeWeight
  rw [centeredSqSum_append S T (mean (S ++ T)),
    centeredSqSum_at_mean S hS (mean (S ++ T)),
    centeredSqSum_at_mean T hT (mean (S ++ T)),
    length_append_real S T, mean_append S T hS hT]
  exact weightedVariance_algebra (S.length : ℝ) (T.length : ℝ)
    (mean S) (mean T) (centeredSqSum S (mean S)) (centeredSqSum T (mean T))
    (ne_of_gt hn) (ne_of_gt hm) (ne_of_gt (add_pos hn hm))

end

end HertlingSpectrumMergeVariance

#print axioms HertlingSpectrumMergeVariance.centeredSqSum_shift
#print axioms HertlingSpectrumMergeVariance.centeredSqSum_at_mean
#print axioms HertlingSpectrumMergeVariance.mean_append
#print axioms HertlingSpectrumMergeVariance.populationVariance_append
