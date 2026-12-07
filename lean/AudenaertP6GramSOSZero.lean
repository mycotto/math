import AudenaertP6CommutingGramSOS

/-!
# Audenaert p = 6: exact zero criterion for the Gram SOS

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Uses the actual `trace_fourth_word_gram_sos` of
`AudenaertP6CommutingGramSOS` and the existing `AudenaertP4.frobeniusSq`.
The result is for arbitrary square complex X and Hermitian Y, on every
finite index type, including the empty type. It asserts no equality
criterion for the full PSD sixth-trace excess.

Validation: source-level construction. Lean/Lake is absent in the delivery
container; the pinned toolchain could not be downloaded (DNS failure).
The compilation and kernel axiom audit have not been completed here.
In the pinned project, run:
  lake env lean AudenaertP6GramSOSZero.lean
with the previously verified imported modules on the Lean search path.
-/

open scoped BigOperators Matrix

namespace AudenaertP6GramSOSZero

noncomputable section

open AudenaertP4 (frobeniusSq frobeniusSq_nonneg)
open AudenaertP6CommutingGramSOS
  (leftMul rightMul leftPlusRight leftMinusRight trace_fourth_word_gram_sos)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual entrywise Frobenius square vanishes exactly at the zero matrix. -/
theorem frobeniusSq_eq_zero_iff (M : Matrix ι ι ℂ) :
    frobeniusSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    unfold frobeniusSq at h
    apply Matrix.ext
    intro i j
    have hrow : ∑ k : ι, Complex.normSq (M i k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun a : ι => ∑ k : ι, Complex.normSq (M a k))
        (fun a _ => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg (M a k)))).mp
        h i (Finset.mem_univ i)
    have hij : Complex.normSq (M i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun k : ι => Complex.normSq (M i k))
        (fun k _ => Complex.normSq_nonneg (M i k))).mp
        hrow j (Finset.mem_univ j)
    simpa only [Matrix.zero_apply] using Complex.normSq_eq_zero.mp hij
  · rintro rfl
    simp [frobeniusSq, Complex.normSq_zero]

/-- The three actual multiplication combinations have no nontrivial common
    zero in the variables U,V,W.  Eliminate entrywise, without commuting
    any matrices or relying on a matrix inverse. -/
private theorem three_combinations_eq_zero_iff (U V W : Matrix ι ι ℂ) :
    (U + V + V + W = 0 ∧ U - W = 0 ∧ U - V - V + W = 0) ↔
      (U = 0 ∧ V = 0 ∧ W = 0) := by
  constructor
  · rintro ⟨hp, hm, hn⟩
    have hentry (i j : ι) : U i j = 0 ∧ V i j = 0 ∧ W i j = 0 := by
      have hp' : U i j + V i j + V i j + W i j = 0 := by
        simpa only [Matrix.add_apply, Matrix.zero_apply] using
          congrArg (fun M : Matrix ι ι ℂ => M i j) hp
      have hm' : U i j - W i j = 0 := by
        simpa only [Matrix.sub_apply, Matrix.zero_apply] using
          congrArg (fun M : Matrix ι ι ℂ => M i j) hm
      have hn' : U i j - V i j - V i j + W i j = 0 := by
        simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] using
          congrArg (fun M : Matrix ι ι ℂ => M i j) hn
      have hu : (4 : ℂ) * U i j = 0 := by
        linear_combination hp' + hn' + 2 * hm'
      have hv : (4 : ℂ) * V i j = 0 := by
        linear_combination hp' - hn'
      have hw : (4 : ℂ) * W i j = 0 := by
        linear_combination hp' + hn' - 2 * hm'
      exact ⟨(mul_eq_zero.mp hu).resolve_left (by norm_num),
        (mul_eq_zero.mp hv).resolve_left (by norm_num),
        (mul_eq_zero.mp hw).resolve_left (by norm_num)⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.ext
      intro i j
      simpa only [Matrix.zero_apply] using (hentry i j).1
    · apply Matrix.ext
      intro i j
      simpa only [Matrix.zero_apply] using (hentry i j).2.1
    · apply Matrix.ext
      intro i j
      simpa only [Matrix.zero_apply] using (hentry i j).2.2
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- Exact zero criterion for the left side of the already verified Gram SOS.
    X is arbitrary; only Y is required to be Hermitian. -/
theorem trace_fourth_word_gram_sos_eq_zero_iff (X Y : Matrix ι ι ℂ)
    (hY : Y.IsHermitian) :
    ((3 : ℂ) * ∑ j ∈ Finset.range 5,
      Matrix.trace (Xᴴ * Y^j * X * Y^(4-j))).re = 0 ↔
      (Y^2 * X = 0 ∧ Y * X * Y = 0 ∧ X * Y^2 = 0) := by
  let U : Matrix ι ι ℂ := Y^2 * X
  let V : Matrix ι ι ℂ := Y * X * Y
  let W : Matrix ι ι ℂ := X * Y^2
  have hp : leftPlusRight Y (leftPlusRight Y X) = U + V + V + W := by
    simp only [leftPlusRight, leftMul, rightMul, U, V, W, pow_two,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] <;> abel
  have hm : leftPlusRight Y (leftMinusRight Y X) = U - W := by
    simp only [leftPlusRight, leftMinusRight, leftMul, rightMul, U, V, W,
      pow_two, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] <;> abel
  have hn : leftMinusRight Y (leftMinusRight Y X) = U - V - V + W := by
    simp only [leftMinusRight, leftMul, rightMul, U, V, W, pow_two,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] <;> abel
  rw [trace_fourth_word_gram_sos X Y hY, hp, hm, hn]
  change (3 / 16 : ℝ) *
      (5 * frobeniusSq (U + V + V + W) + 10 * frobeniusSq (U - W) +
        frobeniusSq (U - V - V + W)) = 0 ↔
      (U = 0 ∧ V = 0 ∧ W = 0)
  constructor
  · intro h
    have hp0 := frobeniusSq_nonneg (U + V + V + W)
    have hm0 := frobeniusSq_nonneg (U - W)
    have hn0 := frobeniusSq_nonneg (U - V - V + W)
    have hzp : frobeniusSq (U + V + V + W) = 0 := by
      linarith only [h, hp0, hm0, hn0]
    have hzm : frobeniusSq (U - W) = 0 := by
      linarith only [h, hp0, hm0, hn0]
    have hzn : frobeniusSq (U - V - V + W) = 0 := by
      linarith only [h, hp0, hm0, hn0]
    exact (three_combinations_eq_zero_iff U V W).mp
      ⟨(frobeniusSq_eq_zero_iff _).mp hzp,
        (frobeniusSq_eq_zero_iff _).mp hzm,
        (frobeniusSq_eq_zero_iff _).mp hzn⟩
  · intro h
    obtain ⟨hzp, hzm, hzn⟩ := (three_combinations_eq_zero_iff U V W).mpr h
    rw [hzp, hzm, hzn]
    simp [frobeniusSq, Complex.normSq_zero]

end
end AudenaertP6GramSOSZero

#print axioms AudenaertP6CommutingGramSOS.trace_fourth_word_gram_sos
#print axioms AudenaertP6GramSOSZero.frobeniusSq_eq_zero_iff
#print axioms AudenaertP6GramSOSZero.trace_fourth_word_gram_sos_eq_zero_iff
