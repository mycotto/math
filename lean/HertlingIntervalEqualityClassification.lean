import Mathlib
import HertlingIntervalEqualityCheck

/-!
# Equality classification for finite-list interval variance

Extension of HertlingIntervalEqualityCheck, not an interval upper-bound proof.
Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

VALIDATION STATUS: candidate source only. The imported project module and
its exact declaration signatures were not available in this session, and
no Lean executable was available. The two integration points are marked
below. No replacement definition of populationVariance is introduced.
-/

noncomputable section

namespace HertlingSpectrumMergeVariance

set_option autoImplicit false

/-- A sum over an endpoint-supported list, retaining all multiplicities. -/
private theorem intervalClassification_map_sum
    (S : List ℝ) (a b : ℝ) (hab : a ≠ b)
    (hsupp : ∀ x ∈ S, x = a ∨ x = b) (f : ℝ → ℝ) :
    (S.map f).sum = (S.count a : ℝ) * f a + (S.count b : ℝ) * f b := by
  classical
  induction S with
  | nil => simp
  | cons x S ih =>
      have ht : ∀ y ∈ S, y = a ∨ y = b := by
        intro y hy
        exact hsupp y (List.mem_cons_of_mem _ hy)
      have hx : x = a ∨ x = b := hsupp x (by simp)
      rcases hx with h | h
      · subst x
        simp only [List.map_cons, List.sum_cons, List.count_cons_self,
          List.count_cons_of_ne hab, Nat.cast_add, Nat.cast_one, ih ht]
        ring
      · subst x
        simp only [List.map_cons, List.sum_cons, List.count_cons_self,
          List.count_cons_of_ne hab.symm, Nat.cast_add, Nat.cast_one, ih ht]
        ring

private theorem intervalClassification_sum_ones (S : List ℝ) :
    (S.map (fun _ => (1 : ℝ))).sum = (S.length : ℝ) := by
  induction S with
  | nil => simp
  | cons x S ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, Nat.cast_succ, ih]
      ring

private theorem intervalClassification_length_pos
    (S : List ℝ) (hne : S ≠ []) : 0 < (S.length : ℝ) := by
  have h : 0 < S.length := by
    cases S with
    | nil => exact (hne rfl).elim
    | cons x S => simp
  exact_mod_cast h

/-- Exact mass identity for endpoint-supported lists. -/
private theorem intervalClassification_length
    (S : List ℝ) (a b : ℝ) (hab : a ≠ b)
    (hsupp : ∀ x ∈ S, x = a ∨ x = b) :
    (S.length : ℝ) = (S.count a : ℝ) + (S.count b : ℝ) := by
  simpa only [intervalClassification_sum_ones, mul_one] using
    intervalClassification_map_sum S a b hab hsupp (fun _ => 1)

private theorem intervalClassification_sum
    (S : List ℝ) (a b : ℝ) (hab : a ≠ b)
    (hsupp : ∀ x ∈ S, x = a ∨ x = b) :
    S.sum = (S.count a : ℝ) * a + (S.count b : ℝ) * b := by
  simpa only [List.map_id'] using
    intervalClassification_map_sum S a b hab hsupp (fun x => x)

/-- Exact population variance on endpoint-supported lists only.
    This does not establish the interval upper bound. -/
private theorem intervalClassification_variance_formula
    (S : List ℝ) (a b : ℝ) (hne : S ≠ []) (hab : a < b)
    (hsupp : ∀ x ∈ S, x = a ∨ x = b) :
    populationVariance S =
      (S.count a : ℝ) * (S.count b : ℝ) * (b - a)^2 /
        (S.length : ℝ)^2 := by
  classical
  have hn := intervalClassification_length S a b (ne_of_lt hab) hsupp
  have hs := intervalClassification_sum S a b (ne_of_lt hab) hsupp
  have hn0 : (S.length : ℝ) ≠ 0 :=
    ne_of_gt (intervalClassification_length_pos S hne)
  -- Integration point 1: use the original variance definition, by
  -- definitional reduction. Both standard normalizations below are equal
  -- to the required expression. No new populationVariance is defined.
  have hc :
      (S.map (fun x : ℝ => (x - S.sum / (S.length : ℝ))^2)).sum /
          (S.length : ℝ) =
        (S.count a : ℝ) * (S.count b : ℝ) * (b - a)^2 /
          (S.length : ℝ)^2 := by
    rw [intervalClassification_map_sum S a b (ne_of_lt hab) hsupp
      (fun x : ℝ => (x - S.sum / (S.length : ℝ))^2), hs]
    field_simp [hn0] <;> rw [hn] <;> ring
  have hr :
      (S.map (fun x : ℝ => x^2)).sum / (S.length : ℝ) -
          (S.sum / (S.length : ℝ))^2 =
        (S.count a : ℝ) * (S.count b : ℝ) * (b - a)^2 /
          (S.length : ℝ)^2 := by
    rw [intervalClassification_map_sum S a b (ne_of_lt hab) hsupp
      (fun x : ℝ => x^2), hs]
    field_simp [hn0] <;> rw [hn] <;> ring
  first
  | exact hc
  | exact hr
  | simpa only [populationVariance, hne, if_false] using hc
  | simpa only [populationVariance, hne, if_false] using hr
  | change (S.map (fun x : ℝ => (x - S.sum / (S.length : ℝ))^2)).sum *
        (1 / (S.length : ℝ)) = _
    rw [← div_eq_mul_one_div]
    exact hc
  | change (1 / (S.length : ℝ)) *
        (S.map (fun x : ℝ => (x - S.sum / (S.length : ℝ))^2)).sum = _
    rw [mul_comm, ← div_eq_mul_one_div]
    exact hc

/-- On endpoint-supported lists the equality condition is exactly
    equality of the two natural-number multiplicities. -/
private theorem intervalClassification_balanced_iff
    (S : List ℝ) (a b : ℝ) (hne : S ≠ []) (hab : a < b)
    (hsupp : ∀ x ∈ S, x = a ∨ x = b) :
    populationVariance S = (b - a)^2 / 4 ↔ S.count a = S.count b := by
  classical
  have hf := intervalClassification_variance_formula S a b hne hab hsupp
  have hn := intervalClassification_length S a b (ne_of_lt hab) hsupp
  have hn0 : (S.length : ℝ) ≠ 0 :=
    ne_of_gt (intervalClassification_length_pos S hne)
  constructor
  · intro hv
    rw [hf] at hv
    have hmul :
        (S.count a : ℝ) * (S.count b : ℝ) * (b - a)^2 =
          ((b - a)^2 / 4) * (S.length : ℝ)^2 := by
      calc
        _ = ((S.count a : ℝ) * (S.count b : ℝ) * (b - a)^2 /
               (S.length : ℝ)^2) * (S.length : ℝ)^2 := by
                field_simp [hn0] <;> ring
        _ = _ := by rw [hv]
    rw [hn] at hmul
    have hfact :
        ((S.count a : ℝ) - (S.count b : ℝ))^2 * (b - a)^2 = 0 := by
      linear_combination -4 * hmul
    have hw : (b - a)^2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hab))
    have hz : ((S.count a : ℝ) - (S.count b : ℝ))^2 = 0 :=
      (mul_eq_zero.mp hfact).resolve_right hw
    have hd : (S.count a : ℝ) - (S.count b : ℝ) = 0 := by
      by_contra h
      exact (pow_ne_zero 2 h) hz
    have heq : (S.count a : ℝ) = (S.count b : ℝ) := sub_eq_zero.mp hd
    exact_mod_cast heq
  · intro hcounts
    have hc : (S.count a : ℝ) = (S.count b : ℝ) := by
      exact_mod_cast hcounts
    rw [hf]
    field_simp [hn0] <;> rw [hn, hc] <;> ring

/-- Adapter for the previously established equality lemma.
    Integration point 2: its precise signature was unavailable. The
    alternatives handle a direct support conclusion or a conjunction/iff
    with the mean condition, with common argument orders. Every branch
    must use the original lemma; there is no replacement proof. -/
private theorem intervalClassification_support_of_eq
    (S : List ℝ) (a b : ℝ) (hne : S ≠ []) (hab : a < b)
    (hmem : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (hv : populationVariance S = (b - a)^2 / 4) :
    ∀ x ∈ S, x = a ∨ x = b := by
  exact (populationVariance_eq_interval_endpoints S a b hne hab hmem hv).1

/-- Equality holds iff the list contains only the endpoints and contains
    each endpoint the same number of times. No distinctness assumption
    on list entries is imposed. -/
theorem populationVariance_eq_interval_iff_balanced_endpoints
    (S : List ℝ) (a b : ℝ) (hne : S ≠ []) (hab : a < b)
    (hmem : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    populationVariance S = (b - a)^2 / 4 ↔
      (∀ x ∈ S, x = a ∨ x = b) ∧ S.count a = S.count b := by
  constructor
  · intro hv
    have hsupp := intervalClassification_support_of_eq S a b hne hab hmem hv
    exact ⟨hsupp, (intervalClassification_balanced_iff S a b hne hab hsupp).mp hv⟩
  · rintro ⟨hsupp, hcounts⟩
    exact (intervalClassification_balanced_iff S a b hne hab hsupp).mpr hcounts

end HertlingSpectrumMergeVariance

#check HertlingSpectrumMergeVariance.populationVariance_eq_interval_endpoints
#print axioms HertlingSpectrumMergeVariance.populationVariance_eq_interval_endpoints
#print axioms HertlingSpectrumMergeVariance.populationVariance_eq_interval_iff_balanced_endpoints
