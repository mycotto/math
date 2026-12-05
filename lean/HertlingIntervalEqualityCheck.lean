import HertlingSpectrumIntervalVariance

/-!
Equality rigidity for the population-variance interval estimate.
Only the forward implication is stated. No spectral geometry is used.

Integration status: candidate against the requested existing modules;
their source files and the pinned Lean toolchain were unavailable in the
current environment. In particular, the mean-identity lookup below must
be elaborated against the original modules before this file is accepted.
-/

namespace HertlingSpectrumMergeVariance

open HertlingSpectrumMergeVariance

-- Pure list algebra; this is not an interval variance estimate.
private theorem equality_sum_sub_const (S : List ℝ) (m : ℝ) :
    (S.map (fun x => x - m)).sum = S.sum - (S.length : ℝ) * m := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ, Nat.cast_add, Nat.cast_one, ih]
    ring

-- Expand the two summands before using the existing mean identity.
private theorem equality_sum_sq_add_gap (S : List ℝ) (a b m : ℝ) :
    (S.map (fun x => (x - m)^2)).sum +
        (S.map (fun x => (x - a) * (b - x))).sum =
      (a + b - 2 * m) * S.sum + (S.length : ℝ) * (m^2 - a*b) := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((xs.map (fun y => (y - m)^2)).sum +
            (xs.map (fun y => (y - a) * (b - y))).sum) +
            ((x - m)^2 + (x - a) * (b - x)) := by ring
      _ = _ := by rw [ih]; ring

-- A nonnegative list sum can vanish only term by term.
private theorem equality_nonneg_sum (S : List ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ (S.map f).sum ∧
      ((S.map f).sum = 0 → ∀ x ∈ S, f x = 0) := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ f x := hf x (by simp)
    have ht := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg hx ht.1, ?_⟩
    intro hz y hy
    rcases List.mem_cons.mp hy with hy | hy
    · subst y
      linarith only [hz, ht.1, hx]
    · have htail : (xs.map f).sum = 0 := by
        linarith only [hz, hx, ht.1]
      exact ht.2 htail y hy

set_option maxHeartbeats 2000000 in
/-- Equality in the already established interval population-variance bound
forces endpoint support and midpoint mean. The spectrum is a list, so all
multiplicities are retained. -/
theorem populationVariance_eq_interval_endpoints
    (S : List ℝ) (a b : ℝ) (hS : S ≠ []) (hab : a < b)
    (hmem : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (heq : populationVariance S = (b - a)^2 / 4) :
    (∀ x ∈ S, x = a ∨ x = b) ∧ mean S = (a + b) / 2 := by
  have hnNat : 0 < S.length := by
    cases S with
    | nil => exact (hS rfl).elim
    | cons x xs => simp
  have hn : 0 < (S.length : ℝ) := by exact_mod_cast hnNat
  -- Reuse the established upper bound, rather than proving another one.
  have hbound : populationVariance S ≤ (b - a)^2 / 4 := populationVariance_le_interval S hS a b hmem
  have hv : populationVariance S = (b - a)^2 / 4 :=
    le_antisymm hbound heq.ge
  have hm : S.sum = (S.length : ℝ) * mean S := by
    have h := (eq_div_iff (ne_of_gt hn)).1 (show mean S = S.sum / (S.length : ℝ) from rfl)
    simpa only [mul_comm] using h.symm
  have hdiv : (S.map (fun x => (x - mean S)^2)).sum /
      (S.length : ℝ) = (b - a)^2 / 4 := hv
  have hsq : (S.map (fun x => (x - mean S)^2)).sum =
      (S.length : ℝ) * ((b - a)^2 / 4) := by
    have h := (div_eq_iff (ne_of_gt hn)).mp hdiv
    simpa only [mul_comm] using h
  -- Equality makes the two nonnegative defects sum to zero.
  have hbalance :
      (S.length : ℝ) * (mean S - (a+b)/2)^2 +
        (S.map (fun x => (x-a)*(b-x))).sum = 0 := by
    have h := equality_sum_sq_add_gap S a b (mean S)
    rw [hsq, hm] at h
    nlinarith only [h]
  have hgap := equality_nonneg_sum S (fun x => (x-a)*(b-x))
    (fun x hx => mul_nonneg (sub_nonneg.mpr (hmem x hx).1)
      (sub_nonneg.mpr (hmem x hx).2))
  have hc : 0 ≤ (S.length : ℝ) * (mean S - (a+b)/2)^2 :=
    mul_nonneg (le_of_lt hn) (sq_nonneg _)
  have hz : (S.map (fun x => (x-a)*(b-x))).sum = 0 := by
    linarith only [hbalance, hc, hgap.1]
  have hcz : (S.length : ℝ) * (mean S - (a+b)/2)^2 = 0 := by
    linarith only [hbalance, hc, hgap.1]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases mul_eq_zero.mp (hgap.2 hz x hx) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h).symm
  · have h : (mean S - (a+b)/2)^2 = 0 :=
      (mul_eq_zero.mp hcz).resolve_left (ne_of_gt hn)
    rw [pow_two] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).elim id id)

end HertlingSpectrumMergeVariance

-- Execute these commands in the pinned project to obtain kernel reports.
#print axioms HertlingSpectrumMergeVariance.populationVariance_le_interval
#print axioms HertlingSpectrumMergeVariance.populationVariance_eq_interval_endpoints
