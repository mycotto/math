import HertlingTwoGroupExtremizerRigidity

/-!
# Classification of the fixed two-group variance maximizers up to permutation

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Reference: J. L. Ellis, *The Maximum Variance of a Finite Sequence,
Given Its Mean, Minimum, and Maximum*, American Mathematical Monthly (2026).
DOI: 10.1080/00029890.2026.2708352.

We reuse the original `interiorCount`, `sharpSample`, `intervalSharpSample`,
`variance`, `twoGroupSharpVariance`, and the two-group rigidity theorem.
For a single interval, the fixed length and sum determine the number of
upper endpoints and the possible unique interior entry. The classification
uses List.Perm, so multiplicities are retained. No spectral or novelty
claim is made.
-/

namespace HertlingTwoGroupExtremizerPermutation

open HertlingUnequalSplitVariance
open HertlingFiniteSampleFractionalGap
open HertlingIntervalFractionalGap
open HertlingTwoGroupSharpVariance
open HertlingTwoGroupExtremizerRigidity

noncomputable section

private theorem sum_replicate_real (n : ℕ) (x : ℝ) :
    (List.replicate n x).sum = (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.sum_cons, ih, Nat.cast_succ]
      ring

private theorem sum_eq_of_perm {xs ys : List ℝ} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Partition an actual interval list, up to permutation, into upper
endpoints, interior entries, and lower endpoints. The middle list counts
all interior occurrences, not just distinct values. -/
private theorem interval_partition_perm (a b : ℝ) (xs : List ℝ)
    (hab : a < b) (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) :
    ∃ (k m : ℕ) (mid : List ℝ),
      xs.Perm (List.replicate k b ++ mid ++ List.replicate m a) ∧
      mid.length = interiorCount a b xs ∧
      (∀ x ∈ mid, a < x ∧ x < b) := by
  induction xs with
  | nil =>
      refine ⟨0, 0, [], ?_, ?_, ?_⟩ <;> simp [interiorCount]
  | cons x xs ih =>
      have hx := hxs x (by simp)
      have ht : ∀ y ∈ xs, a ≤ y ∧ y ≤ b := by
        intro y hy
        exact hxs y (List.mem_cons_of_mem x hy)
      obtain ⟨k, m, mid, hp, hmLen, hm⟩ := ih ht
      by_cases hxa : x = a
      · subst x
        refine ⟨k, m + 1, mid, ?_, ?_, hm⟩
        · have hperm := List.perm_cons_append_cons
            (l₁ := List.replicate k b ++ mid) (l₂ := List.replicate m a) a hp
          simpa only [List.replicate_succ] using hperm
        · simpa [interiorCount, List.filter_cons] using hmLen
      · by_cases hxb : x = b
        · subst x
          refine ⟨k + 1, m, mid, ?_, ?_, hm⟩
          · simpa only [List.replicate_succ, List.cons_append] using hp.cons b
          · simpa [interiorCount, List.filter_cons] using hmLen
        · have hxi : a < x ∧ x < b :=
            ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
          refine ⟨k, m, x :: mid, ?_, ?_, ?_⟩
          · have hp' : xs.Perm (List.replicate k b ++
                (mid ++ List.replicate m a)) := by
              simpa only [List.append_assoc] using hp
            have hperm := List.perm_cons_append_cons
              (l₁ := List.replicate k b) (l₂ := mid ++ List.replicate m a) x hp'
            simpa only [List.cons_append, List.append_assoc] using hperm
          · have he := congrArg (fun t : ℕ => t + 1) hmLen
            simpa [interiorCount, List.filter_cons, hxi] using he
          · intro y hy
            rcases List.mem_cons.mp hy with hy | hy
            · simpa only [hy] using hxi
            · exact hm y hy

/-- A single interval list of prescribed length and sum, with at most one
strictly interior coordinate, is a permutation of the ORIGINAL affine
sharp sample. In particular, this includes zero fractional remainder and
both completely saturated endpoint cases. -/
theorem interval_perm_sharpSample_of_interiorCount_le_one
    (a b : ℝ) (n : ℕ) (S : ℝ) (xs : List ℝ)
    (hab : a < b) (hlen : xs.length = n) (hsum : xs.sum = S)
    (hxs : ∀ x ∈ xs, a ≤ x ∧ x ≤ b)
    (hcount : interiorCount a b xs ≤ 1) :
    xs.Perm (intervalSharpSample a b n S) := by
  obtain ⟨k, m, mid, hp, hmLen, hm⟩ := interval_partition_perm a b xs hab hxs
  have hmidLen : mid.length ≤ 1 := by rw [hmLen]; exact hcount
  have hlen' : k + mid.length + m = n := by
    have h := hp.length_eq
    rw [hlen] at h
    simpa only [List.length_append, List.length_replicate] using h.symm
  have hsum' : (k : ℝ) * b + mid.sum + (m : ℝ) * a = S := by
    have h := sum_eq_of_perm hp
    rw [hsum] at h
    simpa only [List.sum_append, sum_replicate_real] using h.symm
  let T : ℝ := (S - (n : ℝ) * a) / (b - a)
  have hdpos : 0 < b - a := sub_pos.mpr hab
  have hd : b - a ≠ 0 := ne_of_gt hdpos
  have hB : a + (b - a) * (1 : ℝ) = b := by ring
  have hA : a + (b - a) * (0 : ℝ) = a := by ring
  cases mid with
  | nil =>
      have hkm : k + m = n := by simpa using hlen'
      have hkmR : (k : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
      have hsum0 : (k : ℝ) * b + (m : ℝ) * a = S := by simpa using hsum'
      have hT : T = (k : ℝ) := by
        dsimp only [T]
        apply (div_eq_iff hd).2
        rw [← hsum0, ← hkmR]
        ring
      have hk : (Int.floor T).toNat = k := by
        simp [hT, Int.floor_natCast]
      have hf : Int.fract T = 0 := by rw [hT, Int.fract_natCast]
      have hzeros : n - k = m := by omega
      have hunit : sharpSample n T =
          List.replicate k (1 : ℝ) ++ List.replicate m 0 := by
        simp [sharpSample, hk, hf, hzeros]
      have hsample : intervalSharpSample a b n S =
          List.replicate k b ++ List.replicate m a := by
        change affineSample a b (sharpSample n T) = _
        rw [hunit]
        simp only [affineSample, List.map_append, List.map_replicate, hB, hA]
      rw [hsample]
      simpa only [List.append_nil] using hp
  | cons x tail =>
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons y ys =>
            simp only [List.length_cons] at hmidLen <;> omega
      subst tail
      have hx : a < x ∧ x < b := hm x (by simp)
      let r : ℝ := (x - a) / (b - a)
      have hr0 : 0 < r := div_pos (sub_pos.mpr hx.1) hdpos
      have hr1 : r < 1 := by
        dsimp only [r]
        apply (div_lt_iff₀ hdpos).2
        linarith only [hx.2]
      have hkm : k + 1 + m = n := by simpa using hlen'
      have hkmR : (k : ℝ) + 1 + (m : ℝ) = (n : ℝ) := by exact_mod_cast hkm
      have hsum1 : (k : ℝ) * b + x + (m : ℝ) * a = S := by
        simpa using hsum'
      have hrD : r * (b - a) = x - a := by
        dsimp only [r]
        exact div_mul_cancel₀ _ hd
      have hT : T = (k : ℝ) + r := by
        dsimp only [T]
        apply (div_eq_iff hd).2
        rw [add_mul, hrD, ← hsum1, ← hkmR]
        ring
      have hkInt : Int.floor T = (k : ℤ) := by
        apply Int.floor_eq_iff.mpr
        rw [Int.cast_natCast, hT]
        exact ⟨by linarith only [hr0], by linarith only [hr1]⟩
      have hk : (Int.floor T).toNat = k := by simp [hkInt]
      have hf : Int.fract T = r := by
        rw [hT, Int.fract_natCast_add]
        exact Int.fract_eq_self.mpr ⟨hr0.le, hr1⟩
      have hzeros : n - k - 1 = m := by omega
      have hunit : sharpSample n T =
          List.replicate k (1 : ℝ) ++ [r] ++ List.replicate m 0 := by
        simp [sharpSample, hk, hf, ne_of_gt hr0, hzeros]
      have hX : a + (b - a) * r = x := by
        rw [mul_comm (b - a) r, hrD]
        ring
      have hsample : intervalSharpSample a b n S =
          List.replicate k b ++ [x] ++ List.replicate m a := by
        change affineSample a b (sharpSample n T) = _
        rw [hunit]
        simp only [affineSample, List.map_append, List.map_replicate,
          List.map_cons, List.map_nil, hB, hA, hX]
      rw [hsample]
      exact hp

/-- Every feasible pair attaining the existing sharp variance consists,
within each group separately, of a permutation of its original sharp
sample. The lengths and sums are those of the actual input lists. -/
theorem two_group_extremizer_permutation
    (a c b : ℝ) (nL nH : ℕ) (SL SH : ℝ) (lo hi : List ℝ)
    (hac : a < c) (hcb : c < b) (hnL : 0 < nL) (hnH : 0 < nH)
    (hlenL : lo.length = nL) (hlenH : hi.length = nH)
    (hsumL : lo.sum = SL) (hsumH : hi.sum = SH)
    (hL : ∀ x ∈ lo, a ≤ x ∧ x ≤ c)
    (hH : ∀ x ∈ hi, c ≤ x ∧ x ≤ b)
    (hmax : variance (lo ++ hi) = twoGroupSharpVariance a c b nL nH SL SH) :
    lo.Perm (intervalSharpSample a c nL SL) ∧
      hi.Perm (intervalSharpSample c b nH SH) := by
  obtain ⟨hcL, hcH⟩ := two_group_extremizer_rigidity a c b nL nH SL SH lo hi
    hac hcb hnL hnH hlenL hlenH hsumL hsumH hL hH hmax
  exact ⟨interval_perm_sharpSample_of_interiorCount_le_one a c nL SL lo
      hac hlenL hsumL hL hcL,
    interval_perm_sharpSample_of_interiorCount_le_one c b nH SH hi
      hcb hlenH hsumH hH hcH⟩

end
end HertlingTwoGroupExtremizerPermutation

#print axioms HertlingTwoGroupExtremizerPermutation.interval_perm_sharpSample_of_interiorCount_le_one
#print axioms HertlingTwoGroupExtremizerPermutation.two_group_extremizer_permutation
