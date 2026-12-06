import Mathlib

/-!
# Sharp fractional gap for a finite sample in [0,1]

Reference: J. L. (Jules L.) Ellis, *The Maximum Variance of a Finite
Sequence, Given Its Mean, Minimum, and Maximum*, American Mathematical
Monthly, published online 24 August 2026.
DOI: 10.1080/00029890.2026.2708352.
The bound below is the normalized gap form of the finite-sample result
(see Theorem 1 and Example 2). No novelty claim is made.

Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The proof uses actual lists, the library's `Int.fract`, and two-point
merging. The final construction has the prescribed length and sum,
with floor(S) ones, at most one interior entry, and zeros elsewhere.
-/

namespace HertlingFiniteSampleFractionalGap

noncomputable section

def phi (x : ℝ) : ℝ := x * (1 - x)

@[simp] theorem phi_zero : phi 0 = 0 := by norm_num [phi]
@[simp] theorem phi_one : phi 1 = 0 := by norm_num [phi]

/-- The endpoint x = 1 must be included even though fract 1 = 0. -/
theorem phi_fract_of_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    phi (Int.fract x) = phi x := by
  rcases lt_or_eq_of_le h1 with h | h
  · rw [Int.fract_eq_self.mpr ⟨h0, h⟩]
  · rw [h, Int.fract_one, phi_zero, phi_one]

/-- Merging two entries whose sum is at most one. -/
theorem pair_gap_le_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y ≤ 1) :
    phi x + phi y - phi (Int.fract (x + y)) = 2 * x * y := by
  rw [phi_fract_of_unit (add_nonneg hx hy) h]
  unfold phi
  ring

/-- Merging two unit-interval entries whose sum is at least one. -/
theorem pair_gap_ge_one (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1)
    (h : 1 ≤ x + y) :
    phi x + phi y - phi (Int.fract (x + y)) =
      2 * (1 - x) * (1 - y) := by
  have h0 : 0 ≤ x + y - 1 := sub_nonneg.mpr h
  have h1 : x + y - 1 ≤ 1 := by linarith
  have hf : phi (Int.fract (x + y)) = phi (x + y - 1) := by
    calc
      phi (Int.fract (x + y)) = phi (Int.fract (x + y - 1)) :=
        congrArg phi (Int.fract_sub_one (x + y)).symm
      _ = phi (x + y - 1) := phi_fract_of_unit h0 h1
  rw [hf]
  unfold phi
  ring

/-- The two-point inequality in the closed unit interval. -/
theorem phi_fract_add_le (x y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    phi (Int.fract (x + y)) ≤ phi x + phi y := by
  by_cases h : x + y ≤ 1
  · have hgap := pair_gap_le_one x y hx.1 hy.1 h
    have hp : 0 ≤ 2 * x * y :=
      mul_nonneg (mul_nonneg (by norm_num) hx.1) hy.1
    apply sub_nonneg.mp
    rw [hgap]
    exact hp
  · have hge : 1 ≤ x + y := (lt_of_not_ge h).le
    have hgap := pair_gap_ge_one x y hx.2 hy.2 hge
    have hp : 0 ≤ 2 * (1 - x) * (1 - y) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))
        (sub_nonneg.mpr hy.2)
    apply sub_nonneg.mp
    rw [hgap]
    exact hp

/-- Integer parts of the tail sum do not affect the next fractional part. -/
theorem fract_add_fract_right (x s : ℝ) :
    Int.fract (x + s) = Int.fract (x + Int.fract s) := by
  have hs : x + s = (x + Int.fract s) + (Int.floor s : ℝ) := by
    linarith only [Int.floor_add_fract s]
  calc
    Int.fract (x + s) =
        Int.fract ((x + Int.fract s) + (Int.floor s : ℝ)) := congrArg Int.fract hs
    _ = Int.fract (x + Int.fract s) :=
      Int.fract_add_intCast (x + Int.fract s) (Int.floor s)

/-- Main finite-sample fractional gap, including the empty list. -/
theorem finite_sample_fractional_gap (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    phi (Int.fract xs.sum) ≤ (xs.map phi).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : 0 ≤ x ∧ x ≤ 1 := hxs x (by simp)
      have ht : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := by
        intro y hy
        exact hxs y (List.mem_cons_of_mem x hy)
      have hf : 0 ≤ Int.fract xs.sum ∧ Int.fract xs.sum ≤ 1 :=
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      simp only [List.sum_cons, List.map_cons]
      calc
        phi (Int.fract (x + xs.sum)) =
            phi (Int.fract (x + Int.fract xs.sum)) :=
          congrArg phi (fract_add_fract_right x xs.sum)
        _ ≤ phi x + phi (Int.fract xs.sum) :=
          phi_fract_add_le x (Int.fract xs.sum) hx hf
        _ ≤ phi x + (xs.map phi).sum := by linarith only [ih ht]

/-- A small explicit summation lemma for constant real lists. -/
private theorem sum_replicate_real (n : ℕ) (x : ℝ) :
    (List.replicate n x).sum = (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.sum_cons, ih, Nat.cast_succ]
      ring

/-- Explicit fixed-length extremizing sample. In the integer case the middle
    list is empty, including when S = n or n = 0. -/
def sharpSample (n : ℕ) (S : ℝ) : List ℝ :=
  let k := (Int.floor S).toNat
  let r := Int.fract S
  List.replicate k 1 ++ (if r = 0 then [] else [r]) ++
    List.replicate (n - k - (if r = 0 then 0 else 1)) 0

/-- The explicit sample has length n, entries in [0,1], sum S, and attains
    the lower bound. The middle singleton, if present, lies in (0,1). -/
theorem sharpSample_spec (n : ℕ) (S : ℝ) (hS0 : 0 ≤ S) (hSn : S ≤ (n : ℝ)) :
    (sharpSample n S).length = n ∧
    (∀ x ∈ sharpSample n S, 0 ≤ x ∧ x ≤ 1) ∧
    (sharpSample n S).sum = S ∧
    ((sharpSample n S).map phi).sum = phi (Int.fract S) := by
  let k : ℕ := (Int.floor S).toNat
  let r : ℝ := Int.fract S
  have hkInt : (k : ℤ) = Int.floor S :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hS0)
  have hkReal : (k : ℝ) = (Int.floor S : ℝ) := by
    calc
      (k : ℝ) = ((k : ℤ) : ℝ) := by simp
      _ = (Int.floor S : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hkInt
  have hkr : (k : ℝ) + r = S := by
    rw [hkReal]
    exact Int.floor_add_fract S
  have hr0 : 0 ≤ r := Int.fract_nonneg S
  have hr1 : r < 1 := Int.fract_lt_one S
  have hk : k ≤ n := by
    have h : (k : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h
  by_cases hz : r = 0
  · have hsample : sharpSample n S =
        List.replicate k (1 : ℝ) ++ List.replicate (n - k) 0 := by
      change List.replicate k (1 : ℝ) ++ (if r = 0 then [] else [r]) ++
          List.replicate (n - k - (if r = 0 then 0 else 1)) 0 =
        List.replicate k 1 ++ List.replicate (n - k) 0
      simp [hz]
    rw [hsample]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have h : x = 1 := List.eq_of_mem_replicate hx
        rw [h]
        norm_num
      · have h : x = 0 := List.eq_of_mem_replicate hx
        rw [h]
        norm_num
    · simp only [List.sum_append, sum_replicate_real, mul_one, mul_zero, add_zero]
      linarith only [hkr, hz]
    · have hf : Int.fract S = 0 := hz
      simp only [List.map_append, List.map_replicate, List.sum_append,
        sum_replicate_real, phi_zero, phi_one, mul_zero, add_zero, hf]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hz)
    have hkn : k < n := by
      have h : (k : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast h
    have hsample : sharpSample n S =
        List.replicate k (1 : ℝ) ++ [r] ++ List.replicate (n - k - 1) 0 := by
      change List.replicate k (1 : ℝ) ++ (if r = 0 then [] else [r]) ++
          List.replicate (n - k - (if r = 0 then 0 else 1)) 0 =
        List.replicate k 1 ++ [r] ++ List.replicate (n - k - 1) 0
      simp [hz]
    rw [hsample]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_singleton, or_assoc] at hx
      rcases hx with hx | hx | hx
      · have h : x = 1 := List.eq_of_mem_replicate hx
        rw [h]
        norm_num
      · rw [hx]
        exact ⟨hr0, hr1.le⟩
      · have h : x = 0 := List.eq_of_mem_replicate hx
        rw [h]
        norm_num
    · simpa only [List.sum_append, List.sum_cons, List.sum_nil, sum_replicate_real,
        mul_one, mul_zero, add_zero] using hkr
    · simpa only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, sum_replicate_real,
        phi_zero, phi_one, mul_zero, zero_add, add_zero] using
        (show phi r = phi (Int.fract S) from rfl)

/-- Attainment of the bound by a list having the explicit extremal shape. -/
theorem finite_sample_fractional_gap_attained (n : ℕ) (S : ℝ)
    (hS0 : 0 ≤ S) (hSn : S ≤ (n : ℝ)) :
    ∃ xs : List ℝ, xs.length = n ∧ (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) ∧
      xs.sum = S ∧ (xs.map phi).sum = phi (Int.fract xs.sum) := by
  obtain ⟨hl, hu, hs, hg⟩ := sharpSample_spec n S hS0 hSn
  refine ⟨sharpSample n S, hl, hu, hs, ?_⟩
  rw [hs]
  exact hg

end

end HertlingFiniteSampleFractionalGap

#print axioms HertlingFiniteSampleFractionalGap.pair_gap_le_one
#print axioms HertlingFiniteSampleFractionalGap.pair_gap_ge_one
#print axioms HertlingFiniteSampleFractionalGap.finite_sample_fractional_gap
#print axioms HertlingFiniteSampleFractionalGap.sharpSample_spec
#print axioms HertlingFiniteSampleFractionalGap.finite_sample_fractional_gap_attained
