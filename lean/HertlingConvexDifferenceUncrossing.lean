import HertlingMonotoneSquaredTransport
import Mathlib.Analysis.Convex.Function

/-!
# Convex difference-cost uncrossing on actual finite lists

Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
For the crossed differences u = y₁ - x₂ and v = y₂ - x₁,
the uncrossed differences p = y₁ - x₁ and q = y₂ - x₂ have
p ∈ [u,v] and p + q = u + v. Explicit complementary convex weights
prove the inequality, including the degenerate interval u = v.
The finite-list result uses the original twoOccurrences and its
permutation lemma. Only one exchange is asserted, not global sorting
for general convex costs or a spectral realization.
-/

namespace HertlingConvexDifferenceUncrossing

open HertlingOptimalPairSpread (twoOccurrences)
open HertlingMonotoneSquaredTransport (exchange_two_occurrences_perm)

noncomputable section

/-- Two inner points with the same total as the outer endpoints have
complementary convex coefficients. No division is made when u = v. -/
theorem outer_interval_complementary_weights (u v p q : ℝ)
    (hp : u ≤ p ∧ p ≤ v) (hsum : p + q = u + v) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      s * u + t * v = p ∧ t * u + s * v = q := by
  by_cases heq : u = v
  · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · simp only [one_mul, zero_mul, add_zero]
      linarith only [hp.1, hp.2, heq]
    · simp only [zero_mul, one_mul, zero_add]
      linarith only [hp.1, hp.2, heq, hsum]
  · have hden : 0 < v - u :=
      sub_pos.mpr (lt_of_le_of_ne (hp.1.trans hp.2) heq)
    let t : ℝ := (p - u) / (v - u)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) hden.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_iff₀ hden).2
      linarith only [hp.2]
    have hmul : t * (v - u) = p - u := by
      dsimp [t]
      exact div_mul_cancel₀ _ hden.ne'
    refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht, by ring, ?_, ?_⟩
    · calc
        (1 - t) * u + t * v = u + t * (v - u) := by ring
        _ = p := by rw [hmul]; ring
    · calc
        t * u + (1 - t) * v = v - t * (v - u) := by ring
        _ = q := by rw [hmul]; linarith only [hsum]

/-- The same-sum pair inequality holds on any actual convex domain.
The inner points need not be distinct or given in increasing order. -/
theorem convex_outer_interval_pair_sum_le (φ : ℝ → ℝ) (S : Set ℝ)
    (hφ : ConvexOn ℝ S φ) (u v p q : ℝ)
    (hu : u ∈ S) (hv : v ∈ S)
    (hp : u ≤ p ∧ p ≤ v) (hsum : p + q = u + v) :
    φ p + φ q ≤ φ u + φ v := by
  obtain ⟨s, t, hs, ht, hst, hpw, hqw⟩ :=
    outer_interval_complementary_weights u v p q hp hsum
  have hts : t + s = 1 := by simpa only [add_comm] using hst
  have hpφ : φ p ≤ s * φ u + t * φ v := by
    simpa only [smul_eq_mul, hpw] using (hφ.2 hu hv hs ht hst)
  have hqφ : φ q ≤ t * φ u + s * φ v := by
    simpa only [smul_eq_mul, hqw] using (hφ.2 hu hv ht hs hts)
  calc
    φ p + φ q ≤ (s * φ u + t * φ v) + (t * φ u + s * φ v) :=
      add_le_add hpφ hqφ
    _ = (s + t) * (φ u + φ v) := by ring
    _ = φ u + φ v := by rw [hst, one_mul]

/-- Uncrossing for a convex difference cost, with only the two crossed
outer differences required to lie in the convex domain. -/
theorem convex_difference_uncrossing_on (φ : ℝ → ℝ) (S : Set ℝ)
    (hφ : ConvexOn ℝ S φ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hu : y₁ - x₂ ∈ S) (hv : y₂ - x₁ ∈ S) :
    φ (y₁ - x₁) + φ (y₂ - x₂) ≤
      φ (y₂ - x₁) + φ (y₁ - x₂) := by
  have hp : y₁ - x₂ ≤ y₁ - x₁ ∧ y₁ - x₁ ≤ y₂ - x₁ :=
    ⟨by linarith only [hx], by linarith only [hy]⟩
  have hsum : (y₁ - x₁) + (y₂ - x₂) = (y₁ - x₂) + (y₂ - x₁) := by
    ring
  have h := convex_outer_interval_pair_sum_le φ S hφ
    (y₁ - x₂) (y₂ - x₁) (y₁ - x₁) (y₂ - x₂) hu hv hp hsum
  calc
    φ (y₁ - x₁) + φ (y₂ - x₂) ≤ φ (y₁ - x₂) + φ (y₂ - x₁) := h
    _ = φ (y₂ - x₁) + φ (y₁ - x₂) := add_comm _ _

/-- Main two-point result for an arbitrary real convex function. -/
theorem convex_difference_uncrossing (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    φ (y₁ - x₁) + φ (y₂ - x₂) ≤
      φ (y₂ - x₁) + φ (y₁ - x₂) :=
  convex_difference_uncrossing_on φ Set.univ hφ x₁ x₂ y₁ y₂ hx hy
    (Set.mem_univ _) (Set.mem_univ _)

/-- The coordinate cost for an actual list matching, with the same
orientation of differences as the original squared coordinate cost. -/
def convexDifferenceCost (φ : ℝ → ℝ) (xs ys : List ℝ) : ℝ :=
  (List.zipWith (fun x y : ℝ => φ (y - x)) xs ys).sum

/-- Specialization to the unchanged upstream square cost. -/
theorem convexDifferenceCost_square (xs ys : List ℝ) :
    convexDifferenceCost (fun z : ℝ => z^2) xs ys =
      HertlingEndpointPathL2Coupling.coordinateL2Sq xs ys := rfl

private theorem convexDifferenceCost_cons (φ : ℝ → ℝ) (x y : ℝ)
    (xs ys : List ℝ) :
    convexDifferenceCost φ (x :: xs) (y :: ys) =
      φ (y - x) + convexDifferenceCost φ xs ys := by
  simp only [convexDifferenceCost, List.zipWith_cons_cons, List.sum_cons]

/-- Separating aligned prefixes preserves all their coordinates. -/
theorem convexDifferenceCost_append (φ : ℝ → ℝ) (xs ys us vs : List ℝ)
    (hlen : xs.length = ys.length) :
    convexDifferenceCost φ (xs ++ us) (ys ++ vs) =
      convexDifferenceCost φ xs ys + convexDifferenceCost φ us vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [convexDifferenceCost]
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      simp only [List.cons_append, convexDifferenceCost_cons, ih ys ht]
      ring

private theorem convexDifferenceCost_two_occurrences (φ : ℝ → ℝ)
    (xp xm xq yp ym yq : List ℝ) (x₁ x₂ y₁ y₂ : ℝ)
    (hp : xp.length = yp.length) (hm : xm.length = ym.length) :
    convexDifferenceCost φ (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₁ y₂) =
    convexDifferenceCost φ xp yp + φ (y₁ - x₁) +
      convexDifferenceCost φ xm ym + φ (y₂ - x₂) +
      convexDifferenceCost φ xq yq := by
  unfold twoOccurrences
  rw [convexDifferenceCost_append φ xp yp _ _ hp, convexDifferenceCost_cons,
    convexDifferenceCost_append φ xm ym _ _ hm, convexDifferenceCost_cons]
  ring

/-- Actual finite-list uncrossing: the two occurrence positions may be
nonadjacent. The second list is changed only by their exchange. The
aligned segment lengths exclude any truncation by zipWith. -/
theorem finite_convex_difference_uncrossing (φ : ℝ → ℝ) (S : Set ℝ)
    (hφ : ConvexOn ℝ S φ) (xp xm xq yp ym yq : List ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) (hp : xp.length = yp.length)
    (hm : xm.length = ym.length) (hq : xq.length = yq.length)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hu : y₁ - x₂ ∈ S) (hv : y₂ - x₁ ∈ S) :
    (twoOccurrences xp xm xq x₁ x₂).length =
      (twoOccurrences yp ym yq y₂ y₁).length ∧
    (twoOccurrences yp ym yq y₂ y₁).Perm
      (twoOccurrences yp ym yq y₁ y₂) ∧
    convexDifferenceCost φ (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₁ y₂) ≤
    convexDifferenceCost φ (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₂ y₁) := by
  refine ⟨?_, exchange_two_occurrences_perm yp ym yq y₁ y₂, ?_⟩
  · simp only [twoOccurrences, List.length_append, List.length_cons, hp, hm, hq]
  · have h := convex_difference_uncrossing_on φ S hφ x₁ x₂ y₁ y₂ hx hy hu hv
    rw [convexDifferenceCost_two_occurrences φ xp xm xq yp ym yq x₁ x₂ y₁ y₂ hp hm,
      convexDifferenceCost_two_occurrences φ xp xm xq yp ym yq x₁ x₂ y₂ y₁ hp hm]
    linarith only [h]

/-- Global convexity specialization of the genuine list exchange. -/
theorem finite_convex_difference_uncrossing_univ (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ Set.univ φ) (xp xm xq yp ym yq : List ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) (hp : xp.length = yp.length)
    (hm : xm.length = ym.length) (hq : xq.length = yq.length)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    (twoOccurrences xp xm xq x₁ x₂).length =
      (twoOccurrences yp ym yq y₂ y₁).length ∧
    (twoOccurrences yp ym yq y₂ y₁).Perm
      (twoOccurrences yp ym yq y₁ y₂) ∧
    convexDifferenceCost φ (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₁ y₂) ≤
    convexDifferenceCost φ (twoOccurrences xp xm xq x₁ x₂)
      (twoOccurrences yp ym yq y₂ y₁) :=
  finite_convex_difference_uncrossing φ Set.univ hφ xp xm xq yp ym yq
    x₁ x₂ y₁ y₂ hp hm hq hx hy (Set.mem_univ _) (Set.mem_univ _)

end
end HertlingConvexDifferenceUncrossing

#print axioms HertlingConvexDifferenceUncrossing.outer_interval_complementary_weights
#print axioms HertlingConvexDifferenceUncrossing.convex_outer_interval_pair_sum_le
#print axioms HertlingConvexDifferenceUncrossing.convex_difference_uncrossing_on
#print axioms HertlingConvexDifferenceUncrossing.convex_difference_uncrossing
#print axioms HertlingConvexDifferenceUncrossing.convexDifferenceCost_square
#print axioms HertlingConvexDifferenceUncrossing.convexDifferenceCost_append
#print axioms HertlingConvexDifferenceUncrossing.finite_convex_difference_uncrossing
#print axioms HertlingConvexDifferenceUncrossing.finite_convex_difference_uncrossing_univ
