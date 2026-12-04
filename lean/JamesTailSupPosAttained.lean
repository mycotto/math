import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

-- James-space preprint, DOI 10.5281/zenodo.24809489, Section 3.

theorem james_tail_sup_pos_attained
    (u : ℕ → ℝ) (i : ℕ)
    (hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (s : ℝ)
    (hs : s = sSup (u '' Set.Ici i))
    (hpos : 0 < s) :
    ∃ j ≥ i, u j = s := by
  have hhalf : 0 < s / 2 := by linarith
  have hEventually : ∀ᶠ n : ℕ in Filter.atTop, u n < s / 2 := by
    simpa only [Set.mem_Iio] using
      hu.eventually (Iio_mem_nhds hhalf)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventually

  have hpreFinite : (Set.Iic N : Set ℕ).Finite := Set.finite_Iic N
  have hpreNonempty : (Set.Iic N : Set ℕ).Nonempty := ⟨N, by simp⟩
  obtain ⟨jpre, hjpre, hpreMax⟩ :=
    Set.exists_max_image (Set.Iic N) u hpreFinite hpreNonempty

  have hbounded : BddAbove (u '' Set.Ici i) := by
    refine ⟨max (u jpre) (s / 2), ?_⟩
    intro x hx
    rcases hx with ⟨k, hk, hEq⟩
    by_cases hkN : k ≤ N
    · rw [← hEq]
      exact le_trans (hpreMax k (Set.mem_Iic.mpr hkN)) (le_max_left _ _)
    · have hNk : N ≤ k := le_of_lt (lt_of_not_ge hkN)
      rw [← hEq]
      exact le_trans (le_of_lt (hN k hNk)) (le_max_right _ _)

  have hnonempty : (u '' Set.Ici i).Nonempty := by
    refine ⟨u i, ⟨i, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hsLUB : IsLUB (u '' Set.Ici i) s := by
    rw [hs]
    exact Real.isLUB_sSup hnonempty hbounded

  have hexists : ∃ x ∈ u '' Set.Ici i, s / 2 < x := by
    by_contra hnone
    have hupperHalf : (s / 2) ∈ upperBounds (u '' Set.Ici i) := by
      intro x hx
      by_contra hnot
      have hlt : s / 2 < x := lt_of_not_ge hnot
      exact hnone ⟨x, hx, hlt⟩
    have hsle : s ≤ s / 2 := hsLUB.2 hupperHalf
    linarith

  obtain ⟨x, hx, hsx⟩ := hexists
  rcases hx with ⟨j0, hj0i, hu0x⟩
  have hi0 : i ≤ j0 := Set.mem_Ici.mp hj0i
  have hbig0 : s / 2 < u j0 := by simpa [hu0x] using hsx

  have hj0lt : j0 < N := by
    by_contra hnot
    have hNj0 : N ≤ j0 := le_of_not_gt hnot
    have hsmall0 : u j0 < s / 2 := hN j0 hNj0
    linarith

  have hj0N : j0 ≤ N := le_of_lt hj0lt
  have hj0Icc : j0 ∈ Set.Icc i N := Set.mem_Icc.mpr ⟨hi0, hj0N⟩
  have hfiniteIcc : (Set.Icc i N : Set ℕ).Finite := Set.finite_Icc i N
  obtain ⟨j, hjIcc, hjMax⟩ :=
    Set.exists_max_image (Set.Icc i N) u hfiniteIcc ⟨j0, hj0Icc⟩
  have hij : i ≤ j := (Set.mem_Icc.mp hjIcc).1
  have hjAboveHalf : s / 2 < u j :=
    lt_of_lt_of_le hbig0 (hjMax j0 hj0Icc)

  have hAupper : u j ∈ upperBounds (u '' Set.Ici i) := by
    intro x hx
    rcases hx with ⟨k, hki, hkx⟩
    have hik : i ≤ k := Set.mem_Ici.mp hki
    by_cases hkN : k ≤ N
    · rw [← hkx]
      exact hjMax k (Set.mem_Icc.mpr ⟨hik, hkN⟩)
    · have hNk : N ≤ k := le_of_lt (lt_of_not_ge hkN)
      have htail : u k < s / 2 := hN k hNk
      rw [← hkx]
      exact le_of_lt (lt_trans htail hjAboveHalf)

  have huj_le_s : u j ≤ s :=
    hsLUB.1 (⟨j, Set.mem_Ici.mpr hij, rfl⟩)
  have hs_le_uj : s ≤ u j := hsLUB.2 hAupper
  exact ⟨j, hij, le_antisymm huj_le_s hs_le_uj⟩

#print axioms james_tail_sup_pos_attained

