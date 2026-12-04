import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem james_tail_sup_strict_drop_attained (u : ℕ → ℝ) (i k : ℕ)
    (hik : i < k) (hu : BddAbove (Set.range u))
    (hdrop : sSup (u '' Set.Ici k) < sSup (u '' Set.Ici i)) :
    ∃ j, i ≤ j ∧ j < k ∧ u j = sSup (u '' Set.Ici i) := by
  classical

  let I : Finset ℕ := Finset.Icc i (k - 1)
  have hiI : i ∈ I := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact le_rfl
    · omega
  have hI : I.Nonempty := ⟨i, hiI⟩

  let V : Finset ℝ := I.image u
  have hV : V.Nonempty := by
    refine ⟨u i, ?_⟩
    exact Finset.mem_image.mpr ⟨i, hiI, rfl⟩
  let m : ℝ := V.max' hV

  have hmV : m ∈ V := Finset.max'_mem V hV
  have hVle : ∀ x ∈ V, x ≤ m := by
    intro x hx
    exact Finset.le_max' V x hx

  rcases Finset.mem_image.mp hmV with ⟨j, hj, hujm⟩
  have hjlo : i ≤ j := (Finset.mem_Icc.mp hj).1
  have hjlt : j < k := by
    have hjhi : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
    omega

  have hA_sub : u '' Set.Ici i ⊆ Set.range u := by
    rintro x ⟨n, hn, rfl⟩
    exact ⟨n, rfl⟩
  have hT_sub : u '' Set.Ici k ⊆ Set.range u := by
    rintro x ⟨n, hn, rfl⟩
    exact ⟨n, rfl⟩
  have hA_bdd : BddAbove (u '' Set.Ici i) := BddAbove.mono hA_sub hu
  have hT_bdd : BddAbove (u '' Set.Ici k) := BddAbove.mono hT_sub hu
  have hA_ne : (u '' Set.Ici i).Nonempty := by
    refine ⟨u i, ?_⟩
    exact ⟨i, Set.mem_Ici.mpr le_rfl, rfl⟩

  have hmA : m ∈ u '' Set.Ici i := ⟨j, Set.mem_Ici.mpr hjlo, hujm⟩
  have hm_le : m ≤ sSup (u '' Set.Ici i) := le_csSup hA_bdd hmA

  have hSup_le :
      sSup (u '' Set.Ici i) ≤ max m (sSup (u '' Set.Ici k)) := by
    apply csSup_le hA_ne
    intro x hx
    rcases hx with ⟨n, hn, rfl⟩
    by_cases hnk : n < k
    · have hnI : n ∈ I := by
        apply Finset.mem_Icc.mpr
        exact ⟨Set.mem_Ici.mp hn, by omega⟩
      have hVn : u n ∈ V := Finset.mem_image.mpr ⟨n, hnI, rfl⟩
      exact le_trans (hVle (u n) hVn) (le_max_left _ _)
    · have hkn : k ≤ n := not_lt.mp hnk
      have hTn : u n ∈ u '' Set.Ici k := ⟨n, Set.mem_Ici.mpr hkn, rfl⟩
      exact le_trans (le_csSup hT_bdd hTn) (le_max_right _ _)

  have hSup_eq : sSup (u '' Set.Ici i) = m := by
    by_cases hmT : m ≤ sSup (u '' Set.Ici k)
    · rw [max_eq_right hmT] at hSup_le
      exact False.elim ((not_le_of_gt hdrop) hSup_le)
    · have hTm : sSup (u '' Set.Ici k) ≤ m :=
        le_of_lt (not_le.mp hmT)
      rw [max_eq_left hTm] at hSup_le
      exact le_antisymm hSup_le hm_le

  exact ⟨j, hjlo, hjlt, hujm.trans hSup_eq.symm⟩

#print axioms james_tail_sup_strict_drop_attained
