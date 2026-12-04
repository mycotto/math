-- Lean 4.33.1; mathlib4 0df444a360eaa60ab8c11dca51a86af692955474
import Mathlib.Algebra.Order.Archimedean.Real.Basic

theorem james_tail_sup_eq_of_antitone
    (u : ℕ → ℝ) (hu : Antitone u) (i : ℕ) :
    sSup (u '' Set.Ici i) = u i := by
  have hmem : u i ∈ u '' Set.Ici i := by
    exact ⟨i, by simp, rfl⟩
  have hne : (u '' Set.Ici i).Nonempty := ⟨u i, hmem⟩
  have hbdd : BddAbove (u '' Set.Ici i) := by
    refine ⟨u i, ?_⟩
    intro x hx
    rcases hx with ⟨j, hj, rfl⟩
    exact hu (Set.mem_Ici.mp hj)
  apply le_antisymm
  · apply csSup_le hne
    intro x hx
    rcases hx with ⟨j, hj, rfl⟩
    exact hu (Set.mem_Ici.mp hj)
  · exact le_csSup hbdd hmem

#print axioms james_tail_sup_eq_of_antitone
