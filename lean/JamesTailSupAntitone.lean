/- JAMES-10 — James 短稿 §3
   Target: Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic

theorem james_tail_sup_antitone (u : ℕ → ℝ)
    (hu : BddAbove (Set.range u)) :
    Antitone (fun i : ℕ => sSup (u '' Set.Ici i)) := by
  intro i j hij
  have hBound : BddAbove (u '' Set.Ici i) := by
    rcases hu with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro x ⟨n, hn, rfl⟩
    exact hM (show u n ∈ Set.range u from ⟨n, rfl⟩)
  apply csSup_le_csSup hBound
  · exact ⟨u j, ⟨j, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  · intro x hx
    rcases hx with ⟨n, hn, rfl⟩
    exact ⟨n, Set.mem_Ici.mpr (hij.trans (Set.mem_Ici.mp hn)), rfl⟩

#print axioms james_tail_sup_antitone
