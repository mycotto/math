-- Lean 4.33.1; mathlib4 0df444a360eaa60ab8c11dca51a86af692955474
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

theorem james_tail_sup_abs_sub_le
    (u v : ℕ → ℝ) (i : ℕ) (C : ℝ)
    (hU : BddAbove (u '' Set.Ici i))
    (hV : BddAbove (v '' Set.Ici i))
    (hclose : ∀ j, i ≤ j → |u j - v j| ≤ C) :
    |sSup (u '' Set.Ici i) - sSup (v '' Set.Ici i)| ≤ C := by
  have hUmem : u i ∈ u '' Set.Ici i := by
    exact ⟨i, by simp, rfl⟩
  have hVmem : v i ∈ v '' Set.Ici i := by
    exact ⟨i, by simp, rfl⟩
  have hUne : (u '' Set.Ici i).Nonempty := ⟨u i, hUmem⟩
  have hVne : (v '' Set.Ici i).Nonempty := ⟨v i, hVmem⟩
  have hsuv : sSup (u '' Set.Ici i) ≤ sSup (v '' Set.Ici i) + C := by
    apply csSup_le hUne
    intro x hx
    rcases hx with ⟨j, hj, rfl⟩
    have hVmem' : v j ∈ v '' Set.Ici i := ⟨j, hj, rfl⟩
    have hVle : v j ≤ sSup (v '' Set.Ici i) := le_csSup hV hVmem'
    have hdiff : u j - v j ≤ C :=
      (abs_le.mp (hclose j (Set.mem_Ici.mp hj))).2
    linarith
  have hsvu : sSup (v '' Set.Ici i) ≤ sSup (u '' Set.Ici i) + C := by
    apply csSup_le hVne
    intro x hx
    rcases hx with ⟨j, hj, rfl⟩
    have hUmem' : u j ∈ u '' Set.Ici i := ⟨j, hj, rfl⟩
    have hUle : u j ≤ sSup (u '' Set.Ici i) := le_csSup hU hUmem'
    have hdiff : -C ≤ u j - v j :=
      (abs_le.mp (hclose j (Set.mem_Ici.mp hj))).1
    linarith
  rw [abs_le]
  constructor <;> linarith

#print axioms james_tail_sup_abs_sub_le
