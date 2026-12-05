import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! Non-self-adjointness ingredient in §1 of DOI 10.5281/zenodo.24740511. -/
namespace QuasinilpotentNonNormal

open Filter Topology
open scoped ENNReal NNReal

-- Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474

theorem nonzero_cstar_quasinilpotent_not_commute
    {A : Type*} [CStarAlgebra A]
    (S : A) (hS : S ≠ 0)
    (hroot :
      Tendsto (fun n : ℕ => ‖S ^ n‖ ^ (1 / (n : ℝ)))
        atTop (𝓝 (0 : ℝ))) :
    ¬ Commute (star S) S := by
  intro hcomm
  let : IsStarNormal S := ⟨hcomm⟩

  have hrootENN :
      Tendsto
        (fun n : ℕ => ENNReal.ofReal (‖S ^ n‖ ^ (1 / (n : ℝ))))
        atTop (𝓝 (0 : ENNReal)) := by
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hroot

  have hrad0 : spectralRadius ℂ S = 0 :=
    tendsto_nhds_unique
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius S)
      hrootENN

  have hnormpos : 0 < ‖S‖ := norm_pos_iff.mpr hS
  have hnnnormpos : 0 < ‖S‖₊ := by
    apply NNReal.coe_pos.mp
    simpa using hnormpos

  have hradpos : 0 < spectralRadius ℂ S := by
    rw [IsStarNormal.spectralRadius_eq_nnnorm S]
    exact ENNReal.coe_pos.mpr hnnnormpos

  rw [hrad0] at hradpos
  exact (lt_irrefl (0 : ENNReal)) hradpos

#print axioms nonzero_cstar_quasinilpotent_not_commute

end QuasinilpotentNonNormal
