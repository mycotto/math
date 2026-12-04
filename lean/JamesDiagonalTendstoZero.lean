import Mathlib.Topology.Instances.Real.Lemmas

open Filter
open scoped Topology

theorem james_diagonal_tendsto_zero (a x : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 1)) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun j => 1 - a j * (1 - x j)) atTop (𝓝 0) := by
  have h_one_sub_x :
      Tendsto (fun j : ℕ => (1 : ℝ) - x j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hx)
  have h_product :
      Tendsto (fun j : ℕ => a j * ((1 : ℝ) - x j)) atTop (𝓝 1) := by
    simpa using (ha.mul h_one_sub_x)
  simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub h_product)

#print axioms james_diagonal_tendsto_zero
