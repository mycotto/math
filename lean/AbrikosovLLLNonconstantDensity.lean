import AbrikosovPeriodicCellBetaVariance
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Nonconstant density of classical LLL fields

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

Use the actual imported planar covariant gradient, curl, chiral derivative,
magnetic periodic boundary conditions, cell moments and beta. Indices 0,1
stand for physical indices 1,2. On an open set where the density is constant,
its derivative vanishes. The LLL equation and nonvanishing of the field then
force both covariant components to vanish. The actual covariant commutator
is -i B psi, proved using the imported component Leibniz formula and Schwarz
symmetry for C^2 functions. This rules out a positive constant density in a
nonzero magnetic field. For a nonzero magnetic-periodic field, mass positivity
and density of the open cell in the closed cell rule out the zero constant as
well. Finally the imported beta variance/equality theorem gives beta > 1.

Only classical derivatives are used. No Fourier, Poisson, spectral or lattice
optimality results are claimed. The delivery environment lacks Lean/Lake;
this source is not kernel-compiled locally.
-/

open Set Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace Abrikosov

/-- The elementary complex-algebra step: a chiral vector orthogonal in real
part to a nonzero complex scalar in each component must be zero. -/
theorem lll_covariant_zero_algebra (z u v : ℂ) (hz : z ≠ 0)
    (hu : (conj z * u).re = 0) (hv : (conj z * v).re = 0)
    (hch : u + Complex.I * v = 0) : u = 0 ∧ v = 0 := by
  have h : conj z * u + Complex.I * (conj z * v) = 0 := by
    calc
      _ = conj z * (u + Complex.I * v) := by ring
      _ = 0 := by rw [hch, mul_zero]
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.I_mul_re, Complex.zero_re] at hr
  have him : (conj z * v).im = 0 := by linarith only [hr, hu]
  have hp : conj z * v = 0 := Complex.ext (by simpa only [Complex.zero_re] using hv)
    (by simpa only [Complex.zero_im] using him)
  have hcz : conj z ≠ 0 := by
    intro hc
    apply hz
    simpa using congrArg (fun w : ℂ => conj w) hc
  have hvzero : v = 0 := (mul_eq_zero.mp hp).resolve_left hcz
  exact ⟨by simpa [hvzero] using hch, hvzero⟩

/-- Actual real Frechet derivative of the modulus squared, via conjugation,
complex multiplication and the real-part CLM. -/
theorem lll_density_fderiv (ψ : PullbackPlane → ℂ) (x v : PullbackPlane)
    (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (fun y => ‖ψ y‖ ^ 2) x v =
      2 * (conj (ψ x) * fderiv ℝ ψ x v).re := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hc : HasFDerivAt (fun y => conj (ψ y))
      (C.comp (fderiv ℝ ψ x)) x :=
    C.hasFDerivAt.comp x hψ.hasFDerivAt
  have hp : HasFDerivAt (fun y => conj (ψ y) * ψ y)
      (conj (ψ x) • fderiv ℝ ψ x + ψ x • (C.comp (fderiv ℝ ψ x))) x :=
    hc.mul hψ.hasFDerivAt
  have hr : HasFDerivAt (fun y => (conj (ψ y) * ψ y).re)
      (Complex.reCLM.comp (conj (ψ x) • fderiv ℝ ψ x +
        ψ x • (C.comp (fderiv ℝ ψ x)))) x :=
    Complex.reCLM.hasFDerivAt.comp x hp
  have heq : (fun y => ‖ψ y‖ ^ 2) = (fun y => (conj (ψ y) * ψ y).re) := by
    funext y
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [heq, hr.fderiv]
  change (conj (ψ x) * fderiv ℝ ψ x v + ψ x * conj (fderiv ℝ ψ x v)).re = _
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The magnetic correction is purely imaginary in the density derivative. -/
theorem lll_density_fderiv_covariant (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) (j : Fin 2)
    (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (fun y => ‖ψ y‖ ^ 2) x (kineticCurrentBasis j) =
      2 * (conj (ψ x) * planarCovariantGradient ψ A x j).re := by
  rw [lll_density_fderiv ψ x (kineticCurrentBasis j) hψ]
  simp only [planarCovariantGradient, planarComplexGradient, kineticCurrentBasis,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- First local analytic step. A locally constant modulus squared and the
actual first-order LLL equation force D_1 psi = D_2 psi = 0 wherever psi ≠ 0. -/
theorem lll_covariant_zero_of_locally_constant_density
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x : PullbackPlane) (c : ℝ)
    (hψ : DifferentiableAt ℝ ψ x) (hne : ψ x ≠ 0)
    (hconst : (fun y => ‖ψ y‖ ^ 2) =ᶠ[𝓝 x] (fun _ => c))
    (hLLL : integratedMagneticChiralDerivative ψ A x = 0) :
    planarCovariantGradient ψ A x 0 = 0 ∧ planarCovariantGradient ψ A x 1 = 0 := by
  have hd : fderiv ℝ (fun y => ‖ψ y‖ ^ 2) x = 0 := by
    have he : fderiv ℝ (fun y => ‖ψ y‖ ^ 2) x =
        fderiv ℝ (fun _ : PullbackPlane => c) x := hconst.fderiv_eq
    rw [he, fderiv_const_apply]
  have hreal (j : Fin 2) : (conj (ψ x) * planarCovariantGradient ψ A x j).re = 0 := by
    have he := lll_density_fderiv_covariant ψ A x j hψ
    rw [hd] at he
    change 0 = 2 * (conj (ψ x) * planarCovariantGradient ψ A x j).re at he
    linarith only [he]
  exact lll_covariant_zero_algebra (ψ x) _ _ hne (hreal 0) (hreal 1)
    (by simpa only [integratedMagneticChiralDerivative] using hLLL)

/-- Actual iterated covariant derivative D_i(D_j psi), not independent
second-order jet data. The direction uses the original Euclidean basis. -/
def lllCovariantSecond (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) (i j : Fin 2) : ℂ :=
  fderiv ℝ (fun y => planarCovariantGradient ψ A y j) x (kineticCurrentBasis i) -
    Complex.I * (A x i : ℂ) * planarCovariantGradient ψ A x j

/-- Curvature commutator for the original classical D = grad - i A.
The mixed partial equality follows from C^2, not an additional hypothesis. -/
theorem lll_covariant_commutator (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hψ : ContDiffAt ℝ 2 ψ x) (hA : DifferentiableAt ℝ A x) :
    lllCovariantSecond ψ A x 0 1 - lllCovariantSecond ψ A x 1 0 =
      -Complex.I * (planarCurl A x : ℂ) * ψ x := by
  have hψ₁ : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hψ₂ : DifferentiableAt ℝ (fderiv ℝ ψ) x := hD.differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ ψ x := hψ.isSymmSndFDerivAt (by simp)
  have hmix := hs.eq (kineticCurrentBasis 0) (kineticCurrentBasis 1)
  obtain ⟨_, h1⟩ := kinetic_current_covariant_component_fderiv ψ A x 1 hψ₁ hψ₂ hA
  obtain ⟨_, h0⟩ := kinetic_current_covariant_component_fderiv ψ A x 0 hψ₁ hψ₂ hA
  unfold lllCovariantSecond
  rw [h1 (kineticCurrentBasis 0), h0 (kineticCurrentBasis 1), hmix]
  simp only [planarCovariantGradient, planarComplexGradient, planarCurl,
    pullbackColumnMatrix_apply, kineticCurrentBasis, Complex.ofReal_sub]
  ring

/-- On any open set, constant density and the LLL equation in a nonzero
constant field force the field to vanish there. In particular no positive
constant density is possible, even locally. -/
theorem lll_constant_density_on_open_eq_zero
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (U : Set PullbackPlane) (b c : ℝ) (hU : IsOpen U) (hb : b ≠ 0)
    (hψ : ∀ x ∈ U, ContDiffAt ℝ 2 ψ x)
    (hA : ∀ x ∈ U, DifferentiableAt ℝ A x)
    (hB : ∀ x ∈ U, planarCurl A x = b)
    (hLLL : ∀ x ∈ U, integratedMagneticChiralDerivative ψ A x = 0)
    (hconst : ∀ x ∈ U, ‖ψ x‖ ^ 2 = c) : ∀ x ∈ U, ψ x = 0 := by
  intro x hx
  by_contra hne
  have hc : 0 < c := by
    rw [← hconst x hx]
    exact pow_pos (norm_pos_iff.mpr hne) 2
  have hD (y : PullbackPlane) (hy : y ∈ U) :
      planarCovariantGradient ψ A y 0 = 0 ∧ planarCovariantGradient ψ A y 1 = 0 := by
    have hny : ψ y ≠ 0 := by
      intro hyzero
      have hc0 : c = 0 := by simpa [hyzero] using (hconst y hy).symm
      exact hc.ne' hc0
    have he : (fun z => ‖ψ z‖ ^ 2) =ᶠ[𝓝 y] (fun _ => c) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hconst z hz
    exact lll_covariant_zero_of_locally_constant_density ψ A y c
      ((hψ y hy).differentiableAt (by norm_num)) hny he (hLLL y hy)
  have h0 : (fun y => planarCovariantGradient ψ A y 0) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hD y hy).1
  have h1 : (fun y => planarCovariantGradient ψ A y 1) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hD y hy).2
  have hd0 : fderiv ℝ (fun y => planarCovariantGradient ψ A y 0) x = 0 := by
    have he : fderiv ℝ (fun y => planarCovariantGradient ψ A y 0) x =
        fderiv ℝ (fun _ : PullbackPlane => (0 : ℂ)) x := h0.fderiv_eq
    rw [he, fderiv_const_apply]
  have hd1 : fderiv ℝ (fun y => planarCovariantGradient ψ A y 1) x = 0 := by
    have he : fderiv ℝ (fun y => planarCovariantGradient ψ A y 1) x =
        fderiv ℝ (fun _ : PullbackPlane => (0 : ℂ)) x := h1.fderiv_eq
    rw [he, fderiv_const_apply]
  have hcomm := lll_covariant_commutator ψ A x (hψ x hx) (hA x hx)
  have hcurv : -Complex.I * (b : ℂ) * ψ x = 0 := by
    simpa only [lllCovariantSecond, hd0, hd1, ContinuousLinearMap.zero_apply,
      (hD x hx).1, (hD x hx).2, mul_zero, sub_zero, sub_self, hB x hx] using hcomm.symm
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hbC) hne) hcurv

/-- Open physical cell, expressed using the original actual affine map. -/
def lllOpenCell (x0 p q : PullbackPlane) : Set PullbackPlane :=
  periodicCurrentCellPoint x0 p q '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

/-- Explicit Cramer coordinate inverse of the actual cell parameterization. -/
def lllCellCoordinates (x0 p q x : PullbackPlane) : ℝ × ℝ :=
  (magneticPlanarDet (x - x0) q / magneticPlanarDet p q,
    magneticPlanarDet p (x - x0) / magneticPlanarDet p q)

theorem lll_cell_coordinates_point (x0 p q : PullbackPlane)
    (hd : magneticPlanarDet p q ≠ 0) (z : ℝ × ℝ) :
    lllCellCoordinates x0 p q (periodicCurrentCellPoint x0 p q z) = z := by
  rcases z with ⟨s, t⟩
  apply Prod.ext
  · change magneticPlanarDet (periodicCurrentCellPoint x0 p q (s,t) - x0) q /
      magneticPlanarDet p q = s
    rw [div_eq_iff hd]
    simp only [periodicCurrentCellPoint, magneticPlanarDet, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · change magneticPlanarDet p (periodicCurrentCellPoint x0 p q (s,t) - x0) /
      magneticPlanarDet p q = t
    rw [div_eq_iff hd]
    simp only [periodicCurrentCellPoint, magneticPlanarDet, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem lll_cell_point_coordinates (x0 p q x : PullbackPlane)
    (hd : magneticPlanarDet p q ≠ 0) :
    periodicCurrentCellPoint x0 p q (lllCellCoordinates x0 p q x) = x := by
  have h := periodic_cell_span_of_det_ne_zero p q (x - x0) hd
  change x0 + (magneticPlanarDet (x - x0) q / magneticPlanarDet p q) • p +
    (magneticPlanarDet p (x - x0) / magneticPlanarDet p q) • q = x
  rw [add_assoc, ← h]
  abel

theorem lll_cell_coordinates_continuous (x0 p q : PullbackPlane) :
    Continuous (lllCellCoordinates x0 p q) := by
  have hs : Continuous (fun x : PullbackPlane => x - x0) := continuous_id.sub continuous_const
  have hc (i : Fin 2) : Continuous (fun x : PullbackPlane => (x - x0) i) :=
    (EuclideanSpace.proj i).continuous.comp hs
  unfold lllCellCoordinates magneticPlanarDet
  have hfirst : Continuous (fun x : PullbackPlane =>
      ((x - x0) 0 * q 1 - (x - x0) 1 * q 0) / (p 0 * q 1 - p 1 * q 0)) :=
    (((hc 0).mul continuous_const).sub ((hc 1).mul continuous_const)).div_const _
  have hsecond : Continuous (fun x : PullbackPlane =>
      (p 0 * (x - x0) 1 - p 1 * (x - x0) 0) / (p 0 * q 1 - p 1 * q 0)) :=
    (((continuous_const.mul (hc 1)).sub (continuous_const.mul (hc 0))).div_const _)
  exact hfirst.prodMk hsecond

/-- Nondegeneracy implies that the physical open cell is actually open. -/
theorem lll_open_cell_isOpen (x0 p q : PullbackPlane)
    (hd : magneticPlanarDet p q ≠ 0) : IsOpen (lllOpenCell x0 p q) := by
  have he : lllOpenCell x0 p q = lllCellCoordinates x0 p q ⁻¹'
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change lllCellCoordinates x0 p q (periodicCurrentCellPoint x0 p q z) ∈
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
      rw [lll_cell_coordinates_point x0 p q hd]
      exact hz
    · intro hx
      exact ⟨lllCellCoordinates x0 p q x, hx, lll_cell_point_coordinates x0 p q x hd⟩
  rw [he]
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage (lll_cell_coordinates_continuous x0 p q)

/-- A nonzero smooth magnetic-periodic LLL field in a nonzero constant field
cannot have constant density on the actual open cell. Global nonzeroness is
converted into positive cell mass by the previous mass module. -/
theorem lll_magnetic_nonconstant_density
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hb : b ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) (hne : ψ ≠ 0)
    (hB : ∀ x ∈ lllOpenCell x0 p q, planarCurl A x = b)
    (hLLL : ∀ x ∈ lllOpenCell x0 p q, integratedMagneticChiralDerivative ψ A x = 0) :
    ¬ ∃ c : ℝ, ∀ x ∈ lllOpenCell x0 p q, ‖ψ x‖ ^ 2 = c := by
  rintro ⟨c, hc⟩
  have hz := lll_constant_density_on_open_eq_zero ψ A (lllOpenCell x0 p q) b c
    (lll_open_cell_isOpen x0 p q hdet.ne') hb (fun x _ => hψ.contDiffAt)
    (fun x _ => (hA.differentiable (by norm_num)) x) hB hLLL hc
  have hclosed : IsClosed {z : ℝ × ℝ | ψ (periodicCurrentCellPoint x0 p q z) = 0} :=
    isClosed_eq (hψ.continuous.comp (periodic_current_cellPoint_continuous x0 p q)) continuous_const
  have hsub : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊆
      {z : ℝ × ℝ | ψ (periodicCurrentCellPoint x0 p q z) = 0} := by
    intro z hz'
    exact hz _ ⟨z, hz', rfl⟩
  have hdense : closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = periodicCurrentSquare := by
    simp only [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), periodicCurrentSquare]
  have hsubclosed : periodicCurrentSquare ⊆
      {z : ℝ × ℝ | ψ (periodicCurrentCellPoint x0 p q z) = 0} := by
    rw [← hdense]
    exact closure_minimal hsub hclosed
  have hm0 : periodicCellMoment x0 p q ψ 2 = 0 :=
    (periodic_cell_moment_two_eq_zero_iff_closed_square ψ x0 p q hdet hψ.continuous).mpr
      (fun z hz' => hsubclosed hz')
  have hm : 0 < periodicCellMoment x0 p q ψ 2 :=
    (periodic_cell_magnetic_mass_pos_iff ψ x0 p q b θp θq hdet hψ.continuous hψlaw).mpr hne
  exact hm.ne' hm0

/-- The variance equality case is impossible for a nonzero magnetic-periodic
LLL field with nonzero constant field. This is only beta > 1, not a uniform
quantitative gap or a comparison of lattices. -/
theorem lll_magnetic_beta_gt_one
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane) (b θp θq : ℝ)
    (hdet : 0 < magneticPlanarDet p q) (hb : b ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hψlaw : MagneticPeriodicBoundary ψ p q b θp θq) (hne : ψ ≠ 0)
    (hB : ∀ x ∈ lllOpenCell x0 p q, planarCurl A x = b)
    (hLLL : ∀ x ∈ lllOpenCell x0 p q, integratedMagneticChiralDerivative ψ A x = 0) :
    1 < periodicCellBeta x0 p q ψ := by
  have hge := periodic_cell_magnetic_beta_ge_one ψ x0 p q b θp θq
    hdet hψ.continuous hψlaw hne
  refine lt_of_le_of_ne hge ?_
  intro he
  obtain ⟨c, hc⟩ := (periodic_cell_magnetic_beta_eq_one_iff_constant_on_closed_cell
    ψ x0 p q b θp θq hdet hψ.continuous hψlaw hne).mp he.symm
  apply lll_magnetic_nonconstant_density ψ A x0 p q b θp θq hdet hb hψ hA hψlaw hne hB hLLL
  refine ⟨c, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  exact hc _ ⟨z, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩

end Abrikosov

#print axioms Abrikosov.lll_covariant_zero_algebra
#print axioms Abrikosov.lll_density_fderiv
#print axioms Abrikosov.lll_density_fderiv_covariant
#print axioms Abrikosov.lll_covariant_zero_of_locally_constant_density
#print axioms Abrikosov.lllCovariantSecond
#print axioms Abrikosov.lll_covariant_commutator
#print axioms Abrikosov.lll_constant_density_on_open_eq_zero
#print axioms Abrikosov.lll_cell_coordinates_point
#print axioms Abrikosov.lll_cell_point_coordinates
#print axioms Abrikosov.lll_cell_coordinates_continuous
#print axioms Abrikosov.lll_open_cell_isOpen
#print axioms Abrikosov.lll_magnetic_nonconstant_density
#print axioms Abrikosov.lll_magnetic_beta_gt_one
