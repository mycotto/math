import AbrikosovCovariantKineticCurrentIdentity
import AbrikosovMagneticPeriodicFluxCompatibility
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Periodic current: cancellation on the affine parameter square

Target: Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

We use the original real Euclidean plane, the actual planarCurl,
the original kinetic current partials, and the oriented determinant.
For x(s,t) = x0 + s*p + t*q, pull back the real one-form j to
J_s(s,t) = <p,j(x(s,t))>, J_t(s,t) = <q,j(x(s,t))>.
The two parameter derivatives are actual Mathlib derivs.

For a globally C^1 current periodic under p and q, we prove cancellation
on the closed parameter square using the one-dimensional fundamental theorem
of calculus, null endpoints, actual restricted Lebesgue product measures
and Fubini in both orders. Integrability follows from continuity on a
compact set. The chain rule and the actual column matrix of fderiv give
partial_s J_t - partial_t J_s = det(p,q) * planarCurl j(x(s,t)).
No orientation assumption is required; in particular the result applies
to every positively oriented nondegenerate cell. No physical-cell change
of variables, weak derivative, spectral or optimality result is asserted.
The specialization to the kinetic current retains C^1 regularity and
periodicity of that current as hypotheses; it does not derive them from
magnetic boundary conditions. Source-level review only, not compiled locally.
-/

open Set MeasureTheory
noncomputable section
namespace Abrikosov

/-- The actual closed parameter square, in the real product space. -/
def periodicCurrentSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Lebesgue measure restricted to the unit interval. -/
def periodicCurrentIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

/-- The restricted unit interval is s-finite, as required by Fubini. -/
instance periodicCurrentIntervalMeasure_sFinite : SFinite periodicCurrentIntervalMeasure := by
  unfold periodicCurrentIntervalMeasure
  infer_instance

theorem periodic_current_square_compact : IsCompact periodicCurrentSquare :=
  isCompact_Icc.prod isCompact_Icc

/-- The square measure really is the product of the two restricted
Lebesgue measures, not an abstract iterated-integration functional. -/
theorem periodic_current_square_measure :
    (volume : Measure (ℝ × ℝ)).restrict periodicCurrentSquare =
      periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  exact (Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)).symm

/-- A one-dimensional FTC with equal endpoint values, expressed on the
actual closed interval. Removing its left endpoint does not change the
Lebesgue integral. -/
theorem periodic_current_interval_deriv_zero (f g : ℝ → ℝ)
    (hg : Continuous g) (hder : ∀ r, HasDerivAt f (g r) r)
    (hend : f 1 = f 0) :
    (∫ r in Set.Icc (0 : ℝ) 1, g r) = 0 := by
  have hFTC : (∫ r in (0 : ℝ)..1, g r) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hder r) (hg.intervalIntegrable 0 1)
  calc
    (∫ r in Set.Icc (0 : ℝ) 1, g r) = ∫ r in (0 : ℝ)..1, g r := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc]
    _ = f 1 - f 0 := hFTC
    _ = 0 := sub_eq_zero.mpr hend

/-- The two separate FTC cancellations on the square. We derive both
zero integrals from the endpoint laws, using Fubini in the needed order.
`U` and `V` are one-form coefficients; `dV` is the first-coordinate
partial of V and `dU` is the second-coordinate partial of U. -/
theorem periodic_current_square_partial_integrals_zero
    (U V dV dU : ℝ × ℝ → ℝ)
    (hdV : Continuous dV) (hdU : Continuous dU)
    (hs : ∀ s t : ℝ, HasDerivAt (fun r => V (r,t)) (dV (s,t)) s)
    (ht : ∀ s t : ℝ, HasDerivAt (fun r => U (s,r)) (dU (s,t)) t)
    (hV : ∀ t : ℝ, V (1,t) = V (0,t))
    (hU : ∀ s : ℝ, U (s,1) = U (s,0)) :
    (∫ z in periodicCurrentSquare, dV z) = 0 ∧
      (∫ z in periodicCurrentSquare, dU z) = 0 := by
  have hdVi : IntegrableOn dV periodicCurrentSquare (volume : Measure (ℝ × ℝ)) :=
    hdV.continuousOn.integrableOn_compact periodic_current_square_compact
  have hdUi : IntegrableOn dU periodicCurrentSquare (volume : Measure (ℝ × ℝ)) :=
    hdU.continuousOn.integrableOn_compact periodic_current_square_compact
  have hdVp : Integrable dV
      (periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure) := by
    rw [← periodic_current_square_measure]
    exact hdVi
  have hdUp : Integrable dU
      (periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure) := by
    rw [← periodic_current_square_measure]
    exact hdUi
  have hs0 (t : ℝ) : (∫ s, dV (s,t) ∂periodicCurrentIntervalMeasure) = 0 := by
    have hslice : Continuous (fun s : ℝ => (s,t)) := by fun_prop
    have hc : Continuous (fun s : ℝ => dV (s,t)) := hdV.comp hslice
    exact periodic_current_interval_deriv_zero (fun s => V (s,t))
      (fun s => dV (s,t)) hc (fun s => hs s t) (hV t)
  have ht0 (s : ℝ) : (∫ t, dU (s,t) ∂periodicCurrentIntervalMeasure) = 0 := by
    have hslice : Continuous (fun t : ℝ => (s,t)) := by fun_prop
    have hc : Continuous (fun t : ℝ => dU (s,t)) := hdU.comp hslice
    exact periodic_current_interval_deriv_zero (fun t => U (s,t))
      (fun t => dU (s,t)) hc (ht s) (hU s)
  constructor
  · calc
      (∫ z in periodicCurrentSquare, dV z) =
          ∫ z, dV z ∂(periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure) := by
        rw [← periodic_current_square_measure]
      _ = ∫ t, (∫ s, dV (s,t) ∂periodicCurrentIntervalMeasure)
          ∂periodicCurrentIntervalMeasure := integral_prod_symm dV hdVp
      _ = 0 := by simp only [hs0, integral_zero]
  · calc
      (∫ z in periodicCurrentSquare, dU z) =
          ∫ z, dU z ∂(periodicCurrentIntervalMeasure.prod periodicCurrentIntervalMeasure) := by
        rw [← periodic_current_square_measure]
      _ = ∫ s, (∫ t, dU (s,t) ∂periodicCurrentIntervalMeasure)
          ∂periodicCurrentIntervalMeasure := integral_prod dU hdUp
      _ = 0 := by simp only [ht0, integral_zero]

/-- The signed exterior derivative integrates to zero. Continuity proves
both integrability hypotheses of the Bochner integral subtraction rule. -/
theorem periodic_current_square_partial_difference_zero
    (U V dV dU : ℝ × ℝ → ℝ)
    (hdV : Continuous dV) (hdU : Continuous dU)
    (hs : ∀ s t : ℝ, HasDerivAt (fun r => V (r,t)) (dV (s,t)) s)
    (ht : ∀ s t : ℝ, HasDerivAt (fun r => U (s,r)) (dU (s,t)) t)
    (hV : ∀ t : ℝ, V (1,t) = V (0,t))
    (hU : ∀ s : ℝ, U (s,1) = U (s,0)) :
    (∫ z in periodicCurrentSquare, (dV z - dU z)) = 0 := by
  have hdVi : IntegrableOn dV periodicCurrentSquare (volume : Measure (ℝ × ℝ)) :=
    hdV.continuousOn.integrableOn_compact periodic_current_square_compact
  have hdUi : IntegrableOn dU periodicCurrentSquare (volume : Measure (ℝ × ℝ)) :=
    hdU.continuousOn.integrableOn_compact periodic_current_square_compact
  obtain ⟨hs0, ht0⟩ := periodic_current_square_partial_integrals_zero
    U V dV dU hdV hdU hs ht hV hU
  rw [integral_sub hdVi hdUi, hs0, ht0, sub_self]

/-- Genuine affine parameterization of the parallelogram. -/
def periodicCurrentCellPoint (x0 p q : PullbackPlane) (z : ℝ × ℝ) : PullbackPlane :=
  x0 + z.1 • p + z.2 • q

/-- The pullback one-form evaluated on a fixed physical tangent vector v.
With v=p this is J_s, and with v=q it is J_t. -/
def periodicCurrentCellCoeff (j : PullbackPlane → PullbackPlane)
    (x0 p q v : PullbackPlane) (z : ℝ × ℝ) : ℝ :=
  inner ℝ v (j (periodicCurrentCellPoint x0 p q z))

/-- Actual first-coordinate derivative on the parameter plane. -/
def periodicCurrentPartialS (j : PullbackPlane → PullbackPlane)
    (x0 p q v : PullbackPlane) (z : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => periodicCurrentCellCoeff j x0 p q v (s,z.2)) z.1

/-- Actual second-coordinate derivative on the parameter plane. -/
def periodicCurrentPartialT (j : PullbackPlane → PullbackPlane)
    (x0 p q v : PullbackPlane) (z : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => periodicCurrentCellCoeff j x0 p q v (z.1,t)) z.2

theorem periodic_current_cellPoint_continuous (x0 p q : PullbackPlane) :
    Continuous (periodicCurrentCellPoint x0 p q) := by
  unfold periodicCurrentCellPoint
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

/-- Chain rule for the first parameter, with a genuine derivative of the
line s -> x0 + s*p + t*q. -/
theorem periodic_current_cellCoeff_hasDerivAt_s
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (s t : ℝ) (hj : DifferentiableAt ℝ j (periodicCurrentCellPoint x0 p q (s,t))) :
    HasDerivAt (fun r : ℝ => periodicCurrentCellCoeff j x0 p q v (r,t))
      (inner ℝ v (fderiv ℝ j (periodicCurrentCellPoint x0 p q (s,t)) p)) s := by
  have hx : HasDerivAt (fun r : ℝ => periodicCurrentCellPoint x0 p q (r,t)) p s := by
    simpa only [periodicCurrentCellPoint, one_smul] using
      (((hasDerivAt_id' s).smul_const p).const_add x0).add_const (t • q)
  have hcomp : HasDerivAt (fun r : ℝ => j (periodicCurrentCellPoint x0 p q (r,t)))
      (fderiv ℝ j (periodicCurrentCellPoint x0 p q (s,t)) p) s :=
    hj.hasFDerivAt.comp_hasDerivAt s hx
  have hv : HasFDerivAt (fun y : PullbackPlane => inner ℝ v y) (innerSL ℝ v)
      (j (periodicCurrentCellPoint x0 p q (s,t))) := (innerSL ℝ v).hasFDerivAt
  exact hv.comp_hasDerivAt s hcomp

/-- Chain rule for the second parameter. -/
theorem periodic_current_cellCoeff_hasDerivAt_t
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (s t : ℝ) (hj : DifferentiableAt ℝ j (periodicCurrentCellPoint x0 p q (s,t))) :
    HasDerivAt (fun r : ℝ => periodicCurrentCellCoeff j x0 p q v (s,r))
      (inner ℝ v (fderiv ℝ j (periodicCurrentCellPoint x0 p q (s,t)) q)) t := by
  have hx : HasDerivAt (fun r : ℝ => periodicCurrentCellPoint x0 p q (s,r)) q t := by
    simpa only [periodicCurrentCellPoint, one_smul] using
      ((hasDerivAt_id' t).smul_const q).const_add (x0 + s • p)
  have hcomp : HasDerivAt (fun r : ℝ => j (periodicCurrentCellPoint x0 p q (s,r)))
      (fderiv ℝ j (periodicCurrentCellPoint x0 p q (s,t)) q) t :=
    hj.hasFDerivAt.comp_hasDerivAt t hx
  have hv : HasFDerivAt (fun y : PullbackPlane => inner ℝ v y) (innerSL ℝ v)
      (j (periodicCurrentCellPoint x0 p q (s,t))) := (innerSL ℝ v).hasFDerivAt
  exact hv.comp_hasDerivAt t hcomp

theorem periodic_current_partial_s_eq
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (z : ℝ × ℝ) (hj : DifferentiableAt ℝ j (periodicCurrentCellPoint x0 p q z)) :
    periodicCurrentPartialS j x0 p q v z =
      inner ℝ v (fderiv ℝ j (periodicCurrentCellPoint x0 p q z) p) := by
  rcases z with ⟨s,t⟩
  exact (periodic_current_cellCoeff_hasDerivAt_s j x0 p q v s t hj).deriv

theorem periodic_current_partial_t_eq
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (z : ℝ × ℝ) (hj : DifferentiableAt ℝ j (periodicCurrentCellPoint x0 p q z)) :
    periodicCurrentPartialT j x0 p q v z =
      inner ℝ v (fderiv ℝ j (periodicCurrentCellPoint x0 p q z) q) := by
  rcases z with ⟨s,t⟩
  exact (periodic_current_cellCoeff_hasDerivAt_t j x0 p q v s t hj).deriv

/-- Continuity of the directional derivative expression, using the actual
continuous linear evaluation map on the space of Fréchet derivatives. -/
theorem periodic_current_directional_continuous
    (j : PullbackPlane → PullbackPlane) (x0 p q v w : PullbackPlane)
    (hj : ContDiff ℝ 1 j) :
    Continuous (fun z : ℝ × ℝ =>
      inner ℝ v (fderiv ℝ j (periodicCurrentCellPoint x0 p q z) w)) := by
  have hD : Continuous (fderiv ℝ j) :=
    (hj.fderiv_right (m := 0) (by norm_num)).continuous
  let ev : (PullbackPlane →L[ℝ] PullbackPlane) →L[ℝ] PullbackPlane :=
    ContinuousLinearMap.apply ℝ PullbackPlane w
  exact (innerSL ℝ v).continuous.comp
    (ev.continuous.comp (hD.comp (periodic_current_cellPoint_continuous x0 p q)))

theorem periodic_current_partial_s_continuous
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (hj : ContDiff ℝ 1 j) : Continuous (periodicCurrentPartialS j x0 p q v) := by
  have he : periodicCurrentPartialS j x0 p q v = (fun z : ℝ × ℝ =>
      inner ℝ v (fderiv ℝ j (periodicCurrentCellPoint x0 p q z) p)) := by
    funext z
    exact periodic_current_partial_s_eq j x0 p q v z
      (hj.differentiable (by norm_num) _)
  rw [he]
  exact periodic_current_directional_continuous j x0 p q v p hj

theorem periodic_current_partial_t_continuous
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (hj : ContDiff ℝ 1 j) : Continuous (periodicCurrentPartialT j x0 p q v) := by
  have he : periodicCurrentPartialT j x0 p q v = (fun z : ℝ × ℝ =>
      inner ℝ v (fderiv ℝ j (periodicCurrentCellPoint x0 p q z) q)) := by
    funext z
    exact periodic_current_partial_t_eq j x0 p q v z
      (hj.differentiable (by norm_num) _)
  rw [he]
  exact periodic_current_directional_continuous j x0 p q v q hj

/-- The p-periodicity supplies the endpoint equality for the t coefficient. -/
theorem periodic_current_cellCoeff_s_endpoints
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (hp : ∀ x, j (x + p) = j x) (t : ℝ) :
    periodicCurrentCellCoeff j x0 p q v (1,t) =
      periodicCurrentCellCoeff j x0 p q v (0,t) := by
  have hx : periodicCurrentCellPoint x0 p q (1,t) =
      periodicCurrentCellPoint x0 p q (0,t) + p := by
    simp only [periodicCurrentCellPoint, one_smul, zero_smul, add_zero] <;> abel
  simp only [periodicCurrentCellCoeff, hx, hp]

/-- The q-periodicity supplies the endpoint equality for the s coefficient. -/
theorem periodic_current_cellCoeff_t_endpoints
    (j : PullbackPlane → PullbackPlane) (x0 p q v : PullbackPlane)
    (hq : ∀ x, j (x + q) = j x) (s : ℝ) :
    periodicCurrentCellCoeff j x0 p q v (s,1) =
      periodicCurrentCellCoeff j x0 p q v (s,0) := by
  have hx : periodicCurrentCellPoint x0 p q (s,1) =
      periodicCurrentCellPoint x0 p q (s,0) + q := by
    simp [periodicCurrentCellPoint]
  simp only [periodicCurrentCellCoeff, hx, hq]

/-- MAIN FTC theorem: the integral of the actual exterior derivative of
the pulled-back periodic current vanishes on [0,1]^2. -/
theorem periodic_current_boundary_cancellation
    (j : PullbackPlane → PullbackPlane) (x0 p q : PullbackPlane)
    (hj : ContDiff ℝ 1 j)
    (hp : ∀ x, j (x + p) = j x) (hq : ∀ x, j (x + q) = j x) :
    (∫ z in periodicCurrentSquare,
      (periodicCurrentPartialS j x0 p q q z -
        periodicCurrentPartialT j x0 p q p z)) = 0 := by
  apply periodic_current_square_partial_difference_zero
    (periodicCurrentCellCoeff j x0 p q p) (periodicCurrentCellCoeff j x0 p q q)
    (periodicCurrentPartialS j x0 p q q) (periodicCurrentPartialT j x0 p q p)
    (periodic_current_partial_s_continuous j x0 p q q hj)
    (periodic_current_partial_t_continuous j x0 p q p hj)
  · intro s t
    have hd := periodic_current_cellCoeff_hasDerivAt_s j x0 p q q s t
      (hj.differentiable (by norm_num) _)
    change HasDerivAt (fun r : ℝ => periodicCurrentCellCoeff j x0 p q q (r,t))
      (deriv (fun r : ℝ => periodicCurrentCellCoeff j x0 p q q (r,t)) s) s
    rw [hd.deriv]
    exact hd
  · intro s t
    have hd := periodic_current_cellCoeff_hasDerivAt_t j x0 p q p s t
      (hj.differentiable (by norm_num) _)
    change HasDerivAt (fun r : ℝ => periodicCurrentCellCoeff j x0 p q p (s,r))
      (deriv (fun r : ℝ => periodicCurrentCellCoeff j x0 p q p (s,r)) t) t
    rw [hd.deriv]
    exact hd
  · exact periodic_current_cellCoeff_s_endpoints j x0 p q q hp
  · exact periodic_current_cellCoeff_t_endpoints j x0 p q p hq

/-- The actual standard orthonormal coordinate decomposition. -/
theorem periodic_current_basis_expand (v : PullbackPlane) :
    v 0 • kineticCurrentBasis 0 + v 1 • kineticCurrentBasis 1 = v := by
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr, kineticCurrentBasis] using
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v

/-- Express the actual pairing using the actual column matrix of a CLM. -/
theorem periodic_current_pairing_column_matrix (L : PullbackCLM)
    (v w : PullbackPlane) :
    inner ℝ v (L w) =
      v 0 * (w 0 * pullbackColumnMatrix L 0 0 + w 1 * pullbackColumnMatrix L 0 1) +
      v 1 * (w 0 * pullbackColumnMatrix L 1 0 + w 1 * pullbackColumnMatrix L 1 1) := by
  calc
    inner ℝ v (L w) =
        inner ℝ (v 0 • kineticCurrentBasis 0 + v 1 • kineticCurrentBasis 1)
          (L (w 0 • kineticCurrentBasis 0 + w 1 • kineticCurrentBasis 1)) := by
      rw [periodic_current_basis_expand v, periodic_current_basis_expand w]
    _ = _ := by
      simp only [kineticCurrentBasis, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, EuclideanSpace.basisFun_inner,
        pullbackColumnMatrix_apply] <;> ring

/-- Pointwise signed curl pullback: the determinant is that of the
physical columns p,q; the curl is the imported actual fderiv matrix curl.
No assumption of nondegeneracy is needed for this identity. -/
theorem periodic_current_curl_pullback
    (j : PullbackPlane → PullbackPlane) (x0 p q : PullbackPlane) (z : ℝ × ℝ)
    (hj : DifferentiableAt ℝ j (periodicCurrentCellPoint x0 p q z)) :
    periodicCurrentPartialS j x0 p q q z - periodicCurrentPartialT j x0 p q p z =
      magneticPlanarDet p q * planarCurl j (periodicCurrentCellPoint x0 p q z) := by
  rw [periodic_current_partial_s_eq j x0 p q q z hj,
    periodic_current_partial_t_eq j x0 p q p z hj]
  simp only [periodic_current_pairing_column_matrix, magneticPlanarDet, planarCurl]
  ring

/-- The signed physical curl, composed with the cell parameterization,
has zero integral with its exact oriented determinant factor. -/
theorem periodic_current_weighted_curl_integral_zero
    (j : PullbackPlane → PullbackPlane) (x0 p q : PullbackPlane)
    (hj : ContDiff ℝ 1 j)
    (hp : ∀ x, j (x + p) = j x) (hq : ∀ x, j (x + q) = j x) :
    (∫ z in periodicCurrentSquare,
      magneticPlanarDet p q * planarCurl j (periodicCurrentCellPoint x0 p q z)) = 0 := by
  calc
    (∫ z in periodicCurrentSquare,
        magneticPlanarDet p q * planarCurl j (periodicCurrentCellPoint x0 p q z)) =
      ∫ z in periodicCurrentSquare,
        (periodicCurrentPartialS j x0 p q q z - periodicCurrentPartialT j x0 p q p z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z =>
        (periodic_current_curl_pullback j x0 p q z
          (hj.differentiable (by norm_num) _)).symm)
    _ = 0 := periodic_current_boundary_cancellation j x0 p q hj hp hq

/-- With nonzero area (in particular with positive orientation), the
unweighted curl composed with the parameterization also integrates to zero. -/
theorem periodic_current_curl_integral_zero
    (j : PullbackPlane → PullbackPlane) (x0 p q : PullbackPlane)
    (hj : ContDiff ℝ 1 j) (hdet : magneticPlanarDet p q ≠ 0)
    (hp : ∀ x, j (x + p) = j x) (hq : ∀ x, j (x + q) = j x) :
    (∫ z in periodicCurrentSquare, planarCurl j (periodicCurrentCellPoint x0 p q z)) = 0 := by
  have hz := periodic_current_weighted_curl_integral_zero j x0 p q hj hp hq
  rw [integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hdet

/-- Bundle the original kinetic-current coefficients into a genuine
Euclidean vector field, without changing the preceding definition. -/
def periodicKineticCurrentField (ψ : PullbackPlane → ℂ)
    (A : PullbackPlane → PullbackPlane) (x : PullbackPlane) : PullbackPlane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => planarKineticCurrent ψ A x i)

/-- The actual curl of this bundled field is exactly the two actual
current partials occurring in covariant_kinetic_current_identity. -/
theorem periodic_kinetic_current_field_curl
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane) (x : PullbackPlane)
    (hj : DifferentiableAt ℝ (periodicKineticCurrentField ψ A) x) :
    planarCurl (periodicKineticCurrentField ψ A) x =
      planarKineticCurrentPartial ψ A x 0 1 - planarKineticCurrentPartial ψ A x 1 0 := by
  have hcoord (i : Fin 2) : fderiv ℝ (fun y => planarKineticCurrent ψ A y i) x =
      (EuclideanSpace.proj i).comp (fderiv ℝ (periodicKineticCurrentField ψ A) x) := by
    have h : HasFDerivAt (fun y => planarKineticCurrent ψ A y i)
        ((EuclideanSpace.proj i).comp (fderiv ℝ (periodicKineticCurrentField ψ A) x)) x := by
      have hh := (EuclideanSpace.proj i : PullbackPlane →L[ℝ] ℝ).hasFDerivAt.comp x
        hj.hasFDerivAt
      exact hh
    exact h.fderiv
  simp only [planarCurl, pullbackColumnMatrix_apply, planarKineticCurrentPartial,
    hcoord, ContinuousLinearMap.comp_apply, kineticCurrentBasis, EuclideanSpace.coe_proj]

/-- Explicit bridge to the defect in the previously established pointwise
kinetic identity. Only the current's C^1 regularity and the two ordinary
periodicities are required; they are not inferred from a scalar phase law. -/
theorem periodic_kinetic_current_defect_integral_zero
    (ψ : PullbackPlane → ℂ) (A : PullbackPlane → PullbackPlane)
    (x0 p q : PullbackPlane)
    (hj : ContDiff ℝ 1 (periodicKineticCurrentField ψ A))
    (hp : ∀ x, periodicKineticCurrentField ψ A (x + p) = periodicKineticCurrentField ψ A x)
    (hq : ∀ x, periodicKineticCurrentField ψ A (x + q) = periodicKineticCurrentField ψ A x) :
    (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
      (planarKineticCurrentPartial ψ A (periodicCurrentCellPoint x0 p q z) 0 1 -
        planarKineticCurrentPartial ψ A (periodicCurrentCellPoint x0 p q z) 1 0)) = 0 := by
  calc
    (∫ z in periodicCurrentSquare, magneticPlanarDet p q *
        (planarKineticCurrentPartial ψ A (periodicCurrentCellPoint x0 p q z) 0 1 -
          planarKineticCurrentPartial ψ A (periodicCurrentCellPoint x0 p q z) 1 0)) =
      ∫ z in periodicCurrentSquare, magneticPlanarDet p q *
        planarCurl (periodicKineticCurrentField ψ A) (periodicCurrentCellPoint x0 p q z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => congrArg (fun a : ℝ => magneticPlanarDet p q * a)
        (periodic_kinetic_current_field_curl ψ A (periodicCurrentCellPoint x0 p q z)
          (hj.differentiable (by norm_num) _)).symm)
    _ = 0 := periodic_current_weighted_curl_integral_zero
      (periodicKineticCurrentField ψ A) x0 p q hj hp hq

end Abrikosov

#print axioms Abrikosov.periodic_current_square_measure
#print axioms Abrikosov.periodic_current_interval_deriv_zero
#print axioms Abrikosov.periodic_current_square_partial_integrals_zero
#print axioms Abrikosov.periodic_current_square_partial_difference_zero
#print axioms Abrikosov.periodic_current_cellCoeff_hasDerivAt_s
#print axioms Abrikosov.periodic_current_cellCoeff_hasDerivAt_t
#print axioms Abrikosov.periodic_current_partial_s_continuous
#print axioms Abrikosov.periodic_current_partial_t_continuous
#print axioms Abrikosov.periodic_current_boundary_cancellation
#print axioms Abrikosov.periodic_current_pairing_column_matrix
#print axioms Abrikosov.periodic_current_curl_pullback
#print axioms Abrikosov.periodic_current_weighted_curl_integral_zero
#print axioms Abrikosov.periodic_current_curl_integral_zero
#print axioms Abrikosov.periodic_kinetic_current_field_curl
#print axioms Abrikosov.periodic_kinetic_current_defect_integral_zero
