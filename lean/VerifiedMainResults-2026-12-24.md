# Independent Lean replay — 2026-12-24

Toolchain: Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Both supplied sources were independently compiled against those pinned dependencies. Exit status was 0 for each, with no warnings or errors. No sorry/admit/custom axioms in the supplied proof sources.

## Abrikosov, Section 5: primitive-cell branch (partial)

- [Original source archive](Abrikosov_Section5_PrimitiveCell_Lean4331_verified.zip), SHA-256 `2a19c80c511a18b7d8288e030ba6a12a16beeb711e8bff1a07deff5b37066ae5`.
- 1,142 lines in the Lean module; 24 audited declarations. The summary theorem is `AbrikosovBulkSec5.abrikosov_section5_primitive_cell_summary`.
- Covers the primitive-cell scalar/magnetic energy algebra, parity, first and second directional derivatives along real lines, Hessian coercivity under the explicit assumptions, and explicit triangular block inverse. It does not construct the analytic functional spaces, prove a smooth branch by the implicit function theorem, or settle the full periodic/global GL minimization conjecture.

Axiom audit:

```text
'AbrikosovBulkSec5.chiral_kinetic_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.phys_density_complete_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.mPhys_eq_mRes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.rescaled_energy_density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.rescaled_energy_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.covariant_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.mRes_eq_delta_sq_mul_mFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.rescaled_eq_cellDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.rescaled_integral_eq_cellFunctional' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.cellFunctional_even_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.abrikosov_b_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.f0_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.mFactor_crit_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.cellFunctional_crit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.cellFunctional_first_deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.cellFunctional_second_deriv_eq_hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.magnetic_quad_orthogonal_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.hessian_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.hessian_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.hessian_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.triangularBlockInv_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.triangularBlockInv_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.triangularBlockInv_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbrikosovBulkSec5.abrikosov_section5_primitive_cell_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Lin renorming, Question 4 (main results)

- [Source](LinRenormingQ4.lean), SHA-256 `906ab5fd6ac1217e7146bd0b1ee8ba01775d16010b9fe0ce90dd4b21056b3d05`.
- 2,499 lines; nine audited declarations, including `LinRenormingQ4.thm_exact` and `LinRenormingQ4.thm_small`.
- Both main theorems of the [manuscript](../24791222-lin-renorming-q4.pdf): norm equivalence and the fixed-point-free Lipschitz self-map on the full renormed ℓ¹ closed unit ball, uniform asymptotic regularity, exact binomial displacement, and the arbitrarily small one-step Lipschitz excess with iterate bound. This is not a nonexpansive-map or positive-minimal-displacement result.

Axiom audit:

```text
'LinRenormingQ4.linGamma_isLinWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.gammaNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.gammaNorm_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.gammaNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.gammaNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.gamma_zero_mul_norm_le_gammaNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.gammaNorm_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.thm_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinRenormingQ4.thm_small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Ball Markov duality, Theorems 1 and 2

- [Original full source archive](Ball_Markov_Duality_Full_Lean4331_verified.zip), SHA-256 `369d4c08363d869c0b6be5479f616b1d5897e89bcf5a06226261a7aff48ab9e2`.
- Seventeen project modules, 4,624 lines, plus root imports and separate audit files. Independent replay: `lake build` completed successfully (8,724 jobs, exit 0), with 72 nonfatal linter/deprecation warnings and no errors; `lake env lean AuditFull.lean` exited 0. No sorry/admit/custom axioms in the proof modules.
- Theorem 1: both type–cotype dual estimates and optimal prefactor 1 in the manuscript normalization. Theorem 2: finite extension, extension on arbitrary pseudometric sources into nontrivial strong duals and canonically reflexive real targets under the stated type/cotype bounds (Lipschitz constant m c L), dual corollary expressed in Markov type constants, and sharpness. This is not a formal proof of a separate Ball renorming conjecture.
- The unmodified supplied ZIP still contains the earlier README and AXIOMS.txt from the Theorem 1-only release; the actual replay below uses the new AuditFull.lean and includes the additional modules.

Axiom audit:
```text
'MarkovDuality.theorem_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.Trace.trace_type_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.Trace.trace_cotype_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.finite_lipschitz_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.dual_lipschitz_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.reflexive_lipschitz_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.theorem_two_corollary' depends on axioms: [propext, Classical.choice, Quot.sound]
'MarkovDuality.theorem_two_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
```
