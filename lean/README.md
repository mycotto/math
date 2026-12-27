# Lean Formalization Index

The formal statement in each file defines its scope. A formalized lemma or endpoint does not verify a whole manuscript. Existing file paths are unchanged, including local imports and links.

[Complete conjectures](../solved-conjectures/) · [Related problems](../related-problems/) · [James theorem index](JamesLeanIndex.md) · [Brownian exit time](mo-91179/)

| Start here | What it covers |
| --- | --- |
| [Coverage by original problem](#coverage-by-original-problem) | Original statements, manuscript theorems, partial results and lemmas. |
| [Lean sources by problem](SOURCES.md) | 299 indexed entries in 35 groups. |
| [Build and verification notes](VERIFICATION.md) | Pinned versions, reproduction instructions and detailed scope notes. |

## Coverage by original problem

**Main result** = the linked Lean proof reaches the exact target named in the coverage column (either the original statement or a specified manuscript theorem); a refutation is complete for the universal claim it disproves. **Partial result** = a special case, endpoint, or related theorem, not the full original problem. **Lemmas only** = supporting identities or estimates, not the target theorem. **No public Lean proof indexed** = the linked evidence is a manuscript or a separate certificate, not an end-to-end Lean proof in this repository.

Labels describe the exact scope in the middle column, not an entire paper, peer review, or acceptance by an external problem tracker. Compilation and axiom evidence come from the linked project and audit notes; adding an index entry does not rerun Lean. [Browse every public Lean source and source archive by problem](#source-inventory-by-problem).

### Main results and counterexamples

| Original problem | Exact coverage | Lean proof |
| --- | --- | --- |
| Abraham–Bonnet–Kubiś first conjecture | **Main result (original conjecture).** Every wqo is a countable union of bqo suborders, stated directly using barriers, plus the finite-coordinate strengthening. Does not cover the second Boolean-generation conjecture. | [Lean archive](ABK_First_Conjecture_Lean4331.zip) · [Build and scope audit](ABK_First_Conjecture-Audit.md) · `ABK.abk_conjecture_one_barriers` |
| Goebel–Kirk fixed-point threshold in real Hilbert spaces | **Main result.** Theorem 1: fixed points below π/2 for uniformly Lipschitz iterates on nonempty bounded closed convex sets, and Baillon’s sharp example on the closed ℓ² unit ball. Does not formalize the longer manuscript’s extensions. | [Theorem 1 archive](GoebelKirk_Theorem1_Lean4331.zip) · `GoebelKirk.theorem1_complete` |
| Goebel’s Problems 18 and 5 in real c₀ | **Main result in the stated space.** Both archived threshold statements and their strict separation; not a general threshold for Banach spaces. | [c₀ archive](GoebelC0_ThresholdSeparation_Lean4331.zip) · `GoebelC0.goebel_strict_separation` |
| Nehari extension on ℓᵖ | **Main result (Theorem 1, counterexample).** The explicit lacunary sequence gives a compact Hankel operator and no bounded matching bilateral extension for 1 < p < ∞, p ≠ 2. The general lacunarity result in Theorem 2 is outside the archive. | [Nehari archive](Nehari_Theorem1_Lean4331.zip) · `NehariPartial.theorem1` |
| Euclidean integer-lattice Lipschitz extension | **Main result (Theorem 1).** Both the general product of consecutive integer intervals and finite boxes, with the lower and upper bounds of order n^(1/6); not arbitrary subsets of Euclidean space or the manuscript's separate internal-extension estimate. | [Source](EuclideanLatticeAll.lean) · [Build and axiom audit](EuclideanLatticeAll-Audit.md) · `EuclideanLattice.thm_main_box` and `EuclideanLattice.thm_main_unitCubeBox` |
| Ball’s Markov type–cotype dual estimate and Lipschitz extension | **Main results (Theorems 1 and 2).** Markov type–cotype duality with sharp prefactor 1 and Lipschitz extension to dual and canonically reflexive real Banach targets in the stated normalization, including sharpness. | [Full verified archive](Ball_Markov_Duality_Full_Lean4331_verified.zip) · [Earlier Theorem 1 archive](Ball_Markov_Duality_Lean4331.zip) · [Independent audit](VerifiedMainResults-2026-12-24.md) |
| Five-dimensional Banach–Mazur distance between ℓ¹ and ℓ∞ | **Main result of the upper-bound paper.** Exact witness norms and a strict upper bound; not the exact distance. | [Banach–Mazur archive](Banach_Mazur_5_Lean4331.zip) · `BanachMazur5.main_theorem` |
| [MathOverflow 54568](https://mathoverflow.net/questions/54568), Petrunin’s closed four-ball projection | **Main result.** An embedding of the closed four-ball in S² × ℝ² whose projection to S² is open. | [Four-ball archive](FourBall_OpenProjection_Lean4331.zip) · `FourBall.closed_four_ball_open_projection` |
| [MathOverflow 91179](https://mathoverflow.net/questions/91179), correlated Brownian square exit | **Main result.** v3 reaches the mean exit-time formula from the center for all correlations, including both degenerate endpoints; not a claim about the full exit-time law. | [v3 scope, source, and audits](mo-91179/) · `BrownianSquareTarget.squareMeanEqualsSeries_verified` |
| MathOverflow 233102, uniform Kolmogorov-width product inequality | **Main result (counterexample).** Quantitative Theorem 1.1 and the failure of the uniform lower bound over each of ℝ and ℂ; not a claim of external PR acceptance. | [Both-field archive](KolmogorovWidthProduct_Lean4331_verified.zip) · [Independent audit](KolmogorovWidthProduct-Audit.md) · [Earlier real proof](../mo-233102.lean) |
| Finch Problem 3, distance energy on the boundary of the 2:1 ellipse | **Main result in the 2:1 setting.** A unique, full-support maximizing probability measure and the stated signed-measure extension; not an arbitrary ellipse theorem. | [Elliptic energy archive](Finch_Ellipse_2to1_Lean4331.zip) · `Finch3.repositoryConclusion_proved` |
| Finch Problem 8, signed distance-energy equality | **Main result (counterexample).** A strict gap for all signed mass-one measures on the filled unit square. The actual extremizers are not classified here. | [Square archive](Finch_Square_Distance_Energy_Lean4331.zip) · `FinchSquare.square_counterexample` |
| Path maximality for the tree hitting-time index | **Main result (Theorem 1).** Both local branch improvement and the path’s unique global maximum among finite trees up to isomorphism; not general graphs or the separate formula for the maximum. | [Tree archive](Tree_Hitting_Time_Lean4331_verified.zip) · `HittingTree.manuscript_theorem_1` |
| Fiore–Nasr–Stone, Conjecture 6.8 | **Main result (counterexample).** A legal square-sided dice example omitted from the conjectured list, including after the prime swap. | [Source](mycotto_dice_6_8.lean) · `Mycotto.Dice.not_conjecture68` |
| Fiore–Nasr–Stone, Problem 5.13 | **Main result.** The ten-solution classification under the stated dice conventions; separate from Conjecture 6.8. | [Ten-solution archive](Fiore_Nasr_Stone_5_13_Lean_verified.zip) |
| [Gasull, Problem 21](https://arxiv.org/pdf/2012.02524#page=22), strict monotonicity | **Main result for the monotonicity question.** For independent standard real Gaussian coefficients, the probability that every complex root has negative real part strictly decreases at each degree n ≥ 1. The separate asymptotic-expansion question is not formalized. | [Verified archive](Gasull21_lean_proj.zip) · `Gasull21.gasull21_strict_mono` |
| Gasull, Problem 29 | **Main result (counterexample).** A 3-term/4-term system with at least 36 distinct nondegenerate real roots refutes the proposed bound 35. The minimum number of terms and exact total root count are not asserted. | [Gasull 29 archive](Gasull29_Lean4.33.1_verified.zip) |
| de Seguins Pazzis, Conjecture 2 | **Main result (counterexamples).** Reversible automorphisms not expressible as two involutions, over F₂ and F₃. | [F₂ source](mycotto_f2_reversibility.lean) · [F₃ archive](pazzis_f3_lean4331_source.zip) |
| Glück, Open Problem 2.5 (arXiv v1), the Levi property | **Main result (counterexample).** Supremum convergence of increasing nets does not imply the Levi property in the stated ordered Banach-space setting. | [Source](Gluck25.lean) · `counterexample` |
| Amleh–Camouzis–Ladas (2008), Part 1, Conjecture 12.1 | **Main result.** Global asymptotic stability, including nonnegative boundary initial data. | [ACL 12.1 archive](ACL12_Conjecture_12_1_Lean4331.zip) |
| Amleh–Camouzis–Ladas, Part 2, Conjectures 2.3, 4.3, 11.1, 14.1, 16.1 | **Main results.** Convergence under the respective original recurrence and admissibility hypotheses; each number refers to a different statement. | [2.3](mycotto_acl_2_3.lean) · [4.3 and 14.1](mycotto_acl_4_3_14_1.lean) · [11.1](mycotto_acl_11_1.lean) · [16.1](mycotto_acl_16_1.lean) |
| Amleh–Camouzis–Ladas, Part 2, Open Problem 6.2 | **Main result.** Explicit limit for the specified parameters and all nonnegative initial data. | [ACL 6.2 archive](ACL62-OpenProblem-6.2-Lean-4.33.1-verified.zip) |
| Amleh–Camouzis–Ladas, Part 2, Open Problem 17.2 | **Main result.** Divergence threshold and the three first-order regimes on the critical line. | [Threshold archive](RecurrenceThreshold_Lean4_33_1.zip) |
| Drymonis–Kostrov–Kudlak (2012), Conjecture 1.4 | **Main result.** Global convergence for the displayed product-type recurrence (1.5) at every positive order. | [DKK archive](DKK_Conjecture_1_4_Lean4331.zip) · `DKK.conjecture_1_4` |
| Dement’s three corrected identities, OEIS A007655 | **Main result for the corrected statements.** All three identities with the corrected indexing for n ≥ 1, not the original uncorrected expressions. | [Source](Dement.lean) · `corrected` |
| OEIS A085928, digit-reversal recurrence | **Main result for the infinitude question.** Infinitely many terms are nonzero. This does not decide whether any individual term vanishes. | [Source](A085928.lean) · `infinitely_many_nonzero` |
| [Graffiti.pc Conjecture 321](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=188), total domination | **Main result.** Original threshold 1/3, sharp strict threshold 8/25, and the unique boundary exception up to isomorphism (the five-vertex path). | [Source](Graffiti321.lean) · [Build and axiom audit](Graffiti321-Audit.md) · `Graffiti321.conjecture_321` |

| Lin’s ℓ¹ renorming, Question 4 | **Main result.** Both exact and small-Lipschitz-constant constructions of fixed-point-free, uniformly asymptotically regular maps on the renormed ℓ¹ closed unit ball, for the specified Lin weights. | [Source](LinRenormingQ4.lean) · [Independent audit](VerifiedMainResults-2026-12-24.md) · [Simplex retraction](L1SimplexRetraction.lean) · [binomial variation](BinomialTV.lean) · [paper](../24791222-lin-renorming-q4.pdf) |

### Partial results and supporting lemmas

| Original problem | Exact coverage | Lean evidence |
| --- | --- | --- |
| Weak Manin upper bound for rational points | **Lemmas only.** Lean 4.33.1 compiled 16 audited auxiliary declarations; the original file contains nine `sorry` placeholders. The count and main theorem are not formalized. | [Source and audit](weak-manin/) · [paper](../related-problems/manin-mazur-vojta/) |
| Audenaert’s two-row Schatten norm compression conjecture | **Main result of the diagonal-block manuscript (Theorem 1); partial for the unrestricted conjecture.** All finite p ≥ 1 and the operator-norm endpoint for simultaneously rectangular-diagonalizable blocks, with convexity/concavity and sharpness; not arbitrary blocks or the paired row-Gram theorem. | [Verified diagonal-block archive](AudenaertDiagonalBlockCompression_Lean4331_verified.zip) · [Independent audit](AudenaertDiagonalBlockCompression-Audit.md) · [p = 1 archive](Audenaert_TraceNorm_Endpoint_Lean4331.zip) · [weighted Gram equality](AudenaertGramWeightedScalarEquality.lean) · [fourth-moment bound](AudenaertRankOneFourthMomentSquare.lean) · [fourth-moment equality](AudenaertRankOneFourthMomentEquality.lean) |
| Abrikosov triangular-lattice optimality and near-critical Ginzburg–Landau crystallization | **Partial result and supporting lemmas.** Section 5 primitive-cell energy expansion, parity, directional Hessian, coercivity and explicit block inverse; also periodic-cell, magnetic, LLL density, energy and prism statements. The analytic implicit-function construction is not formalized. The public modules listed here do not assemble the periodic triangular minimizer theorem, the global GL comparison, or the two-band optimum. | [Section 5 archive](Abrikosov_Section5_PrimitiveCell_Lean4331_verified.zip) · [Independent audit](VerifiedMainResults-2026-12-24.md) · [Single-band module notes](#abrikosov-triangular-states-revised-preprint) · [Two-band paper and separate certificates](../related-problems/abrikosov-half-coupling/) |
| Generalized Strohmer–Beaver / Faulhuber, Gaussian Gabor optimality | **Lemmas only.** Shell counts and index-three lattice algebra. The all-density claim is a separate computer-assisted preprint, not a fully Lean-checked theorem here. | [Hexagonal shell](HexagonalShell.lean) · [index three](GaborIndexThree.lean) · [paper](../Gaussian_Gabor_Hexagonal_Optimality.pdf) |
| Hertling local and Dimca at-infinity variance conjectures | **Lemmas only.** Finite-list variance, stability and matching estimates; these do not formalize the preprint’s singularity realizations or full counterexamples. | [Interval variance](HertlingSpectrumIntervalVariance.lean) · [finite matching audit](VerifiedFollowup-2026-12-08.md) · [preprint](../Newton-Spectra-Ma-Yicen-v4.pdf) |
| Brélivet–Hertling strong and weak moment conjectures | **Proof components only.** Correction-polynomial coefficients, model-moment estimates, and all-order analytic components of Lemma 1 and Theorems 3–4; not the full singularity statements or counterexamples. | [Strong Bernoulli project](StrongBernoulli_Lean4_Verified.zip) · [submitted build and audit scope](StrongBernoulli_Lean4-Audit.md) · [Fourth coefficient](BrelivetHertlingFourthCoeff.lean) · [sixth coefficient](BrelivetHertlingW3SixthMoment.lean) · [finite Yomdin certificate](YomdinFiniteCertificate.lean) |
| Douai’s minimum Ehrhart variance for reflexive polytopes | **Lemmas only.** Sylvester arithmetic, lower envelope and convergence rate. No Lean proof of geometric minimality over all reflexive polytopes is indexed. | [Arithmetic](DouaiSylvesterArithmetic.lean) · [envelope](DouaiSylvesterLowerEnvelope.lean) · [rate](DouaiSylvesterEnvelopeRate.lean) |
| Landau internal spectral gaps at flux p/3 | **Lemmas only.** Selected Weyl matrices, cyclic projection and scalar comparisons, not the full lattice classification. The classical schlicht-disk Landau constant is a different problem. | [Weyl matrices](LandauWeylThree.lean) · [projection](LandauThreeCycleProjection.lean) · [classification manuscript](../Landau_Thirds_Classification.pdf) |
| James-space fixed-point-free map and iterate bounds | **Lemmas only.** Diagonal iterates, limits, tail estimates and scalar step-profile maximum (the latter has a supplied build report, independent replay pending), not the full fixed-point-free map theorem. | [James theorem index](JamesLeanIndex.md) |
| Hilbert sphere retraction | **Partial result.** π/2-Lipschitz retraction of the closed half-ball onto the hemisphere, plus separate angular and multiplier lemmas. Not the full-sphere theorem. | [Hemisphere archive](Hilbert_Hemisphere_Retraction_Lean4331.zip) · [angular lower bound](SphereAngle.lean) · [multiplier moments](HilbertAffineMultiplierMoments.lean) |
| Gasull, Problem 12, period convexity | **Partial result.** Covers the manuscript’s main theorem for the missing-degree range 2n < m < 4n − 2, not the unrestricted original problem or the appendix’s exact counts. | [Gasull 12 archive](Gasull12_Period_Convexity_Lean4331.zip) |
| Center-symmetric Poncelet four-periodicity | **Main result of manuscript §3.** For a counterclockwise tangent lift satisfying `PonceletSetup`, every orbit has minimal period four iff `R(θ)⁻² + R(θ+π/2)⁻² = 1` for every θ. The geometric construction of the lift and the sextic irreducibility proof are not formalized here. | [Verified archive](PonceletCriterion.zip) · [Manuscript](../24725573-poncelet.pdf) |
| Gasull, Problems 23–24, Poncelet closure | **Partial result.** Four-step closure for the stated cubic oval family and perturbation range, not general curves. | [Poncelet archive](Poncelet_Cubic_FourStep_Lean_4.33.1.zip) |
| Gasull, Problem 26, nonzero cube moments | **Partial result.** Total degree at most three in arbitrary finite dimension, and independently all degrees in one unweighted variable. Neither proves the unrestricted multivariate statement. | [Cubic archive](CubicCubeMoments-Lean-4.33.1.zip) · [univariate archive](univariate-complex-moments.zip) |
| GNRS graph metrics | **Partial formalization.** K₅ local embedding, transport, two-block cut gluing, and conditional distortion bound. The global gluing existence theorem is still assumed; not a full K₃,₃-minor-free theorem. | [Scalar transport](GNRSCore.lean) · [Partial source archive](GNRS_K33_L1_Lean4331_partial.zip) · [Scope and supplied build report](GNRS_K33_L1_Scope.md) · [Paper](../24776572-gnrs-k33-l1.pdf) |
| Local lifting property for a product of free groups | **No public Lean proof indexed.** The linked negative result is a preprint. | [Paper](../24357973-failure-of-the-local-lifting-property-for-the-product-of-two-free-groups.pdf) |
| Congruent Number Problem / weak BSD | **No public Lean proof indexed.** The linked paper presents conditional criteria, not an unconditional proof. | [Conditional manuscript](../Absolute_Shtukas_and_Congruent_Numbers_EN.pdf) |

### Source inventory by problem

Browse the [source catalog](SOURCES.md) for standalone files, archives and project links. Source paths and imports are unchanged.

## Reproducing a check

Use the toolchain pinned by the individual proof. See [build and axiom-check instructions](VERIFICATION.md#reproducing-a-check) and [the December 8](VerifiedFollowup-2026-12-08.md) and [December 5](VerifiedFollowup-2026-12-05.md) batch notes.

## Original problem-to-proof index

See the [coverage table](#coverage-by-original-problem). A main result in the stated setting does not certify an entire paper.

### Abrikosov triangular states (revised preprint)

The indexed Lean sources cover supporting lemmas and the Section 5 primitive-cell algebra, directional Hessian and block-inverse results, but not the analytic implicit-function construction. See the [exact scope of verified modules](VERIFICATION.md#abrikosov-triangular-states-revised-preprint) and [all indexed Abrikosov sources](SOURCES.md#abrikosov-triangular-lattice-optimality-and-ginzburglandau-identities). The periodic triangular minimizer, the global near-critical comparison, and the two-band optimum are not established by these indexed Lean files.

<details>
<summary>Older verification links</summary>

<a name="verified-auxiliary-lemmas-2026-12-08"></a>

- [Verified auxiliary lemmas (2026-12-08)](VERIFICATION.md#verified-auxiliary-lemmas-2026-12-08)

<a name="verified-follow-up-lemmas-2026-12-05"></a>

- [Verified follow-up lemmas (2026-12-05)](VERIFICATION.md#verified-follow-up-lemmas-2026-12-05)

<a name="files-by-topic"></a>

- [Files by topic](VERIFICATION.md#files-by-topic)

<a name="dynamics-and-recurrences"></a>

- [Dynamics and recurrences](VERIFICATION.md#dynamics-and-recurrences)

<a name="functional-analysis-and-operator-theory"></a>

- [Functional analysis and operator theory](VERIFICATION.md#functional-analysis-and-operator-theory)

<a name="harmonic-analysis-and-plane-branches"></a>

- [Harmonic analysis and plane branches](VERIFICATION.md#harmonic-analysis-and-plane-branches)

<a name="geometry-probability-and-graph-theory"></a>

- [Geometry, probability and graph theory](VERIFICATION.md#geometry-probability-and-graph-theory)

<a name="algebra-combinatorics-and-polynomial-problems"></a>

- [Algebra, combinatorics and polynomial problems](VERIFICATION.md#algebra-combinatorics-and-polynomial-problems)

<a name="james-space-lemmas"></a>

- [James space lemmas](VERIFICATION.md#james-space-lemmas)

<a name="dedicated-project-and-cross-reference"></a>

- [Dedicated project and cross-reference](VERIFICATION.md#dedicated-project-and-cross-reference)

<a name="additional-verified-lemmas-2026-12-04"></a>

- [Additional verified lemmas (2026-12-04)](VERIFICATION.md#additional-verified-lemmas-2026-12-04)

<a name="verified-additions-2026-12-05"></a>

- [Verified additions: 2026-12-05](VERIFICATION.md#verified-additions-2026-12-05)

<a name="additional-verified-extensions"></a>

- [Additional verified extensions](VERIFICATION.md#additional-verified-extensions)

<a name="next-round-small-lemmas"></a>

- [Next-round small lemmas](VERIFICATION.md#next-round-small-lemmas)

<a name="weak-subsequences-and-unequal-splits"></a>

- [Weak subsequences and unequal splits](VERIFICATION.md#weak-subsequences-and-unequal-splits)

<a name="additional-verified-lemmas"></a>

- [Additional verified lemmas](VERIFICATION.md#additional-verified-lemmas)

<a name="hertling-endpoint-path-estimates"></a>

- [Hertling endpoint-path estimates](VERIFICATION.md#hertling-endpoint-path-estimates)

<a name="verified-additions-magnetic-boundary-and-stability-lemmas"></a>

- [Verified additions: magnetic boundary and stability lemmas](VERIFICATION.md#verified-additions-magnetic-boundary-and-stability-lemmas)

<a name="verified-additions-covariant-kinetic-identity-and-transport"></a>

- [Verified additions: covariant kinetic identity and transport](VERIFICATION.md#verified-additions-covariant-kinetic-identity-and-transport)

<a name="verified-additions-cell-boundary-cancellation-and-transport"></a>

- [Verified additions: cell boundary cancellation and transport](VERIFICATION.md#verified-additions-cell-boundary-cancellation-and-transport)

<a name="verified-additions-magnetic-current-and-quantitative-stability"></a>

- [Verified additions: magnetic current and quantitative stability](VERIFICATION.md#verified-additions-magnetic-current-and-quantitative-stability)

<a name="verified-additions-skew-cell-energy-sixth-trace-and-convex-matching"></a>

- [Verified additions: skew-cell energy, sixth trace, and convex matching](VERIFICATION.md#verified-additions-skew-cell-energy-sixth-trace-and-convex-matching)

<a name="verified-additions-crystal-cell-invariance-sixth-trace-and-convex-matching"></a>

- [Verified additions: crystal-cell invariance, sixth trace, and convex matching](VERIFICATION.md#verified-additions-crystal-cell-invariance-sixth-trace-and-convex-matching)

<a name="verified-additions-amplitude-scaling-trace-equality-and-matching-gaps"></a>

- [Verified additions: amplitude scaling, trace equality, and matching gaps](VERIFICATION.md#verified-additions-amplitude-scaling-trace-equality-and-matching-gaps)

<a name="verified-additions-cell-and-trace-estimates-and-matching-stability"></a>

- [Verified additions: cell and trace estimates, and matching stability](VERIFICATION.md#verified-additions-cell-and-trace-estimates-and-matching-stability)

<a name="verified-additions-lowest-level-density-trace-equality-and-matching-stability"></a>

- [Verified additions: lowest-level density, trace equality, and matching stability](VERIFICATION.md#verified-additions-lowest-level-density-trace-equality-and-matching-stability)

</details>
