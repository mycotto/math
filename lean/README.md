# Lean Formalization Index

The formal statement in each file defines its scope. A formalized lemma or endpoint does not verify a whole manuscript. Existing file paths are unchanged, including local imports and links.

[Complete conjectures](../solved-conjectures/) · [Related problems](../related-problems/) · [James theorem index](JamesLeanIndex.md) · [Brownian exit time](mo-91179/)

## Reproducing a check

Follow the pinned toolchain and instructions in each archive. Recent standalone proofs use Lean `4.33.1` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In the corresponding project, use `lake env lean /path/to/File.lean`; build local imports first when needed. Audit the exact declaration with `#print axioms`.

## Verified auxiliary lemmas (2026-12-08)

See the [32 checked Lean files and build notes](VerifiedFollowup-2026-12-08.md), covering Goebel–Kirk iteration, Audenaert Gram bounds, and Hertling finite matching costs.

## Verified follow-up lemmas (2026-12-05)

- **Audenaert, p = 4:** [general Hermitian diagonal-block equality](AudenaertP4GeneralDiagonalGramEquality.lean) with smaller-dimension bound, the Gram scalar condition, and both mixed products vanishing. See also the [zero-diagonal case](AudenaertP4ZeroDiagonalGramEquality.lean). This is not the full Schatten compression conjecture.
- **Goebel midpoint iteration:** [strong cluster convergence](GoebelMidpointCluster.lean), [bounded finite-dimensional orbits without an assumed fixed point](GoebelMidpointBoundedOrbit.lean), [residual little-o](GoebelMidpointResidualLittleO.lean), and [step displacement little-o](GoebelMidpointStepLittleO.lean).
- **Interval population variance:** [quantitative stability](HertlingIntervalQuantitativeStabilityCheck.lean) and [balanced-endpoint equality](HertlingIntervalEqualityClassification.lean). The [equal-size split bound](HertlingEqualHalfSampleVariance.lean) also controls the variance of two presplit half-samples. These are results for real lists, not the local Hertling conjecture.
- **Douai/Sylvester arithmetic, §25 of [Newton Spectra v4](https://doi.org/10.5281/zenodo.24862767):** [prefix reciprocal sum, recurrence, strict decrease, and exact values in dimensions 4–6](DouaiSylvesterArithmetic.lean). The [Sylvester lower envelope](DouaiSylvesterLowerEnvelope.lean) gives a strictly increasing lower bound and a two-sided bound for every tail. The [common real limit](DouaiSylvesterEnvelopeLimit.lean) has an explicit error bounded by the width of each enclosure. The [explicit rate](DouaiSylvesterEnvelopeRate.lean) gives doubly exponential certified widths and strict separation from both finite endpoints. These are arithmetic model results, not the geometric minimization theorem.

[Build order and verification scope](VerifiedFollowup-2026-12-05.md).

## Files by topic

### Dynamics and recurrences

- [`A085928.lean`](A085928.lean)
- [`ACL12_Conjecture_12_1_Lean4331.zip`](ACL12_Conjecture_12_1_Lean4331.zip)
- [`ACL62-OpenProblem-6.2-Lean-4.33.1-verified.zip`](ACL62-OpenProblem-6.2-Lean-4.33.1-verified.zip)
- [`DKK_Conjecture_1_4_Lean4331.zip`](DKK_Conjecture_1_4_Lean4331.zip)
- [`Dement.lean`](Dement.lean)
- [`RecurrenceThreshold_Lean4_33_1.zip`](RecurrenceThreshold_Lean4_33_1.zip)
- [`mycotto_acl_11_1.lean`](mycotto_acl_11_1.lean)
- [`mycotto_acl_16_1.lean`](mycotto_acl_16_1.lean)
- [`mycotto_acl_2_3.lean`](mycotto_acl_2_3.lean)
- [`mycotto_acl_4_3_14_1.lean`](mycotto_acl_4_3_14_1.lean)

### Functional analysis and operator theory

- [`Audenaert_TraceNorm_Endpoint_Lean4331.zip`](Audenaert_TraceNorm_Endpoint_Lean4331.zip)
- [`Ball_Markov_Duality_Lean4331.zip`](Ball_Markov_Duality_Lean4331.zip)
- [`Banach_Mazur_5_Lean4331.zip`](Banach_Mazur_5_Lean4331.zip)
- [`BinomialTV.lean`](BinomialTV.lean)
- [`Gluck25.lean`](Gluck25.lean)
- [`GoebelBallInverse.lean`](GoebelBallInverse.lean)
- [`GoebelBallNorm.lean`](GoebelBallNorm.lean)
- [`GoebelC0_ThresholdSeparation_Lean4331.zip`](GoebelC0_ThresholdSeparation_Lean4331.zip)
- [`GoebelKirk_Theorem1_Lean4331.zip`](GoebelKirk_Theorem1_Lean4331.zip)
- [`GoebelScalarUpperBound.lean`](GoebelScalarUpperBound.lean)
- [`GramEntryBound.lean`](GramEntryBound.lean)
- [`HilbertAffineMultiplierMoments.lean`](HilbertAffineMultiplierMoments.lean)
- [`Hilbert_Hemisphere_Retraction_Lean4331.zip`](Hilbert_Hemisphere_Retraction_Lean4331.zip)
- [`InvolutionMidpointDisplacement.lean`](InvolutionMidpointDisplacement.lean)
- [`Nehari_Theorem1_Lean4331.zip`](Nehari_Theorem1_Lean4331.zip)
- [`QuasinilpotentEnvelope.lean`](QuasinilpotentEnvelope.lean)
- [`SinhRatioMonotone.lean`](SinhRatioMonotone.lean)
- [`TwoPointConcavity.lean`](TwoPointConcavity.lean)

### Harmonic analysis and plane branches

- [`GaborIndexThree.lean`](GaborIndexThree.lean) — index-three lattice parametrization and exact quadratic-form scaling.
- [`BernoulliPowerDifference.lean`](BernoulliPowerDifference.lean) — real power-difference bound and strict form.
- [`HexagonalShell.lean`](HexagonalShell.lean)
- [`CenteredRectangle.lean`](CenteredRectangle.lean)

### Geometry, probability and graph theory

- [`Finch_Ellipse_2to1_Lean4331.zip`](Finch_Ellipse_2to1_Lean4331.zip)
- [`Finch_Square_Distance_Energy_Lean4331.zip`](Finch_Square_Distance_Energy_Lean4331.zip)
- [`FourBall_OpenProjection_Lean4331.zip`](FourBall_OpenProjection_Lean4331.zip)
- [`GNRSCore.lean`](GNRSCore.lean)
- [`Poncelet_Cubic_FourStep_Lean_4.33.1.zip`](Poncelet_Cubic_FourStep_Lean_4.33.1.zip)
- [`SharedRounding.lean`](SharedRounding.lean)
- [`SphereAngle.lean`](SphereAngle.lean)
- [`Tree_Hitting_Time_Lean4331_verified.zip`](Tree_Hitting_Time_Lean4331_verified.zip)

### Algebra, combinatorics and polynomial problems

- [`ConeRetractionCoefficient.lean`](ConeRetractionCoefficient.lean)
- [`CubicCubeMoments-Lean-4.33.1.zip`](CubicCubeMoments-Lean-4.33.1.zip)
- [`Fiore_Nasr_Stone_5_13_Lean_verified.zip`](Fiore_Nasr_Stone_5_13_Lean_verified.zip)
- [`Gasull12_Period_Convexity_Lean4331.zip`](Gasull12_Period_Convexity_Lean4331.zip)
- [`Gasull29_Lean4.33.1_verified.zip`](Gasull29_Lean4.33.1_verified.zip)
- [`mycotto_dice_6_8.lean`](mycotto_dice_6_8.lean)
- [`mycotto_f2_reversibility.lean`](mycotto_f2_reversibility.lean)
- [`pazzis_f3_lean4331_source.zip`](pazzis_f3_lean4331_source.zip)
- [`univariate-complex-moments.zip`](univariate-complex-moments.zip)

### James space lemmas

- [`JamesDiagonalFixedCoordinate.lean`](JamesDiagonalFixedCoordinate.lean)
- [`JamesDiagonalIterate.lean`](JamesDiagonalIterate.lean)
- [`JamesDiagonalOrderInterval.lean`](JamesDiagonalOrderInterval.lean)
- [`JamesDiagonalTendstoZero.lean`](JamesDiagonalTendstoZero.lean)
- [`JamesMonotoneVariation.lean`](JamesMonotoneVariation.lean)
- [`JamesRemoveMiddle.lean`](JamesRemoveMiddle.lean)
- [`JamesTailSupAntitone.lean`](JamesTailSupAntitone.lean)
- [`JamesTailSupDrop.lean`](JamesTailSupDrop.lean)
- [`JamesTailSupPosAttained.lean`](JamesTailSupPosAttained.lean)
- [`JamesTailSupRetraction.lean`](JamesTailSupRetraction.lean)
- [`JamesTailSupStability.lean`](JamesTailSupStability.lean)
- [`JamesTelescopingWeights.lean`](JamesTelescopingWeights.lean)

### Dedicated project and cross-reference

- [Brownian square exit time: scope and source](mo-91179/)
- [Kolmogorov-width counterexample (MO 233102)](../mo-233102.lean)

## Original problem-to-proof index

`0df444a360eaa60ab8c11dca51a86af692955474`. No proof obligations are left unfilled and no extra axioms are assumed. Only the result named in each row is claimed.

| Verified result | Original problem | Lean source |
| --- | --- | --- |
| A Counterexample to the Square-Sided Dice Conjecture | Fiore–Nasr–Stone, Conjecture 6.8 | [Source](mycotto_dice_6_8.lean) |
| Global Convergence for a Rational Recurrence with a Product Denominator and Unit Lag Coefficient | Amleh–Camouzis–Ladas (2008), Part 2, Conjecture 4.3 | [Source](mycotto_acl_4_3_14_1.lean) |
| Global Convergence for a Rational Recurrence with a Nonnegative Lag Coefficient | Amleh–Camouzis–Ladas (2008), Part 2, Conjecture 14.1 | [Source](mycotto_acl_4_3_14_1.lean) |
| Global Convergence for a Rational Recurrence with a Bilinear Numerator | Amleh–Camouzis–Ladas (2008), Part 2, Conjecture 2.3 | [Source](mycotto_acl_2_3.lean) |
| Global Convergence for a Second-Order Rational Recurrence with Reciprocal Terms | Amleh–Camouzis–Ladas (2008), Part 2, Conjecture 11.1 | [Source](mycotto_acl_11_1.lean) |
| Global Convergence for a Second-Order Rational Recurrence with a Linear Lag Term | Amleh–Camouzis–Ladas (2008), Part 2, Conjecture 16.1 | [Source](mycotto_acl_16_1.lean) |
| A Reversible Linear Automorphism over F₂ That Is Not a Product of Two Involutions | de Seguins Pazzis, Conjecture 2 | [Source](mycotto_f2_reversibility.lean) |
| A Seven-Monomial System with at Least 36 Distinct Nondegenerate Real Intersections | Gasull, Problem 29 | [Source archive](Gasull29_Lean4.33.1_verified.zip) |
| An Explicit Series for the Mean Exit Time of Correlated Brownian Motion from a Square | MathOverflow 91179, all correlations including the endpoints | [Source directory](mo-91179/) |
| A Counterexample to a Uniform Product Inequality for Kolmogorov Widths | MathOverflow 233102 | [Source](../mo-233102.lean) |
| A Pell-Equation Proof of Three Corrected Identities of Dement | OEIS A007655, corrected indexing | [Source](Dement.lean) |
| Infinitely Many Nonzero Terms in a Digit-Reversal Recurrence | OEIS A085928; whether an individual term vanishes is not addressed | [Source](A085928.lean) |
| Ten Solutions to the Relabeling Problem for Square-Sided Dice | Fiore–Nasr–Stone, Problem 5.13 | [Source archive](Fiore_Nasr_Stone_5_13_Lean_verified.zip) |
| First Return in Four Poncelet Steps for a Family of Cubic Ovals | Gasull, Problem 24 (cubic example) | [Source archive](Poncelet_Cubic_FourStep_Lean_4.33.1.zip) |
| An Explicit Limit for Amleh–Camouzis–Ladas Open Problem 6.2 | Amleh–Camouzis–Ladas (2008), Part 2, Open Problem 6.2 | [Source archive](ACL62-OpenProblem-6.2-Lean-4.33.1-verified.zip) |
| Divergence Threshold and First-Order Critical Behavior for a Second-Order Rational Recurrence | Amleh–Camouzis–Ladas (2008), Part 2, Open Problem 17.2 | [Source archive](RecurrenceThreshold_Lean4_33_1.zip) |
| A Reversible Linear Automorphism over F₃ That Is Not a Product of Two Involutions | de Seguins Pazzis, Conjecture 2 | [Source archive](pazzis_f3_lean4331_source.zip) |
| Global Asymptotic Stability for a Second-Order Rational Recurrence | Amleh–Camouzis–Ladas (2008), Part 1, Conjecture 12.1 | [Source archive](ACL12_Conjecture_12_1_Lean4331.zip) |
| An Open Projection of an Embedded Closed Four-Ball onto the Two-Sphere | Petrunin, Problem 14; MathOverflow 54568 | [Source archive](FourBall_OpenProjection_Lean4331.zip) |
| A Nonzero Power Moment for Every Nonzero Complex Polynomial of Total Degree at Most Three | Gasull, Problem 26 (cubic case, arbitrary finite dimension) | [Source archive](CubicCubeMoments-Lean-4.33.1.zip) |
| Nonzero Power Moments of a Univariate Complex Polynomial | Gasull, Problem 26 (one-dimensional unweighted case) · [Manuscript](https://doi.org/10.5281/zenodo.24725553) | [Source archive](univariate-complex-moments.zip) |
| A Counterexample to the Levi Property despite Norm Convergence of Increasing Nets with a Supremum | Glück, Open Problem 2.5 (arXiv v1) · [Manuscript](https://doi.org/10.5281/zenodo.24725159) | [Source](Gluck25.lean) |
| Strict Convexity of the Period Function for Planar Hamiltonian Centers in the Missing-Degree Range | Gasull, Problem 12 (2n < m < 4n − 2) · [Manuscript](https://doi.org/10.5281/zenodo.24725134) | [Source archive](Gasull12_Period_Convexity_Lean4331.zip) |
| Sharp Markov Type–Cotype Duality with Optimal Constant One | [Ball duality, Theorem 1 of the manuscript](https://doi.org/10.5281/zenodo.24750963) | [Source archive](Ball_Markov_Duality_Lean4331.zip) |
| Global Convergence of the Ladas Product-Type Recurrence at Every Order | Drymonis–Kostrov–Kudlak (2012), Conjecture 1.4 · [Manuscript](https://doi.org/10.5281/zenodo.24725301) | [Source archive](DKK_Conjecture_1_4_Lean4331.zip) |
| A Uniform Strict Signed Distance-Energy Gap for the Filled Unit Square | Finch, Problem 8 (square counterexample) · [Manuscript](https://doi.org/10.5281/zenodo.24725412) | [Source archive](Finch_Square_Distance_Energy_Lean4331.zip) |

### Additional verified lemmas (2026-12-04)

These standalone files passed compilation and an axiom audit with the pinned versions above. Each entry describes its scope; the files do not formalize entire papers.

- [`BernoulliSawtooth.lean`](BernoulliSawtooth.lean) — Sawtooth endpoint, reflection including almost everywhere, and Taylor path bounds.
- [`BernoulliWeakEvenBound.lean`](BernoulliWeakEvenBound.lean) — Sharp two-parameter normalized fourth-order lower bound for mixed-monomial Bernoulli moments.
- [`HilbertAntipodalIteration.lean`](HilbertAntipodalIteration.lean) — Antipodal iteration formula and Lipschitz bound on the Hilbert unit ball.
- [`L1SimplexRetraction.lean`](L1SimplexRetraction.lean) — Retraction onto the infinite real ℓ₁ probability simplex.
- [`LandauAxialScalar.lean`](LandauAxialScalar.lean) — Axial-model scalar bound and its unique maximizing argument.
- [`LandauExceptionalAngle.lean`](LandauExceptionalAngle.lean) — Exceptional Landau angular polynomial and the explicit two-angle squared bound 54, with the periodic representative actually selected.
- [`LandauFourWeightGap.lean`](LandauFourWeightGap.lean) — Four-weight scalar rationalization and exact lower adjacent spacing of the three relative values.
- [`LandauGapParity.lean`](LandauGapParity.lean) — Scalar parity and remainder inference, conditional on the two expansion bounds.
- [`LandauGeometricTail.lean`](LandauGeometricTail.lean) — Summability and explicit geometric majorant for the weighted Landau coefficient tail D_a(j).
- [`LandauNoCrossing.lean`](LandauNoCrossing.lean) — The comparison with a fixed energy remains unchanged for three continuous branches on a preconnected parameter set with nonzero product.
- [`LandauThreeCycleProjection.lean`](LandauThreeCycleProjection.lean) — Landau §2: 3×3 complex cubic average, idempotence, Hermitian symmetry and trace one; trace of projection product is 1/3 under the stated mixed-trace vanishings. No rank or full theorem.
- [`LandauWeylThree.lean`](LandauWeylThree.lean) — Explicit three-dimensional Weyl matrix relation, cubes, and traces for a primitive complex cube root.
- [`QuasinilpotentApproxKernel.lean`](QuasinilpotentApproxKernel.lean) — Unit approximate kernel vectors for an operator whose unshifted power-root norms tend to zero.
- [`QuasinilpotentExpBound.lean`](QuasinilpotentExpBound.lean) — Norm bound for the actual Banach-algebra exponential from a geometric power envelope.
- [`QuasinilpotentExpIntertwining.lean`](QuasinilpotentExpIntertwining.lean) — Exponential sandwich identity and its quantitative consequence that the intertwined block vanishes under an exponential gap.
- [`QuasinilpotentNeumann.lean`](QuasinilpotentNeumann.lean) — The actual Neumann sum is a two-sided inverse, with quantitative norm bound, under a power envelope.
- [`QuasinilpotentNonNormal.lean`](QuasinilpotentNonNormal.lean) — A nonzero quasinilpotent element of a complex unital C-star algebra does not commute with its adjoint.
- [`RieszCompactContractions.lean`](RieszCompactContractions.lean) — Pointwise convergence on a closed principal ideal and the compact-uniform contraction consequence, along an arbitrary filter.
- [`RieszPositiveGenerator.lean`](RieszPositiveGenerator.lean) — A single positive generator for a positive sequence and for a nonempty compact positive set, using actual metric density.
- [`YomdinCoefficientLowerBound.lean`](YomdinCoefficientLowerBound.lean) — Power inequality and scalar implication for the high-order coefficient bound.
- [`YomdinCubeBound.lean`](YomdinCubeBound.lean) — Actual real power-series cube coefficient lower bound from the positive-degree hypotheses.
- [`YomdinFiniteCertificate.lean`](YomdinFiniteCertificate.lean) — Explicit truncation threshold and finite positivity test conditional on the known coefficient error bound.
- [`YomdinTransferBounds.lean`](YomdinTransferBounds.lean) — Two error estimates and eight exact rational certificates for the transfer arithmetic.

## Verified additions: 2026-12-05

These standalone sources passed Lean 4.33.1 with the Mathlib revision above. Their exact declarations were checked with `#print axioms` (standard axioms only; no `sorryAx`). Original authoring-environment notes in some source headers predate this independent build.

- [Audenaert p=3 PSD diagonal compression](AudenaertP3DiagonalCompression.lean), including the cubic block trace formula and nonnegativity of the mixed traces. This is not a general Schatten norm compression theorem.
- [Brélivet–Hertling fourth coefficient](BrelivetHertlingFourthCoeff.lean) and [sixth coefficient at width 3](BrelivetHertlingW3SixthMoment.lean), polynomial identities only.
- [Negative sum implies a negative coefficient](BrelivetHertlingNegativeCoefficient.lean), an analytic implication, not a verified spectral counterexample.
- [Goebel midpoint squared bound](GoebelInvolutionMidpointSquared.lean) and [iteration convergence](GoebelMidpointIteration.lean); the convergence statement takes the residual contraction as a hypothesis.
- [Goebel continuous retraction](GoebelMidpointRetraction.lean), from the fixed-point property and geometric error bound; not a proof of the general Goebel–Kirk threshold.
- [Audenaert p=4 Hermitian diagonal blocks](AudenaertP4DiagonalBlocks.lean), the exact fourth-trace expansion and inequality, not the general Schatten conjecture.
- [Brélivet–Hertling weighted union](BreLivetHertlingWeightedUnion.lean), the normalized coefficient identity for a common correction polynomial, not for differing spectrum widths.

### Additional verified extensions

- [Audenaert p=4 equality iff the off-diagonal block is zero](AudenaertP4DiagonalEquality.lean) and [quantitative gap bound](AudenaertP4QuantitativeGap.lean), for complex Hermitian blocks, not the general Schatten conjecture.
- [Brélivet–Hertling truncation stability](BrelivetHertlingTruncationStability.lean) and [spectral translation coefficient law](BreLivetHertlingTranslation.lean), using the same list and polynomial definitions as the weighted-union module.
- [Goebel iteration-to-retraction integration](GoebelMidpointIterationRetraction.lean) with its [limit-data helper](GoebelMidpointLimitData.lean), and [invariance under iteration](GoebelMidpointLimitInvariance.lean). These use the hypotheses of the stated midpoint iteration theorems, not the general Goebel–Kirk threshold.

These modules passed the pinned Lean compiler and standard-only axiom audit with their local imports. Build the prerequisite local modules first.

### Next-round small lemmas

- [Audenaert p=4 mixed-product control](AudenaertP4GramExcessControl.lean), bounding three squared Frobenius norms by half the fourth-trace Gram excess.
- [Goebel finite-dimensional midpoint convergence](GoebelMidpointFiniteDimensionalConvergence.lean), for a nonexpansive map with a fixed point, using compactness and the earlier strong cluster result. Its [nonexpansive fixed-point retraction](GoebelMidpointFiniteDimensionalRetraction.lean) is the orbit limit, with no geometric convergence rate assumed.
- [Goebel weak-limit fixed-point criterion](GoebelMidpointWeakCluster.lean): boundedness, inner-product weak convergence, and vanishing residual imply the weak limit is a fixed point. This is not a claim of whole-orbit weak convergence.
- [Goebel weak subsequential-limit uniqueness](GoebelMidpointWeakClusterUnique.lean): if the squared distances to the two candidate limits converge, the weak subsequential limits coincide. No weak compactness or whole-orbit convergence is asserted.
- [Interval variance deficit and nearest-endpoint distance](HertlingIntervalEndpointDistance.lean), for finite real lists in a nondegenerate interval; not a proof of a spectral conjecture.

These exact sources compiled with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, after the dependencies listed in [the previous build notes](VerifiedFollowup-2026-12-05.md). All targeted declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Any source header noting a pending build refers to the original draft, not this independent check.

- [Sharp Audenaert p=4 mixed-product control](AudenaertP4GramExcessSharp.lean): improves the previous coefficient from 1/2 to 1/3 for each of the three individual Frobenius-square bounds. Includes the real-linear completed-square identity and exact 1-by-1 sharpness witnesses. Compiled with Lean 4.33.1 and the pinned Mathlib revision above; all nine audited declarations use only standard axioms. Build after `AudenaertP4GramExcessControl`.
- [Optimality for arbitrary nonzero real weights](AudenaertP4GramExcessWeightedOptimal.lean): explicit one-by-one blocks give positive excess and attain the weighted constant at p = 4.

### Weak subsequences and unequal splits

- [Separable Hilbert weak subsequences](GoebelSeparableHilbertWeakSubseq.lean) and [arbitrary Hilbert weak subsequences](GoebelHilbertWeakSubseq.lean): a bounded sequence has a weakly convergent subsequence; the second theorem removes ambient separability. Neither asserts convergence of an entire orbit.
- [Unequal-split variance gap](HertlingUnequalSplitVariance.lean): an exact pointwise-deficit bound for the actual relative weights of two finite nonempty lists. This is not a claim about a spectral conjecture.
- [Unequal-split variance equality](HertlingUnequalSplitEquality.lean): exact residual and necessary-and-sufficient endpoint support in each group.
- [Audenaert Gram excess for PSD blocks](AudenaertP4PSDQuarter.lean): the mixed AB term has sharp coefficient 1/4 under block positive semidefiniteness, witnessed by real rank-one 2×2 block matrices. This concerns the p=4 excess, not the low-exponent conjecture.
- [Weak convergence from squared-distance limits](GoebelFejerWeakConvergence.lean): a bounded Hilbert-space sequence converges weakly when its weak subsequential limits lie in a set to whose points squared distances converge. This is a general criterion, not yet the midpoint iteration theorem.
- [Unequal-split endpoint stability](HertlingUnequalSplitStability.lean) and [outlier count](HertlingUnequalSplitOutlierCount.lean): the residual controls the mean squared endpoint distance and the fraction at least a given positive distance from their group's endpoint pair.
- [Real-weight PSD endpoint region](AudenaertP4PSDWeightedEndpoint.lean): for 2ab ≤ max(a²,b²), positivity gives the coefficient max(a²,b²)/4 for the p=4 block excess. No claim about the complementary region.
- [Audenaert balanced PSD real weights](AudenaertP4PSDBalancedRealWeights.lean): the Hermitian coefficient (a²−ab+b²)/3 is attained in the PSD class for positive weights with a/2 < b < 2a. This is a p=4 result.
- [Goebel midpoint weak convergence](GoebelMidpointWeakConvergence.lean): the full midpoint orbit of a nonexpansive self-map of a real Hilbert space with a fixed point converges weakly to a fixed point. This is not the general uniformly Lipschitz iteration theorem.
- [Hertling finite-sample fractional gap](HertlingFiniteSampleFractionalGap.lean): a sharp fixed-sum bound for lists in [0,1], with an explicit extremizer; see Ellis (2026). No spectral conjecture or novelty claim is made.
- [Sharpness of the Audenaert PSD endpoint bound](AudenaertP4PSDWeightedEndpointSharp.lean): no smaller coefficient than max(a²,b²)/4 works in the endpoint region. Gives actual 1-by-1 PSD witnesses.
- [Cauchy metric projections of Fejér sequences](GoebelFejerProjectionCauchy.lean): constructs the genuine projection onto a nonempty closed convex set, proves a squared-distance estimate, and shows the projected sequence is Cauchy. This does not assert strong convergence of the original orbit.
- [Hertling interval fractional gap](HertlingIntervalFractionalGap.lean): sharp fixed-length, fixed-sum endpoint deficit for any nondegenerate real interval; an affine form of the finite-sample result of Ellis (2026).
- [Optimal Audenaert PSD coefficient for all real weights](AudenaertP4PSDOptimalRealWeights.lean): combines the two exact p=4 regions, including zero and negative weights, with actual PSD witnesses for every smaller coefficient. It does not settle the lower-exponent conjecture.
- [Fejér projection limit](GoebelFejerProjectionWeakLimit.lean): if a Fejér-monotone sequence converges weakly to a point in a nonempty closed convex set, its metric projections converge in norm to that same point.
- [Hertling two-group fractional gap](HertlingTwoGroupFractionalGap.lean): computes and attains the exact mean endpoint deficit for two lists with independently fixed lengths and sums in adjacent nondegenerate intervals.
- [PSD off-diagonal support](AudenaertPSDOffDiagonalSupport.lean): for a complex PSD block matrix, either `AB = 0` or `BD = 0` forces the off-diagonal block to vanish.
- [Goebel midpoint projections onto the fixed-point set](GoebelMidpointFixedPointProjectionLimit.lean): constructs the closed convex fixed-point set and proves strong convergence of the metric projections to the weak orbit limit. This is not strong convergence of the orbit.
- [Hertling two-group sharp variance](HertlingTwoGroupSharpVariance.lean): fixed lengths, sums, and endpoints give an attained exact maximum, obtained by subtracting the finite-sample deficit from the ideal bound. This is not a spectral realization result.
- [PSD block entrywise and Frobenius bounds](AudenaertPSDEntryCauchySchwarz.lean): the squared modulus of each off-diagonal entry is bounded by the product of the corresponding real diagonal entries. Summation gives the trace-product bound.
- [Fejér projection squared steps](GoebelFejerProjectionSquaredSteps.lean): bounds the sum of squared projection increments by the initial squared distance, including for the midpoint orbit projected onto its fixed-point set.
- [Rigidity of two-group variance extremizers](HertlingTwoGroupExtremizerRigidity.lean): any feasible maximizing sample has at most one strict interior entry per group. This is a finite-list result, not a spectral theorem.
- [Hertling total endpoint-path movement](HertlingStrongConvexPathTotalMovement.lean): Cauchy–Schwarz bounds the cumulative recorded movement by the strong-convexity gain and the number of steps.
- [Hertling endpoint-path observable stability](HertlingEndpointPathObservableStability.lean): the change of a Lipschitz observable sum is bounded by the recorded movement and hence by the strong-convexity gain.
- [Hertling terminal observable stability](HertlingTerminalObservableStability.lean): an actual terminating redistribution path satisfies quantitative stability for Lipschitz observable sums.
- [Hertling local observable stability](HertlingIntervalLocalObservableStability.lean): quantitative path bounds for observables Lipschitz only on the actual interval.
- [Sixth-power Audenaert scalar witnesses](AudenaertP6SharpScalarABD.lean): exact real symmetric 2×2 trace excess and witnesses approaching 1/6 and 1/30; not the full matrix upper bound.
- [Hertling coordinatewise coupling](HertlingEndpointPathCoordinateCoupling.lean): the actual same-position L¹ change along endpoint paths is controlled by movement and the strong-convexity gain.

### Abrikosov triangular states (revised preprint)

[Preprint v2](https://doi.org/10.5281/zenodo.24890076). These modules are independently compiled and axiom-audited. They do not formalize the full Ginzburg–Landau model or the crystallization theorem.

- [Fourth Laguerre polynomial](AbrikosovLaguerreFour.lean): the finite coefficient identity in (2.2), not the Gaussian interpolation estimate.
- [Prism variational bridge](AbrikosovPrismProductInfimum.lean): restricted Lebesgue integration and the product infimum identity under explicit integrable-slicing, decomposition and constant-extension hypotheses.
- [Transverse energy](AbrikosovTransverseEnergy.lean): the pointwise Maxwell field-change identity and the exact scalar mode minimum with its inverse-square bound.
- [Normal-state square](AbrikosovNormalStateSquare.lean): pointwise square completion and nonnegativity at applied magnitude at least one, before invoking stationarity.
- [Complex transverse Fourier mode](AbrikosovComplexTransverseMode.lean): explicit complex planar minimizer for each mode of §11.1, with the unique equality case and the zero-mode endpoint.
- [Prism energy decomposition](AbrikosovPrismEnergyDecomposition.lean): the pointwise Ginzburg–Landau density split and Fubini energy identity (10.2) under integrability of the given density fields. This does not construct their Sobolev derivatives.
- [Prism equality defects](AbrikosovPrismEqualityDefects.lean): the vanishing of the slice and longitudinal defects at equality in (10.2), given the stated integrability and slice lower bound. No Sobolev or gauge classification is asserted.
- [Finite transverse mode minimum](AbrikosovFiniteTransverseModes.lean): exact minimum, equality condition, and residual gap for a finite set of independent complex modes; neither an infinite Fourier expansion nor a physical admissible optimizer is asserted.
- [Planar anisotropic curl and magnetic energy](AbrikosovAnisotropicCurlAlgebra.lean): determinant scaling of the antisymmetric part of a real 2×2 congruence, and scalar magnetic energy rescaling (§12.1).
- [Quartic potential remainder](AbrikosovQuarticPotentialRemainder.lean): exact complex pointwise expansion, nonnegativity and its equality condition (§13).
- [Anisotropic kinetic congruence](AbrikosovAnisotropicKineticCongruence.lean): exact pointwise complex kinetic identity for the real factorization K = S Sᵀ (§12.1).
- [Sharp quartic remainder](AbrikosovQuarticPotentialSharpBound.lean): sharp pointwise constant 1/6, with equality classified including the zero increment (§13).
- [Planar one-form pullback derivative](AbrikosovLinearPullbackDerivative.lean): Fréchet chain rule for the actual adjoint pullback and its two-dimensional matrix form (§12.1); no weak derivative is asserted.
- [Integrated sharp quartic remainder](AbrikosovQuarticRemainderIntegral.lean): real Bochner lower bound with constant 1/6 and almost-everywhere equality criterion, under the stated integrability hypotheses (§13).
- [Planar curl under linear pullback](AbrikosovPlanarCurlPullback.lean): determinant scaling for the actual classical Fréchet curl of the pulled-back one-form (§12.1); no weak derivative or change-of-variables claim.

- [Inverse classical curl pullback](AbrikosovInverseCurlPullback.lean): inverse transformation of the pulled-back field and its curl.
- [Planar Lebesgue change of variables](AbrikosovPlanarJacobian.lean): linear pushforward and measurable-set integral identities.
- [Ginzburg–Landau potential remainder](AbrikosovGLPotentialRemainder.lean): directional derivative and integrated quartic-minus-quadratic remainder under explicit integrability.
- [Whole-plane magnetic energy pullback](AbrikosovCurlMagneticIntegral.lean): classical integral identity with the rescaled field.
- [Uniform potential remainder](AbrikosovGLRemainderUniformLower.lean): sharp pointwise lower bound −3/2, equality and a finite-measure integrated lower bound.
- [Magnetic energy on measurable regions](AbrikosovCurlMagneticSetIntegral.lean): change of variables with classical differentiability almost everywhere.
- [Integrated sharp remainder equality](AbrikosovGLRemainderUniformIntegralEquality.lean): finite-measure Bochner equality characterized almost everywhere.
- [Anisotropic kinetic integral](AbrikosovAnisotropicKineticSetIntegral.lean): Lebesgue change of variables for the actual complex vector field on measurable regions.
- [Vacuum potential and modulus gap](AbrikosovGLVacuumPotentialGap.lean): the exact potential square gap and norm-one equality.
- [Classical covariant derivative pullback](AbrikosovCovariantKineticPullback.lean): genuine complex Fréchet differentiation with a real potential and the resulting set kinetic identity.
- [Integrated vacuum gap and equality](AbrikosovGLVacuumPotentialIntegral.lean): finite-measure potential controls squared distance of the modulus from one, with an almost-everywhere equality criterion.

- [Classical three-term planar energy](AbrikosovClassicalPlanarEnergyPullback.lean): exact sum of kinetic, magnetic and potential integrals after a linear pullback (with rescaled field and coupling); no Sobolev or global optimality claim.
- [Vacuum potential outliers](AbrikosovGLVacuumPotentialOutliers.lean): a measure bound for the actual modulus deviation on a finite-measure region.

- [Classical minimizer transport](AbrikosovClassicalPlanarMinimizerTransport.lean): exact energy order and minimizer equivalence for a classical admissible family and its actual pullback image, not Sobolev or global optimality.
- [Nearest unit-modulus projection](AbrikosovGLVacuumRadialProjection.lean): explicit measurable radial projection and integrated squared-distance control by the vacuum potential excess.
- [Classical planar gauge covariance](AbrikosovClassicalGaugeCovariance.lean): actual complex Fréchet derivatives under a smooth phase and pointwise anisotropic kinetic invariance; no Sobolev or global optimality claim.
- [Radial projection away from zero](AbrikosovGLVacuumProjectionAwayZero.lean): exact polar distance decomposition and a Lipschitz constant of 1/δ outside the disk of radius δ.
- [Classical gauge curl invariance](AbrikosovClassicalGaugeCurlInvariance.lean): the actual planar curl of a C² gradient vanishes, so adding it to a differentiable potential preserves curl.
- [Sharp radial projection constant](AbrikosovGLVacuumProjectionSharp.lean): antipodal points of modulus δ attain the Lipschitz constant 1/δ outside the disk of radius δ.
- [Classical gauge invariance of Ginzburg–Landau energy](AbrikosovClassicalGaugeEnergyInvariant.lean): phase and gradient gauge transformations preserve the classical energy density; no Sobolev claim.
- [Fréchet derivative of radial projection](AbrikosovGLVacuumProjectionDerivative.lean): the real derivative of unit-modulus projection off the origin.
- [Classical gauge action on planar fields](AbrikosovClassicalGaugeAction.lean): addition and inverse laws for classical gauge transformations on the actual configuration space.
- [Geometry of the radial projection derivative](AbrikosovGLVacuumProjectionDerivativeGeometry.lean): radial kernel, tangential scaling and exact operator norm off zero.
- [Classical gauge transport of minimizers](AbrikosovClassicalGaugeMinimizerTransport.lean): minimizers and energy values correspond for a classical admissible family and its actual gauge image; no triangular global optimality claim.


### Additional verified lemmas

- [PSD trace-product equality](AudenaertPSDTraceProductEquality.lean): equality in the Frobenius/trace-product inequality for a PSD block matrix holds exactly when each cross-entry inequality saturates.
- [Fejér projection tail energy](GoebelFejerProjectionTailEnergy.lean): the squared projection increment tail is bounded by the current residual energy minus its monotone limit; this concerns projections, not strong convergence of the original orbit.
- [Two-group extremizer permutations](HertlingTwoGroupExtremizerPermutation.lean): fixed-length, fixed-sum maximizing lists in the two intervals are permutations of the canonical interval samples.
- [Two-group quantitative interior deficit](HertlingTwoGroupInteriorQuantitativeGap.lean): two occurrences at distance at least δ from the endpoints of either interval force a variance deficit of at least 2δ²/(nₗ+nₕ).
- [Disjoint interior pair deficit](HertlingTwoGroupDisjointInteriorPairs.lean): distinct pairs in each group give a cumulative variance deficit under a shared interior distance and fixed group sums.
- [Variable-slack disjoint pairs](HertlingDisjointPairsVariableSlack.lean): the variance deficit controls twice the sum of squared individual feasible slacks divided by sample size.
- [Optimal outward pair spread](HertlingOptimalPairSpread.lean): the exact maximum feasible spread with fixed pair sum, its square-sum gain, and attainment of an endpoint.

### Hertling endpoint-path estimates

- [Outward-pair termination](HertlingEndpointPairTermination.lean): actual list steps terminate with at most one strict interior entry.
- [Convex monotonicity of one outward step](HertlingEndpointPairConvexMonotonicity.lean): strict gain for a strictly convex function.
- [Convex monotonicity along an endpoint path](HertlingConvexEndpointPath.lean): actual finite paths, with strictness along nonempty strictly convex paths.
- [Strong-convex endpoint gap](HertlingStrongConvexEndpointGap.lean): the square-sum gain controls the function-sum gain via the convex quadratic shift.
- [Normalized strong-convex variance gain](HertlingStrongConvexVarianceGain.lean): centered variance comparison for equal-size equal-sum lists along actual paths, including the empty path.
- [Strong-convex outward-step movement cost](HertlingStrongConvexPairMovementCost.lean): a strong-convex gain of at least the modulus times squared displacement for the actual endpoint-pair move.
- [Strong-convex path movement cost](HertlingStrongConvexPathMovementCost.lean): the sum of squared witnessed outward moves along an actual path is controlled by the function-sum gain.

## Verified additions: magnetic boundary and stability lemmas

- [Magnetic-periodic flux quantization](AbrikosovMagneticPeriodicFluxCompatibility.lean): a nonzero field obeying the two boundary laws forces integer flux; gauge coboundaries are tracked.
- [Magnetic translation of boundary twists](AbrikosovMagneticTranslationTwistTransport.lean): the explicit magnetic shift realizes arbitrary twist increments at nonzero signed flux; not a statement about the spectral gap.
- [Sixth-trace coefficient as a sum of squares](AudenaertP6CommutingGramSOS.lean): uses commuting left/right multiplication by a Hermitian matrix to express the trace contribution by Frobenius squares.
- [Noncommuting sixth-trace coefficients](AudenaertP6TraceWordCoefficients.lean): identifies coefficients two and four by enumerating words and using trace cyclicity.
- [Euclidean coupling along an endpoint path](HertlingEndpointPathL2Coupling.lean): the actual coordinate-square displacement is bounded by the movement and strong-convexity gain.
- [Sharp zero-sum ℓ²/ℓ¹ comparison](HertlingZeroSumL2Equality.lean): classifies equality on equal-sum coordinate lists and gives an explicit two-coordinate sharp witness.

These are scoped Lean modules. They do not certify Abrikosov triangular-lattice global optimality or settle the full Audenaert conjecture.

## Verified additions: covariant kinetic identity and transport

- [Classical kinetic and current identity](AbrikosovCovariantKineticCurrentIdentity.lean): the pointwise covariant kinetic energy splits into the complex derivative square, the magnetic term and the curl of the current; no integrated estimate or lattice optimality.
- [Rectangular Hermitian sixth-trace residual](AudenaertP6RectangularHermitianResidual.lean): an exact three-square Frobenius expression after subtracting the sharp Hermitian ABD lower contribution to the sixth-trace coefficient.
- [Monotone squared coordinate transport](HertlingMonotoneSquaredTransport.lean): sorted matching minimizes the squared coordinate transport of the two finite lists and inherits the endpoint path stability bound.

## Verified additions: cell boundary cancellation and transport

- [Cancellation of periodic current on a skew cell](AbrikosovPeriodicCurrentBoundaryCancellation.lean): the kinetic boundary defect integrates to zero for an actual C¹ doubly periodic current on an affine parallelogram; the periodicity of magnetic current is a separate hypothesis.
- [Uniqueness of sorted squared transport](HertlingStrictMonotoneTransportEquality.lean): strictly increasing finite real sequences admit only the identity matching at minimum squared cost.

These local modules do not settle Abrikosov triangular-lattice global optimality or the full Audenaert conjecture.

## Verified additions: magnetic current and quantitative stability

- [Magnetic boundary laws imply periodic current](AbrikosovMagneticCurrentPeriodicity.lean): the actual covariant gradient transforms by the same phase and its current is periodic; this closes the kinetic boundary cancellation under the stated smooth hypotheses.
- [Exact even sixth-trace split](AudenaertP6EvenBlockTraceSplit.lean): block-sign conjugation cancels the odd coefficients and identifies the two middle terms of the sixth-trace excess.
- [Sharp quantitative gap for strict sorted transport](HertlingMonotoneTransportGap.lean): any nonidentity matching costs at least the product of the two separation bounds times two more, with two-point sharpness.

## Verified additions: skew-cell energy, sixth trace, and convex matching

- [AbrikosovIntegratedMagneticKineticIdentity](AbrikosovIntegratedMagneticKineticIdentity.lean): Integrated magnetic kinetic identity on a skew cell; a constant-field energy lower bound with equality iff the chiral derivative vanishes almost everywhere.
- [AudenaertP6HermitianSharpABD](AudenaertP6HermitianSharpABD.lean): Sixth-trace excess bounds six times the squared Frobenius norm of ABD for Hermitian diagonal blocks.
- [HertlingConvexDifferenceUncrossing](HertlingConvexDifferenceUncrossing.lean): Two-point convex difference-cost uncrossing and the corresponding finite swap inequality.

The local results do not establish the full Abrikosov or Audenaert conjectures.

## Verified additions: crystal-cell invariance, sixth trace, and convex matching

- [AbrikosovKineticEqualityPointwise](AbrikosovKineticEqualityPointwise.lean): Pointwise chiral equation on the cell in the constant-field kinetic equality case.
- [AbrikosovPeriodicCellIntegralTranslation](AbrikosovPeriodicCellIntegralTranslation.lean): Basepoint invariance of the periodic density integral, the second and fourth moments and normalized beta on a nondegenerate skew cell.
- [AudenaertP6PSDScalarSharpness](AudenaertP6PSDScalarSharpness.lean): An exact scalar positive semidefinite family proves that the sixth-trace coefficient 30 is sharp.
- [AudenaertP6PSDSharpABD](AudenaertP6PSDSharpABD.lean): For positive semidefinite diagonal blocks, the sixth-trace excess bounds thirty times the squared Frobenius norm of ABD.
- [HertlingConvexSortedDifferenceMatching](HertlingConvexSortedDifferenceMatching.lean): Sorted matching minimizes general convex difference cost by a terminating chain of inversion swaps.
- [HertlingStrictConvexSortedMatching](HertlingStrictConvexSortedMatching.lean): Uniqueness of sorted matching for strictly convex costs and strictly increasing inputs.

The local results do not establish the full Abrikosov or Audenaert conjectures.

## Verified additions: amplitude scaling, trace equality, and matching gaps

- [AbrikosovPeriodicCellBetaAmplitude](AbrikosovPeriodicCellBetaAmplitude.lean): The normalized skew-cell beta is unchanged by nonzero complex amplitude scaling.
- [AudenaertP6PSDScalarEquality](AudenaertP6PSDScalarEquality.lean): The scalar positive semidefinite sixth-trace excess attains the coefficient-30 bound exactly when the off-diagonal entry vanishes.
- [HertlingStrongConvexSortedMatchingGap](HertlingStrongConvexSortedMatchingGap.lean): Strong convexity gives a quantitative positive gap for all nonsorted matchings with strictly separated coordinates.

The local results do not establish the full Abrikosov or Audenaert conjectures.

## Verified additions: cell and trace estimates, and matching stability

- [AbrikosovPeriodicCellMassPositive](AbrikosovPeriodicCellMassPositive.lean): A nonzero continuous magnetic-periodic state has strictly positive skew-cell mass, and the beta denominator is nonzero.
- [AudenaertP6GramSOSZero](AudenaertP6GramSOSZero.lean): Characterizes vanishing of the sixth-trace Gram sum of squares by the three matrix products.
- [HertlingStrongConvexMatchingPerturbation](HertlingStrongConvexMatchingPerturbation.lean): Uniform perturbations smaller than half the strong-convexity matching gap preserve the unique optimizer.

The local results do not establish the full Abrikosov or Audenaert conjectures.

## Verified additions: lowest-level density, trace equality, and matching stability

- [AbrikosovLLLNonconstantDensity](AbrikosovLLLNonconstantDensity.lean): A smooth nonzero lowest-Landau-level field cannot have constant modulus on an open set in nonzero constant magnetic field.
- [AbrikosovPeriodicCellBetaVariance](AbrikosovPeriodicCellBetaVariance.lean): The cell density variance equals the beta excess over one, with a cell equality criterion.
- [AudenaertP6PSDEquality](AudenaertP6PSDEquality.lean): For a positive semidefinite complex block, equality in the coefficient-30 sixth-trace bound holds exactly when the off-diagonal block vanishes.
- [AudenaertP6PSDGramStrict](AudenaertP6PSDGramStrict.lean): For the actual positive semidefinite block, a nonzero off-diagonal block gives strictly positive fourth-word Gram contribution.
- [HertlingStrongConvexAdjacentGap](HertlingStrongConvexAdjacentGap.lean): Adjacent separation bounds suffice for the quantitative strong-convexity matching gap.
- [HertlingStrongConvexDataPerturbation](HertlingStrongConvexDataPerturbation.lean): A coordinatewise Lipschitz bound controls the total matching perturbation and preserves the unique optimal matching.

The local results do not establish the full Abrikosov or Audenaert conjectures.
