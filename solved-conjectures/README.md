# Complete Conjectures and Counterexamples

The scope column identifies the exact claim. A complete counterexample resolves a universal assertion negatively. Lean project links refer to their formal statements only; a preprint is not a claim of external peer review or priority.

## Complete proofs and answers

| Problem | Exact scope and evidence |
| --- | --- |
| Amleh–Camouzis–Ladas (2008), Part 2, Conjecture 2.3 | Global convergence for the stated positive recurrence with bilinear numerator. [Paper](../24725282-2-3.pdf) · [Lean](../lean/mycotto_acl_2_3.lean) |
| Amleh–Camouzis–Ladas, Part 2, Conjectures 4.3 and 14.1 | Global convergence for each of the stated product-denominator recurrences. [Paper](../24725301.pdf) · [Lean](../lean/mycotto_acl_4_3_14_1.lean) |
| Amleh–Camouzis–Ladas, Part 2, Conjectures 11.1 and 16.1 | Global convergence under each original recurrence's hypotheses. [11.1 paper](../24725143-2008.pdf) · [11.1 Lean](../lean/mycotto_acl_11_1.lean) · [16.1 paper](../24725340-16-1.pdf) · [16.1 Lean](../lean/mycotto_acl_16_1.lean) |
| Amleh–Camouzis–Ladas, Part 1, Conjecture 12.1 | Global asymptotic stability for the stated recurrence. [Lean project](../lean/ACL12_Conjecture_12_1_Lean4331.zip) |
| Amleh–Camouzis–Ladas, Part 2, Open Problem 6.2 | Explicit limit for positive initial data. [Lean project](../lean/ACL62-OpenProblem-6.2-Lean-4.33.1-verified.zip) |
| Drymonis–Kostrov–Kudlak (2012), Conjecture 1.4 | Global convergence of the stated Ladas product-type recurrence at all orders. [Paper](../24725301.pdf) · [Lean project](../lean/DKK_Conjecture_1_4_Lean4331.zip) |
| Goebel–Kirk Hilbert-space fixed-point threshold | Theorem 1 of the manuscript: threshold below π/2 and endpoint sharpness in the stated Hilbert-space setting. [Paper](../24769992-sharp-hilbert-space-fixed-point-threshold.pdf) · [Lean](../lean/GoebelKirk_Theorem1_Lean4331.zip) |
| Petrunin, Problem 14 / MathOverflow 54568 | Existence of an embedded closed four-ball with open projection onto the two-sphere. [Paper](../24724915-a-closed-four-ball-with-open-projection-onto-the-two-sphere.pdf) · [Lean project](../lean/FourBall_OpenProjection_Lean4331.zip) |
| MathOverflow 91179 | Explicit mean exit time from the square's center for every correlation, including the endpoints. [Paper](../24735884-an-explicit-series-for-the-mean-exit-time-of-correlated-brownian-motion-from-a-square.pdf) · [Formal statement and Lean](../lean/mo-91179/) |
| Graffiti.pc Conjecture 321 | Original total-domination conjecture and the sharp 8/25 threshold; the five-vertex path is the boundary exception. [Paper](../24725408-321.pdf) · [Lean source](../lean/Graffiti321.lean) · [Audit](../lean/Graffiti321-Audit.md) |

## Complete counterexamples

| Problem | Exact scope and evidence |
| --- | --- |
| Fiore–Nasr–Stone, Conjecture 6.8 | Counterexample to the square-sided dice conjecture; distinct from the enumeration in Problem 5.13. [Paper](../24725492-6-8.pdf) · [Lean](../lean/mycotto_dice_6_8.lean) |
| Gasull, Problem 29 | Seven monomials and at least 36 distinct nondegenerate real intersections refute the bound. [Paper](../24725096-gasull-29.pdf) · [Lean project](../lean/Gasull29_Lean4.33.1_verified.zip) |
| de Seguins Pazzis, Conjecture 2 | Reversible operators that are not products of two involutions, over the stated finite fields. [Paper](../24725453.pdf) · [F₂ Lean](../lean/mycotto_f2_reversibility.lean) · [F₃ Lean project](../lean/pazzis_f3_lean4331_source.zip) |
| Glück, Open Problem 2.5 (arXiv v1) | Norm convergence of increasing nets with a supremum does not imply the Levi property in the stated setting. [Paper](../24725159-bergman.pdf) · [Lean](../lean/Gluck25.lean) |
| MathOverflow 233102 | Failure of the proposed uniform product inequality for Kolmogorov widths. Repository availability is not platform acceptance. [Paper](../24740568-kolmogorov-width-product-counterexample.pdf) · [Lean](../mo-233102.lean) |
| Finch, Problem 8 | The filled unit square refutes the proposed equality characterization; this does not classify the true extremizers. [Paper](../24725412.pdf) · [Lean project](../lean/Finch_Square_Distance_Energy_Lean4331.zip) |

## Public preprints stating a complete result

- **Generalized Strohmer–Beaver / Faulhuber:** the computer-assisted [preprint](../Gaussian_Gabor_Hexagonal_Optimality.pdf) states separate hexagonal optimality of both sharp Gaussian Gabor frame bounds at each real density greater than one. [Source and certificates](../Gaussian_Gabor_Hexagonal_Optimality_Sources.zip); the archive does not contain a full Lean verification of the theorem.
- **Local lifting property for a product of free groups:** the [preprint](../24357973-failure-of-the-local-lifting-property-for-the-product-of-two-free-groups.pdf) states that the full group C*-algebra of that product lacks LLP. Listing the statement is not a priority claim.

See [related problems and limitations](../related-problems/) or the [Lean index](../lean/).
