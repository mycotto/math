# Verified Lean follow-up modules

Checked using Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The exact targeted
declarations compile; the kernel audit shows only standard foundations
(`propext`, `Classical.choice`, and `Quot.sound` as applicable), no
`sorryAx`, and no new axioms. Some source headers describe the pre-audit
draft state; the compilation statement here refers to these archived
bytes and their pinned dependencies.

To reproduce from a Lake project pinned to that Mathlib commit, add this
directory to `LEAN_PATH` while preserving the Lake environment, and build
local modules in the following order with `lake env lean -o Module.olean
Module.lean`. The original three prerequisite files already in the
archive were checked byte-for-byte.

| Line | Module order (left to right) |
| --- | --- |
| Audenaert | AudenaertP4DiagonalBlocks, AudenaertP4QuantitativeGap, AudenaertP4DimensionGap, AudenaertP4MinDimensionGap, AudenaertP4ZeroDiagonalGramEquality, AudenaertP4QuantitativeGapEquality, AudenaertP4GeneralDiagonalGramEquality |
| Goebel | GoebelMidpointIteration, GoebelMidpointFejer, GoebelMidpointResidualAntitone, GoebelMidpointResidualRate, GoebelMidpointResidualLittleO, GoebelMidpointStepLittleO, GoebelMidpointCluster |
| Interval population variance | HertlingSpectrumMergeVarianceCheck, HertlingSpectrumIntervalVariance, HertlingIntervalEqualityCheck, HertlingIntervalEqualityClassification, HertlingIntervalQuantitativeStabilityCheck |
| Douai model | DouaiSylvesterArithmetic |

Use the `#print axioms` commands at the end of the modules. The interval
variance line is about arbitrary finite real lists. The standalone Douai
module concerns the explicitly defined rational Sylvester model only; it
does not identify the minimizer among reflexive polytopes.
