# Audenaert diagonal-block compression — independent Lean audit

Date: 2026-12-24. Original submitted archive preserved byte-for-byte as [AudenaertDiagonalBlockCompression_Lean4331_verified.zip](AudenaertDiagonalBlockCompression_Lean4331_verified.zip).

- SHA-256: `59992ad59e40fe7a14c9a10302e59c04bdbc618ae1f60404720d154904e11afa`
- Lean: `4.33.1`, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474` (checkout verified).
- The four Lean files total 2,908 lines. No `sorry`, `admit`, or custom `axiom` found in those files.
- Replayed the untouched submitted sources with `lake build` and `lake env lean AudenaertDiagonalBlockCompression.lean`; both completed successfully. All six named declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Exact theorem scope

This verifies Theorem 1 of the [December 5 diagonal-block and row-Gram manuscript](../Audenaert_diagonal_and_Gram.pdf), with the additional operator-norm endpoint and a nonzero sharpness witness. The formal definitions use Gram eigenvalues for Schatten norms and a common row/column unitary basis for simultaneously rectangular-diagonalizable complex blocks. The two matrix inequalities cover every finite column count, compatible block dimensions, and the stated exponent ranges; the convexity and concavity declarations cover all nonnegative two-row scalar arrays. The identity `schattenPow_entrywise_rpow_eq_gp` connects the explicit scalar function to the Schatten power. No claim is made about arbitrary non-diagonal blocks or Theorem 2 (paired row-Gram matrices) of the December 5 manuscript. In particular this is not a proof of the unrestricted Audenaert conjecture.

The archive's README retains an older unsuccessful-build status; this independent replay supersedes that status without changing the original archive.

## Actual independent build and axiom output

```text
✔ [8706/8710] Built AudenaertDiagonalBlockCompression.TwoByTwo (58s)
✔ [8707/8710] Built AudenaertDiagonalBlockCompression.ConvexityLemma (84s)
✔ [8708/8710] Built AudenaertDiagonalBlockCompression.MainTheorem (32s)
ℹ [8709/8710] Built AudenaertDiagonalBlockCompression (7.4s)
info: AudenaertDiagonalBlockCompression.lean:12:0: 'AudenaertDiag.gp_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AudenaertDiagonalBlockCompression.lean:13:0: 'AudenaertDiag.gp_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AudenaertDiagonalBlockCompression.lean:14:0: 'AudenaertDiag.audenaert_diag_compression_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AudenaertDiagonalBlockCompression.lean:15:0: 'AudenaertDiag.audenaert_diag_compression_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AudenaertDiagonalBlockCompression.lean:16:0: 'AudenaertDiag.audenaert_diag_compression_top' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AudenaertDiagonalBlockCompression.lean:17:0: 'AudenaertDiag.sharpWitness_schattenNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8710 jobs).
'AudenaertDiag.gp_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
'AudenaertDiag.gp_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
'AudenaertDiag.audenaert_diag_compression_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'AudenaertDiag.audenaert_diag_compression_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'AudenaertDiag.audenaert_diag_compression_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'AudenaertDiag.sharpWitness_schattenNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
STATUS=0
```
