# Strong Bernoulli moment formalization: source and evidence

Archive: `StrongBernoulli_Lean4_Verified.zip` (submitted 2026-12-26).

- Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Three proof modules (983 lines), 76 theorem declarations; a separate root imports all three.
- The supplied `BUILD_LOG.txt` reports a successful 2,210-job build of the whole project. The supplied `AXIOMS_AUDIT.txt` lists 72 declarations; each uses only a subset of `propext`, `Classical.choice`, and `Quot.sound`. Four concrete tie-table theorems are not listed in that audit. Source inspection found no `sorry`, `admit`, custom axiom, or `native_decide`.
- **Verification status:** archived as supplied, with author-provided build and audit logs. The reviewing environment did not have the pinned Lean/Mathlib toolchain, so an independent clean build and kernel axiom replay remain outstanding. The filename is preserved from the submitted archive and should not be read as a claim of independent verification.

## Scope

- `StrongBernoulli.Lemma1Closure`: formal coefficient recurrence and positivity for the quasihomogeneous factors and the positive/negative spectral difference factors in Lemma 1. The recurrence and the zeta-sequence positivity hypotheses are explicit assumptions.
- `StrongBernoulli.ScalarAndTables`: rational bounds, finite weight/tie tables, and the degree-eight estimate.
- `StrongBernoulli.Theorem3And4Analytic`: all-order log-coefficient nonnegativity and recurrence consequences for Theorem 3, shift-pair and Fourier bounds, and scalar tail estimates (including total error less than one under its stated segment bounds) for Theorem 4.

These are significant analytic and algebraic proof components, not an end-to-end Lean theorem for every isolated hypersurface singularity. In particular, the code does not construct Steenbrink spectra, establish every geometric hypothesis, or prove the full published strong Bernoulli conjecture from Mathlib alone.

Related preprint: [Strong Bernoulli Moments of Narrow Spectra](https://doi.org/10.5281/zenodo.24852487).

SHA-256 of original ZIP: `fca3248d1f1c4f34396c431844d83596bfcea779cee896c417227989b8fc26fd`.
