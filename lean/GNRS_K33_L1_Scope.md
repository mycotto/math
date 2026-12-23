# GNRS: K₃,₃-minor-free graphs — partial Lean formalization

[Original manuscript](../24776572-gnrs-k33-l1.pdf) · [Supplied source archive](GNRS_K33_L1_Lean4331_partial.zip) · [Existing scalar core](GNRSCore.lean)

**Status: partial formalization, not an end-to-end proof of the K₃,₃-minor-free theorem.**

The archive is preserved byte-for-byte as supplied on 2026-12-23. Its internal README describes the project as complete; the scope below supersedes that description for this repository's index.

## Scope

- 2,796 source lines, 47 `theorem` declarations, 54 `lemma` declarations; the archive contains 47 `#print axioms` commands.
- Substantive components: finite weighted graph/cut-measure definitions, five-point edge-preserving embedding with distortion 5/2, interface interpolation and transport inequality, explicit two-block conditional-product cut gluing and marginals, scalar path-cut inequalities and the conditional 800(1+D) distortion bound.
- `thm_main` and `thm_main_with_fin5` assume existence of a nonexpansive global cut measure satisfying `GluedCutLowerBound` via `h_wagner_gluing` / `h_glued`. They do not state or prove the excluded-minor condition. These hypotheses include the missing global gluing/path argument, not merely the cited external Wagner decomposition and CKR flow theorem.

For D ≥ 1 and nonnegative d, the condition `GluedCutLowerBound d D ρ` is equivalent to the pointwise bound d(x,y)/(800(1+D)) ≤ ρ.metric x y: the forward implication is `path_cut_linear_ineq`; conversely let α=1/(D+1), r=d(x,y), choose dxu=3r/4, duv=r/4, dvy=0, U=αr/4, V=pj=0, cap=αr/8. These values satisfy the inequalities defining the predicate if the target lower bound holds. The next proof obligation is to derive the global measure and lower bound from a genuine tree of blocks, the local input and the four-state flow estimate.

## Build evidence

The supplied README reports Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, exit code 0, zero errors/warnings, and standard axioms only for the 47 audited declarations. Static review found no explicit `sorry`, `admit`, or new `axiom` in code. No independent kernel replay was available in the reviewing environment; the build and audit are supplied claims, not a new verification.

Unzip and run `lake exe cache get`, then `lake env lean GNRSK33L1.lean` from the project directory.

Archive SHA-256: `208eed1256f28f508560b2bb786721582a8e4cfa3067a9cbbbd75afb13d955f7`.
