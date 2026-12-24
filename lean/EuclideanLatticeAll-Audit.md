# Euclidean integer-lattice Lipschitz extension — Lean audit

- [Original manuscript, Theorem 1](../24774082-euclidean-integer-lattice.pdf) · [TeX](../24774082-euclidean-integer-lattice.tex)
- [Unchanged single-file formalization](EuclideanLatticeAll.lean)
- Source size: 432,949 bytes; 7,915 lines; 257 explicit theorem/lemma declarations. Source SHA-256: `a3945488ab2368fef6ea1134c24e52210b09a15db79f0956b4fc6b75313663d1`.

## Scope

For n ≥ 1, and B a product of consecutive integer intervals each containing at least two integers (possibly unbounded), the formalized extension modulus satisfies

```text
(1/3) n^(1/6) ≤ E_n(B) ≤ E_n(Z^n) ≤ (4π + 2√2) n^(1/6).
```

`EuclideanLattice.thm_main_box` is the general lattice box theorem, and `EuclideanLattice.thm_main_unitCubeBox` specializes it to B = {0,...,m}^n. The definitions quantify over complete real normed vector spaces in a universe-polymorphic way, and over unit-Lipschitz data on the specified subset, with an extension to all of Euclidean space. This checks Theorem 1, not the separate internal extension estimate or the unrestricted problem over all subsets.

## Independent replay (2026-12-24)

- Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Downloaded the pinned dependency cache and ran `lake env lean EuclideanLatticeAll.lean` in that Mathlib checkout. Exit code **0**. The file was not modified. Static scan found no `sorry`, `admit` or new axiom declarations.
- Compiler output below includes two harmless unused/unreachable-tactic linter warnings, not proof errors.

```text
Try this:
  [apply] ring_nf
  
  The `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
    
  Note that `ring` works primarily in *commutative* rings. If you have a noncommutative ring, abelian group or module, consider using `noncomm_ring`, `abel` or `module` instead.
EuclideanLatticeAll.lean:4346:47: warning: Unused tactic linter: `ring` does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
EuclideanLatticeAll.lean:4346:47: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'EuclideanLattice.thm_main_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'EuclideanLattice.thm_main_unitCubeBox' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Both main declarations depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`. This is a Lean verification of the formal statements, not a claim of priority or peer review.
