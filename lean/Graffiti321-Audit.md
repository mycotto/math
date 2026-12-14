# Graffiti.pc Conjecture 321: Lean verification

[Source](Graffiti321.lean) · [Original problem](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=188) · [Manuscript](../24725408-321.pdf) · [DOI](https://doi.org/10.5281/zenodo.24725408)

The source is unchanged from the supplied Graffiti321 Lean 4 V2 project. It formalizes the original 1/3 conjecture and the sharp improvement: at ratio at least 8/25, every graph in the stated class is well totally dominated or isomorphic to the five-vertex path. That path attains equality and has minimal total dominating sets of different sizes.

## Independent check

- Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Reproduce with `lake env lean Graffiti321.lean` from a project with the pinned toolchain and dependencies, adjusting the source path as needed.
- The standalone source was compiled independently against the pinned Mathlib build: exit code 0, no errors or warnings.
- Source SHA-256: `c2e5c8c0b12e8a50cbcac5f8365f144b29de7432078eb1e5bd9398cfbfc583d8`.

```text
'Graffiti321.card_le_six_of_ratio_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti321.graffiti321_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti321.graffiti321_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti321.conjecture_321' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti321.pathGraph5_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti321.pathGraph5_not_wellTotallyDominated' depends on axioms: [propext, Classical.choice, Quot.sound]
```
