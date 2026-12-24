# Kolmogorov-width product counterexample — independent Lean audit

Date: December 24, 2026. [Original submitted ZIP](KolmogorovWidthProduct_Lean4331_verified.zip) preserved byte-for-byte.
SHA-256: `b8020889b2cf9eb004dc66d68897d191917e0d6ae03ca576bbe7d4d030679734`.

- Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib checkout verified at `0df444a360eaa60ab8c11dca51a86af692955474`.
- Five proof modules plus the audit script contain 4,797 lines. Each module was compiled independently from the unmodified submitted source to a fresh output directory, using the pinned Mathlib dependency cache; no prior project-specific build artifacts were reused.
- All five module compilations and the 17-declaration axiom audit exited successfully. The build emits 45 minor style/deprecation/unused-variable warnings, no errors. Static search found only a doc comment mentioning `sorry` and `admit`; the audited declarations depend exclusively on the three standard axioms.

## Exact scope

The two main statements `KolmogorovWidthProduct.thm_main_real` and `KolmogorovWidthProduct.thm_main_complex` match Theorem 1.1 of the [paper](https://doi.org/10.5281/zenodo.24740568) as included in the submitted archive: for each integer d ≥ 10^72 divisible by 100, an operator from ℓ¹^{d³} to a d-dimensional complete normed space has width at n=d/2 at least d^(1/4), while its Cartesian square with the maximum norm has width at 2n at most 1. The corollaries `not_universal_real` and `not_universal_complex` refute the uniform positive lower bound separately over both fields. The width definition uses dimension at most n and closed unit balls. This is a stronger, quantitative, both-field formalization than the repository's earlier real quarter-turn counterexample [mo-233102.lean](../mo-233102.lean). No new claim about an external problem-tracker acceptance is made.

## Reproducing the independent check

The original ZIP uses short module names (`import Defs`, etc.) in a subdirectory, not conventional Lake library imports. From the extracted project root, with Lean 4.33.1 and the supplied manifest, fetch the pinned Mathlib cache and then compile in dependency order:

```sh
set -e
lake exe cache get
root="$PWD"
mkdir -p "$root/replay-build"
export LEAN_PATH="$root/replay-build:$(lake env printenv LEAN_PATH)"
cd "$root/KolmogorovWidthProduct"
for m in Defs Geometry Gaussian Probability Net; do
  lean -o "$root/replay-build/$m.olean" "$m.lean"
done
cd "$root"
lean Audit.lean
```

The independent replay used the same dependency paths from an existing pinned Mathlib installation; no source files were changed.

## Independent output

```text
'KolmogorovWidthProduct.failure_prob_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.net_transfer_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.lemma_graph_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.lemma_directions' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.stdGaussian_real_ae_spanning' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.stdGaussian_complex_ae_spanning' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.global_norm_tail_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.global_norm_tail_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.lemma_smallball_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.lemma_smallball_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.lemma_projection_net' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.cor_fixed_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.cor_fixed_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.thm_main_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.thm_main_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.not_universal_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'KolmogorovWidthProduct.not_universal_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
=== Defs ===
Defs EXIT=0
=== Geometry ===
Geometry EXIT=0
=== Gaussian ===
Gaussian EXIT=0
=== Probability ===
Probability EXIT=0
=== Net ===
Net EXIT=0
DONE
```
