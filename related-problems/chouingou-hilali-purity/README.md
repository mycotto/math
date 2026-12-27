# Non-pure elliptic Sullivan models of total Betti number eight: a counterexample to a purity assertion of Chouingou and Hilali

**Author:** Ma Yicen • **Date:** 2026-12-27 • **Version:** v1 • **License:** CC BY 4.0

[Zenodo DOI](https://doi.org/10.5281/zenodo.25676729)

- [English manuscript (3 pages)](Nonpure_Elliptic_Sullivan_Models.pdf)
- [LaTeX, exact cohomology calculation, and reproducibility notes](Nonpure_Elliptic_Sullivan_Models_Source.zip)

## Statement and scope

An explicit simply connected minimal Sullivan algebra with two even and four odd generators is elliptic and has Poincaré polynomial (1+t^2+t^3+2t^7+t^{11}+t^{12}+t^{14}). Its degree-four even indecomposable has no closed representative; a nonzero triple Massey product also proves nonformality. The construction extends to infinitely many formal dimensions. The paper gives two quasi-isomorphisms reducing the cohomology calculation to a 16-dimensional complex.

This contradicts the literal purity assertion in [Chouingou–Hilali (2020), Corollary 1.4](https://math.ubbcluj.ro/~mathjour/fulltext/2020-1/chouingou-hilali.pdf). An earlier all-odd example in [Zaim–Chouingou–Hilali (2020)](https://doi.org/10.1155/2020/3195926) is acknowledged; the present example instead has an intrinsically nonclosed even generator. It is **not** a counterexample to the Hilali conjecture (six generators versus eight total Betti numbers). No first-discovery claim, independent peer review or Lean formalization is asserted. AI assistance was used in research and writing.

## Reproducibility

Extract the source ZIP, run `python3 check_cohomology.py` for exact rational rank calculations and compile the included TeX. The expected cohomology dimensions appear in `computation.txt`. The PDF and ZIP are byte-identical to the Zenodo release.

| File | SHA-256 |
|---|---|
| Nonpure_Elliptic_Sullivan_Models.pdf | `e8384b4c53a0d883eeb043db63a35e5a2175023372b49bc59828d478712edadd` |
| Nonpure_Elliptic_Sullivan_Models_Source.zip | `a5f645d4d66eb0841a0e9416c8fe527e235d73de38d62f88764ecaf9b5357b7c` |
