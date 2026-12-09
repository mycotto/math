# Exact Square-Pair Optimality at Half Coupling

mycotto · December 9, 2026 · [Zenodo preprint v2](https://doi.org/10.5281/zenodo.24995237)

In the symmetric two-band Abrikosov lowest-Landau-level model with total mean mass 2, the computer-assisted certificate gives the exact square-pair value at coupling 1/2. The stationary formulation uses the prescribed-flux periodization theorem. This is not a result for the full two-band Ginzburg–Landau model, a coupling interval, or a Lean formalization.

- [Original proof (Chinese)](Abrikosov_Exact_Infinite_Dual_2026-12-09.md)
- [Reproduction archive](Abrikosov_Half_Coupling_Reproduction_2026-12-09.zip)
- [Fresh full rebuild, 22 successful gates](Abrikosov_Independent_Rebuild_2026-12-09.json)

To reproduce, unpack the archive and run `python3 verify_exact_certificate.py`. The archive preserves the upstream headers under their own licenses.

## English manuscripts

- [Standalone proof, 28 pages](Exact_Two_Band_Abrikosov_Ma_Yicen.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.24995237)
- [Consolidated Gabor–Abrikosov edition, 246 pages](From_Hexagonal_Gabor_to_Abrikosov_Exact_Two_Band_Edition.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.24995318). Appendix C contains the same half-coupling proof in its broader context.

## Rigidity and the global square phase

[Complete Rigidity of Optimal Two-Band Abrikosov States and a Global Square Phase](Two_Band_Abrikosov_Rigidity_and_Square_Phase.pdf) · [Preprint and DOI](https://doi.org/10.5281/zenodo.25009579) · [LaTeX and arithmetic checks](Two_Band_Rigidity_Source.zip)

This separate 23-page follow-up classifies periodic and stationary equality states, establishes the fixed-flux parity dichotomy, and gives an explicit square-phase interval of radius 10⁻²⁰ about half coupling. The exact endpoints and the full two-band Ginzburg–Landau problem are not claimed. The source archive contains only the new manuscript and its 18 arithmetic checks; the earlier certificate and reproduction archive are linked above.
