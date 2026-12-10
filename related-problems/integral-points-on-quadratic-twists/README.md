# Rank Bounds for Integral Points on Quadratic Twists via Local Reduction and Spherical Codes

- **Version 2 (unconditional):** [PDF](integral-points-on-quadratic-twists-v2.pdf) · [source and certificate](integral-points-on-quadratic-twists-v2-source.zip). Establishes the unconditional rank bound with base 1.6112 and vanishing moments for the nonsquare cubic-twist family.
- **Version 1 (preserved):** [PDF](integral-points-on-quadratic-twists.pdf) · [source and certificate](integral-points-on-quadratic-twists-source.zip) · [Zenodo](https://doi.org/10.5281/zenodo.25050828).

## Version 1 documentation


English preprint. For twists of a fixed nonsingular integral short Weierstrass model, the manuscript gives an unconditional bound of order 2^r for affine integral points, and a bound of order 1.6112^r under the rational abc conjecture. The latter bound is unconditional in each fixed polynomial-height window. No effective search cutoff is asserted. This is not a proof of abc or BSD.

Build: run pdflatex twice on integral-points-on-quadratic-twists.tex. Reproduce the parameter bounds with Python 3 (python certify.py) and the quartic and local-label identities with SymPy (python identities.py). Compare to certificate.txt and identities.txt. These scripts check the stated finite certificates, not the entire proof.
