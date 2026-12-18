# An exact trace relation for the explicit points on the Legendre curve

**Ma Yicen · 18 December 2026 · Research preprint**  
**Zenodo:** [10.5281/zenodo.25383831](https://doi.org/10.5281/zenodo.25383831)

For compatible Kummer levels (d=r+1) and (D=r^{2n+1}+1), the trace of Ulmer's explicit points is ([(-r)^n]P_j+[n](0,0)). The note compares this identity with the fixed negative sign in [Ulmer (2014), Remarks 9.4(3), p. 188](https://dlulmer.github.io/research/papers/2014a.pdf). It is a correction to a trace identity, not a new case of BSD.

- [English manuscript (PDF)](Legendre_Trace_Note.pdf) and [LaTeX source](Legendre_Trace_Note.tex)
- [Independent finite-field checks](trace_check.py) and [expected output](trace_check.txt)

Run `python3 trace_check.py` with no third-party Python dependencies. The first check adds all 61 points over the field of size (3^{30}); divisor reduction gives the same result over the field of size 27. These computations supplement the general proof in the note. The preprint was prepared with AI assistance and awaits independent review.
