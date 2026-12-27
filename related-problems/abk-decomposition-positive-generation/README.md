# Finite-dimensional decompositions of well-quasi-orders and positive generation of poset algebras

Ma Yicen · 2026-12-27 · [Zenodo preprint](https://doi.org/10.5281/zenodo.25680669) (v1, CC BY 4.0).

- [English article (32 pages)](ABK_Article_en.pdf)
- [Chinese article (30 pages)](ABK_Article_zh.pdf)
- [Bilingual LaTeX source and finite checks](ABK_Article_Source.zip)
- [First-conjecture Lean project](../../lean/ABK_First_Conjecture_Lean4331.zip) and [audit](../../lean/ABK_First_Conjecture-Audit.md)

## Research scope

Theorem A (Sections 1–2) gives a proposed ZFC proof of the original Abraham–Bonnet–Kubiś decomposition conjecture, with a countable partition and order-reflecting maps of its pieces into finite products of the bounding initial ordinal. It is not an order-isomorphism claim. The separate earlier Lean project covers the first conjecture and finite-coordinate strengthening (see its audit for build evidence). It does not verify all of this article.

Section 3 proposes optimal uniform coordinate bounds via iterated nonprincipal ideals. Sections 4–10 propose positive generation for wqos of size at most ℵ₁, preservation/transfer results and necessary obstruction suborders. Appendix A studies a filtration criterion on finite products. The unrestricted positive-generation conjecture for all wqos remains open in this manuscript; the specified obstruction orders are not counterexamples themselves. See [the original paper](https://arxiv.org/abs/math/0702585) and [the decomposition conjecture account](https://arxiv.org/abs/2303.11451).

The English and Chinese manuscripts are original unchanged versions. The supplied archive passed CRC validation. All three supplied Python finite regression scripts were rerun with assertions enabled: 365,568 priority assignment pairs, 25,600 cut cases, 82,944 mixed cases and 124,725 slot profiles. These are finite consistency checks, not verification of the infinite-cardinal statements. The new material received a preliminary reading, not independent full formalization or peer review. AI-assisted research manuscript.
