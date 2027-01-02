# The Dewar–Kitson–Nixon Sparsity Conjecture in Non-Euclidean Rigidity: Candidate Proofs through Dimension Five

Ma Yicen · 2027-01-02 · [Zenodo preprint DOI](https://doi.org/10.5281/zenodo.25904212).

[Chinese manuscript (22 pages)](DKN_Rigidity_zh.pdf) · [Original source and certificates](DKN_Rigidity_Source.zip) · [Independent small-script replay](small_independent.log).

The candidate addresses [Dewar, Kitson and Nixon, Conjecture 2.7](https://arxiv.org/abs/2007.15978), for finite simple graphs and 1 < p < infinity, p ≠ 2. It proposes independence iff (d,d)-sparsity for all admissible p through dimension five, any noninteger or odd integer p in arbitrary dimension, and even p with p−1 ≥ M(d). For odd p this is existence of a full-row-rank placement, not almost-everywhere rank in every ordering chamber; it is not global rigidity. The manuscript's six-dimensional threshold is p ≥ 46; even p = 4, 6, …, 44 in six dimensions and remaining small even p in higher dimensions are not covered. No ATC or Schanuel assumption.

## Verification scope

Original PDF and ZIP preserved unchanged. The ZIP's `bash verify.sh small` replay exited 0; eight page-10 certificates independently reconstructed from the PDF also matched mod 251 (d=3: 27, 133; d=4: 240, 138, 146, 53, 176, 189). The 6D threshold, basis count 1,672,056 and exponent bound 890,488 were independently checked. The large 38,119-column and 6,615-column matrices have only the original recorded checks, not an independent large run here. Neither the matrix checks nor the small replay establishes the general rooted-tree or tight-subgraph/connection-point arguments. AI-assisted candidate proof, not peer-reviewed or Lean-formalized; no priority claim.

SHA-256:
- PDF: `2a418b2a4c2a649eaaafcba37ee86411531fc8fab98216f475f9ca30c55a8e15`
- Source ZIP: `5acefcdb446fb4b835411e6c50c0474644e0df986cf0d9616ba4783fc3c17655`
