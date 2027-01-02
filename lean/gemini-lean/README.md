# Gemini Helium Lean 4 reproduction archive

2027-01-03 · AI-assisted supplementary software · Lean 4.33.1

23 independently rebuilt projects covering 22 manuscripts; 1,680 audited declaration entries, including overlaps. The exact formalized statements and coverage limits are recorded in the individual archives. Successful compilation and standard-axiom audits do not certify the complete original conjectures or constitute peer review.

## Public source and independent verification logs

| Batch | Projects | Audit entries | Original source archive and logs (Zenodo DOI) |
| --- | --- | ---: | --- |
| 1 | Dement; Chouingou–Hilali; Liu–Ponnusamy; Ulmer; Gun–Murty–Rath | 216 | [10.5281/zenodo.25894013](https://doi.org/10.5281/zenodo.25894013) |
| 2 | Ryser; Einstein five-summand flag manifolds; circulant diameter; Palka negativity | 226 | [10.5281/zenodo.25894676](https://doi.org/10.5281/zenodo.25894676) |
| 3 | Martin–Walji; great-circle restriction; Burger–Li–Sarnak (two implementations); Wu | 305 | [10.5281/zenodo.25895265](https://doi.org/10.5281/zenodo.25895265) |
| 4 | Ito; Young; sparse coboundaries | 311 | [10.5281/zenodo.25895825](https://doi.org/10.5281/zenodo.25895825) |
| 5 | Hu–Truong; Canning | 199 | [10.5281/zenodo.25896190](https://doi.org/10.5281/zenodo.25896190) |
| 6 | Martinet nine-dimensional conjecture; Browning–Chan exceptional square class | 154 | [10.5281/zenodo.25902099](https://doi.org/10.5281/zenodo.25902099) |
| 7 | Quadratic-twist integral-point rank bounds; Dixmier–QSIN local conjugation | 269 | [10.5281/zenodo.25902910](https://doi.org/10.5281/zenodo.25902910) |

The Dement project independently reproduces an existing proof of three corrected identities. Other projects generally verify selected algebraic or combinatorial components, modeled examples, or conditional reductions. External geometric and analytic inputs remain outside the verified Lean scope. Both BLS projects overlap, and audit counts are not counts of unique new mathematical theorems.

## Archive SHA-256

```
e8a820ff9c0447c24a74a463770df1da094c52f57f66194f78538065c3a07a3b  Gemini_Lean_2027-01-02_Batch1.zip
d0d740045632e7c8680a123ce7a4677d555ae7b9cfc35577ad6c69a104ee8118  Gemini_Lean_2027-01-02_Batch2.zip
c728a74271d689fb8afa3c073b00b4ac7cf13eaa7954156d6768113b61e14a10  Gemini_Lean_2027-01-02_Batch3.zip
903436f9a8480faa58539aa18d6a3b9405429ce28ffe1c4c23491c72147cd39c  Gemini_Lean_2027-01-02_Batch4.zip
e3834062313220d009b86585082eb5153fad881a24116aacaba9cd65c086a59e  Gemini_Lean_2027-01-02_Batch5.zip
49856dbe217fc2f4ae9fde8502f5e7ae896568523dac504c3ed32f44c28e308a  Gemini_Lean_2027-01-02_Batch6.zip
e46e913bc60b6b282c84d895e58557121410609b84caf361ca64935a935c4313  Gemini_Lean_2027-01-03_Batch7.zip
```

## Reproduction

Download the ZIP from the linked DOI, extract each original project into its own directory, follow the included pinned toolchain and README, run `lake build`, and replay the specified axiom audit. Every release includes source packages, coverage notes, and independent audit/build evidence. Read the batch README for limitations. This is a supplementary software index, not a claim of complete conjecture proofs.

## Combined GitHub mirror

[Download all five original archives, with checksums](Gemini_Lean_2027-01-02_All_Batches.zip).

SHA-256: `d864ac577a27c4bb6e29ffdf9933b8c63fb817d37c06cff542dac794c617e8f1`.

[Download Batch 6, two older manuscripts and independent verification logs](Gemini_Lean_2027-01-02_Batch6.zip). Martinet: rational cyclic-order contradiction scores and arithmetic, not the Euclidean geometry bridge or external classification. Browning–Chan: general algebraic forward/reverse parameterizations, squarefree decomposition, isogeny identities and reconstruction, not analytic counts or moment bounds.

[Download Batch 7](Gemini_Lean_2027-01-03_Batch7.zip). Quadratic twists: integer local/parametrization and finite weighted-kernel algebra, not geometric projection realization, analytic heights or final rank bounds. Dixmier/QSIN: finite sparse supports, weighted inequalities, Hilbert–Schmidt and semidirect algebra, not Haar analysis or full nonunitarizability.
