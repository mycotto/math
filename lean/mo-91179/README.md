# MO 91179: Correlated Brownian exit time in Lean 4

This directory accompanies [the accompanying preprint](https://doi.org/10.5281/zenodo.24735884) and [the original problem](https://mathoverflow.net/questions/91179).

The [source archive](MO91179-Lean-v3-Verified.zip) proves `BrownianSquareTarget.squareMeanEqualsSeries_verified` for every correlation |ρ| ≤ 1, including both endpoints. It contains the Lean source, pinned toolchain and Mathlib dependencies, reproducibility instructions and axiom-audit logs. The proof was developed with ChatGPT 6 Pro and independently checked using Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
