# James-space Lean lemmas

Source: [A fixed-point-free map on the James unit ball with exact iterate bounds](../james-space-fixed-point.tex) ([preprint](https://doi.org/10.5281/zenodo.24809489)).

| ID | Source section | Verified result | Lean source |
| --- | --- | --- | --- |
| JAMES-06 | §3 | Removing a middle value lying between its two neighbors cannot decrease the sum of squared jumps. | [Source](JamesRemoveMiddle.lean) |
| JAMES-07 | §2 | Coordinate formula for every natural-number iterate of the diagonal affine map. | [Source](JamesDiagonalIterate.lean) |
| JAMES-08 | §2 | The diagonal affine map preserves the zero limit under the stated coefficient limit. | [Source](JamesDiagonalTendstoZero.lean) |
| JAMES-09 | §3 | A strict drop in a tail supremum guarantees attainment on the removed finite interval. | [Source](JamesTailSupDrop.lean) |
| JAMES-10 | §3 | Tail suprema of a bounded-above sequence are antitone. | [Source](JamesTailSupAntitone.lean) |
| JAMES-11 | §3 | A positive tail supremum of a null sequence is attained. | [Source](JamesTailSupPosAttained.lean) |
| JAMES-12 | §3 | Taking tail suprema fixes every antitone sequence. | [Source](JamesTailSupRetraction.lean) |

Each file was independently compiled with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Audits report only `propext`, `Classical.choice`, and `Quot.sound`. These are individual lemmas, not a formalization of the whole paper.
