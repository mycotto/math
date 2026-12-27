# ABK first conjecture — formalization scope and build evidence

Date: 2026-12-27. Archive: [ABK_First_Conjecture_Lean4331.zip](ABK_First_Conjecture_Lean4331.zip).

## Exact scope

The supplied project reaches the complete first Abraham–Bonnet–Kubiś conjecture: every well-quasi-order is a countable union of better-quasi-orders, with the induced preorder on each piece. It also reaches the finite-coordinate strengthening in the submitted manuscript. It does not address the second conjecture on Boolean-algebra generation or the manuscript's other extensions.

- `ABK.abk_conjecture_one_barriers` quantifies over arbitrary types with a preorder and a well-quasi-order hypothesis. Its conclusion is a countable family of subsets whose union is the whole type, each satisfying `BarrierBQO`.
- `ABK.abk_conjecture_one` gives a natural-number coloring with every fiber a bqo in the continuous-array definition.
- `ABK.finite_coordinates_on_pieces` gives the positive finite-dimensional order-reflecting coordinate map on each fiber; for any infinite cardinal κ bounding the underlying cardinality, its coordinates lie below the initial ordinal κ.
- The barrier, prefix and **proper** shift-extension definitions were compared with [Abraham–Bonnet–Džamonja–Pouzet, arXiv:2303.11451v3, Abstract and Definitions IV.1, IV.4, IV.8](https://arxiv.org/html/2303.11451v3). The code transfers the continuous-array result to the barrier definition, not merely to a finite special case. The independent coordinate comparison proves a weaker finite-dimensional order on each piece, not that the original induced order embeds as an order isomorphism.

## Evidence and independent source inspection

- Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The submitted cloud build from a re-extraction of the ZIP reports 976 successful jobs. Fourteen declarations including both main theorem formulations and key intermediates are audited by `Audit.lean`; all reported transitive axiom dependencies are `propext`, `Classical.choice`, `Quot.sound`.
- Separately downloaded the original archive, checked the ZIP integrity and SHA-256, inspected the actual theorem signatures and definitions in the source, and scanned its 1,374 lines of Lean (eight component modules, top-level module and audit file) for proof holes, extra axioms, native_decide and unsafe declarations; none found. The source includes the ideal hierarchy, cardinal filtration and projection, well-founded path construction, cardinal induction, continuous-array Ramsey lemma and barrier transfer. The pinned Lean toolchain was not available on the independent review computer, so the reviewer did not independently rerun the compiler. The evidence is the supplied successful cloud build plus independent source/scope inspection, not external peer review.
- Exact archive SHA-256: `7a13908d0d3844e66e5abca3354b43762bfa3678ba2b11fb01acc215bee579d4`.
- Git blob SHA: `c89ca5c032b6879b5572328038c9fca386d0b13e`.

## Build output supplied by the cloud task

Local workspace prefixes removed from the log for portability.

```text
$ lean --version
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
$ lake --version
Lake version 5.0.0-src+819816b (Lean version 4.33.1)
$ git -C .lake/packages/mathlib rev-parse HEAD
0df444a360eaa60ab8c11dca51a86af692955474
$ unzip -t ABK_First_Conjecture_Lean4331.zip
Archive:  ABK_First_Conjecture_Lean4331.zip
    testing: ABK/                     OK
    testing: ABK/Ideals.lean          OK
    testing: ABK/BQO.lean             OK
    testing: ABK/Decomposition.lean   OK
    testing: ABK/Arrays.lean          OK
    testing: ABK/Barriers.lean        OK
    testing: ABK/Hierarchy.lean       OK
    testing: ABK/Filtration.lean      OK
    testing: ABK/Ramsey.lean          OK
    testing: ABK.lean                 OK
    testing: Audit.lean               OK
    testing: README.md                OK
    testing: lakefile.toml            OK
    testing: lake-manifest.json       OK
    testing: lean-toolchain           OK
No errors detected in compressed data of ABK_First_Conjecture_Lean4331.zip.
The build and audit below run from the extracted archive with the pinned Mathlib package tree.
$ lake build
✔ [967/976] Built ABK.Arrays (1.8s)
✔ [968/976] Built ABK.Ideals (2.1s)
✔ [969/976] Built ABK.Ramsey (1.9s)
✔ [970/976] Built ABK.Filtration (2.1s)
✔ [971/976] Built ABK.BQO (1.9s)
✔ [972/976] Built ABK.Hierarchy (2.0s)
✔ [973/976] Built ABK.Barriers (1.7s)
✔ [974/976] Built ABK.Decomposition (2.9s)
✔ [975/976] Built ABK (1.6s)
Build completed successfully (976 jobs).
$ lake env lean Audit.lean
ABK.finite_coordinates.{u} {P : Type u} [Preorder P] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
  (hP : Cardinal.mk P ≤ κ) (h : WellQuasiOrdered fun x1 x2 => x1 ≤ x2) : Nonempty (ABK.Coordinates P κ)
ABK.finite_coordinates_on_pieces.{u} {P : Type u} [Preorder P] {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
  (hP : Cardinal.mk P ≤ κ) (h : WellQuasiOrdered fun x1 x2 => x1 ≤ x2) :
  ∃ color, ∀ (n : ℕ), ∃ d, 0 < d ∧ ∃ f, ∀ (x y : { x // color x = n }), f x ≤ f y → x ≤ y
ABK.abk_conjecture_one.{u} {P : Type u} [Preorder P] (h : WellQuasiOrdered fun x1 x2 => x1 ≤ x2) :
  ∃ color, ∀ (n : ℕ), ABK.BQO { x // color x = n }
ABK.abk_conjecture_one_barriers.{u} {P : Type u} [Preorder P] (h : WellQuasiOrdered fun x1 x2 => x1 ≤ x2) :
  ∃ pieces, ⋃ n, pieces n = Set.univ ∧ ∀ (n : ℕ), ABK.BarrierBQO ↑(pieces n)
'ABK.CIdeal.wellQuasiOrdered' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.CIdeal.mk_le_max_of_wqo' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.LowerSet.exists_countable_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.ClosureRules.mk_stageSet_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.ClosureRules.stageSet_limit_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.ClosureRules.stage_zero_or_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.exists_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.clopen_ramsey' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.BQO.pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.BQO.barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.finite_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.finite_coordinates_on_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.abk_conjecture_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ABK.abk_conjecture_one_barriers' depends on axioms: [propext, Classical.choice, Quot.sound]
$ source scan for proof placeholders and axiom declarations
Source scan passed.
Automated audit passed for 14 declarations. The only axiom names reported are propext, Classical.choice and Quot.sound.
```

Reproduce with the project's pinned toolchain and README instructions, using `lake build` and `lake env lean Audit.lean`.