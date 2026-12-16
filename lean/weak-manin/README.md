# Weak Manin bounds: supporting Lean lemmas

**Coverage: lemmas only. This is not a Lean proof of the weak Manin bound.**

- [Original Lean source](WeakManinDeepened.lean) · [research manuscript](../../related-problems/manin-mazur-vojta/Weak_Manin_in_All_Dimensions.pdf)
- The original file compiled unchanged with Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), with exit status 0 and **nine** `sorry` warnings. Run `lean WeakManinDeepened.lean` with that toolchain; no Mathlib import is required.
- All 16 declarations listed in the closing `#print axioms` block were checked: none uses `sorryAx` or a nonstandard axiom. Their dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.
- The substantive supporting results include the finite-sum bound, the binomial growth comparison, and the integer-model telescoping lemma `profile_exponent_le_degree`. The latter assumes `HasDescentStep`; it does not construct a descent on families of rational points.
- The nine placeholders are at lines 61–77. The declarations named `thm_count` and `thm_main` conclude `True`, and the structures for the external height and slope inputs also only carry `True`. The actual height counting bound, the geometric descent step, and the use of the external theorems are not formalized here.
