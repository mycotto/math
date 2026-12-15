# Birch–Swinnerton-Dyer and the Congruent Number Problem
## Collected results, proofs, and open directions

Research collection of Ma Yicen · December 2026

This is an English synthesis and reading guide to the research program, not a new proof of Birch–Swinnerton-Dyer (BSD) or of the general congruent number problem. The linked manuscripts, source files and certificates are the proof records. The result numbers below belong to this collection. A finite arithmetic check is not a verification of an analytic estimate. An unconditional statement in a preprint is not a claim of independent review.

## 1. The questions and their precise relationship

For a positive squarefree integer \(n\), put \(E_n:y^2=x(x-n)(x+n)\). A non-two-torsion point \((x,y)\) gives a right triangle of area \(n\) with sides \(|x^2-n^2|/|y|\), \(2n|x|/|y|\), \((x^2+n^2)/|y|\). Conversely, a triangle \((a,b,c)\) of area \(n\) gives \(x=n(c+a)/b\), \(y=2nx/b\). This identifies the existence question with positive rational rank. The generalized converse asks whether \(L(E_n,1)=0\) implies positive rank for all \(n\). The familiar classes \(5,6,7\pmod 8\) have root number −1 and hence odd analytic rank; they do not exhaust central vanishing.

For an arbitrary elliptic curve \(E/\mathbb Q\), weak BSD identifies the order of vanishing with Mordell–Weil rank. The leading-coefficient formula and finiteness of the Tate–Shafarevich group are separate assertions. Rank-zero and rank-one analytic cases supply a baseline, not an automatic rank-two converse. Even producing one infinite-order point in the rank-two case does not by itself produce two independent points.

## 2. Public results and proof records

| ID | Result and scope | Proof record |
| --- | --- | --- |
| C1 | **Rank-two congruent-number curves.** Prime-sector constructions and prescribed integral-point counts in the rank-two families specified in the paper. Local arithmetic is checked by the supplied scripts; these checks are not a proof of the analytic prime-sector estimates or an exhaustive integral-point search. | [Manuscript and scripts](../rank-two-congruent-number-curves/) · [DOI](https://doi.org/10.5281/zenodo.25053340) |
| C2 | **Rank-one same-hypotenuse uniqueness.** At fixed squarefree area class of Mordell–Weil rank one, a primitive hypotenuse determines the triangle up to exchange of the legs. This is a theorem in a specified rank, not in rank two or arbitrary rank. | [PDF](../same-hypotenuse-rank-one/Rank_One_Same_Hypotenuse.pdf) · [LaTeX](../same-hypotenuse-rank-one/Rank_One_Same_Hypotenuse.tex) · [DOI](https://doi.org/10.5281/zenodo.25141024) |
| C3 | **Exact cyclic Sha growth without new points.** For \(E:y^2=x^3-x\), sufficiently large primes \(p\equiv1\pmod4\), and each \(m\ge1\), the preprint gives infinitely many cyclic degree-\(p\) extensions \(F/\mathbb Q\), split at 2 and \(p\), with \(E(F)=E(\mathbb Q)\) and \(\operatorname{Sha}(E/F)[p^\infty]\cong(\mathbb Z/p\mathbb Z)^{2m}\). No conjectural twist nonvanishing is assumed. | [PDF](../exact-cyclic-sha-growth/Exact_Cyclic_Sha_Growth.pdf) · [LaTeX](../exact-cyclic-sha-growth/Exact_Cyclic_Sha_Growth.tex) · [DOI](https://doi.org/10.5281/zenodo.25159227) |
| C4 | **Quadratic twists and integral points.** The v2 manuscript states an unconditional bound of order \(1.6112^r\) for its fixed integral model, and a separate vanishing-moment result for the nonsquare cubic-twist family. The abc-dependent v1 is retained as history, not counted as independent progress. Neither estimates an effective search cutoff for the congruent number problem. | [Versions and certificates](../integral-points-on-quadratic-twists/) · [v2 DOI](https://doi.org/10.5281/zenodo.25051596) |
| C5 | **S-integral sequel.** For the fixed integral short Weierstrass model, the preprint gives \(C_E C^{|S|}2^r\) for affine \(S\)-integral points on the specified twists. This is a counting bound at given rank, not a rank formula. | [Manuscript and source](../s-integral-points-on-quadratic-twists/) · [DOI](https://doi.org/10.5281/zenodo.25052236) |
| C6 | **Exceptional square class in Browning–Chan.** Companion result for the specified partial-two-torsion models; the \(2/3+\epsilon\) exponent concerns the exceptional class only. It is not a bound for all integral points. | [Manuscript and verifier](../exceptional-square-class/) · [DOI](https://doi.org/10.5281/zenodo.25051842) |
| C7 | **Absolute shtukas, Selmer parity and central derivatives.** The implications are proved under stated arithmetic inputs; the proposed geometric inputs themselves are not established. | [PDF](../../Absolute_Shtukas_and_Congruent_Numbers_EN.pdf) · [LaTeX](../../Absolute_Shtukas_and_Congruent_Numbers_EN.tex) · [DOI](https://doi.org/10.5281/zenodo.24973322) |

### 2.1 Same hypotenuse: what rank one buys

For a primitive triple \((A,B,C)\) with area \(nL^2\), the doubling formula gives \(x(2P)=C^2/(2L)^2\) in lowest terms. In the normalization \(\hat h(P)=\tfrac12\lim_{j\to\infty}4^{-j}h(x(2^jP))\), the doubling recursion of the primitive hypotenuse gives
\[
 C(2P)=C^4+16n^2L^4,\qquad
 0<4\hat h(P)-\log C(P)<\tfrac13\log 2.
\]
In rank one the height is a single quadratic sequence in the free coordinate; the manuscript turns the comparison into strict ordering of the hypotenuses. In rank greater than one it is a quadratic form in several variables. A small height window does not rule out two lattice points in the same window, and a distribution of individual triangles does not count pairs sharing a hypotenuse. See the original [Lowry-Duda–Hassett problem](https://arxiv.org/abs/2002.01024).

### 2.2 What the cyclic construction does and does not show

The relative Selmer condition controls new Mordell–Weil points. The ordinary Selmer group over the extension changes under ramification; the paper compares its local conditions and identifies the resulting Tate–Shafarevich group. These are different roles of Selmer data. A large ordinary Selmer group is not evidence that the additional classes come from points. The result concerns varying finite extensions of a fixed degree, not convergence along one infinite tower, not a statement about high analytic rank over \(\mathbb Q\), and not a refutation of BSD.

## 3. The conditional bridge, stated once

Let \(M=E(\mathbb Q)\otimes\mathbb Q_\ell\), let \(S\) be the rational Selmer space, and let \(J=T_\ell\operatorname{Sha}(E/\mathbb Q)\otimes\mathbb Q_\ell\). The Kummer sequence gives \(0\to M\to S\to J\to0\). Thus a nonzero class in \(S\) is insufficient on its own. For the negative-root-number congruent-number classes, even dimension of \(J\) combined with the stated 2-parity input forces odd rational rank. An endomorphism squaring to −1 on \(J\), or a nondegenerate alternating form, is a sufficient input for that parity step. The finite pure-2-Selmer variant in C7 requires a specific condition on the radical; it does not remove the need for an input.

For central vanishing in arbitrary analytic rank, the proposed exterior-class method has two independent requirements: **construct a nonzero class** from the leading derivative and **control its obstruction projection**. Any claim merely that the projection to \(\bigwedge^r J\) vanishes must be interpreted at its proved strength: it can yield a nonzero rational direction, not automatically \(r\) independent directions. For example, in a split extension a decomposable wedge with one vector in \(M\) and \(r-1\) independent projections to \(J\) satisfies that vanishing. Full rank needs stronger descent into \(\bigwedge^r M\), or a separate arithmetic input.

## 4. Open research program

This section records mathematical targets, not completed results. It does not reproduce private conversations, unpublished certificates, or provisional numerical claims.

| Track | Structural step still needed | Not implied by current evidence |
| --- | --- | --- |
| Central derivatives and algebraic independence | Identify precisely which periods or height pairings represent the derivatives; prove the needed nonvanishing or independence after normalizing and descending to the base field. | A complex or \(p\)-adic derivative identity, numerical independence, or an auxiliary Hessian of rank ≥2 does not construct independent rational points. |
| Rank-two Heegner classes and visibility | Distinguish finite-depth local certificates, points over auxiliary fields, and Galois descent. Produce a rational non-torsion point, then an independent second direction for weak BSD; alternatively prove the stated visibility step with its global hypotheses. | A modular evaluation or independent points over a ring class field do not ensure nonzero rational traces. |
| Selmer towers, genus-one coverings, and zero-cycles | Turn an infinite compatible lift into an odd-degree zero-cycle on an appropriate 2-primary genus-one torsor or prove a relevant local-to-global theorem. Check the torsor, period, and compatibility maps explicitly. | Finite-depth survival, local solvability, and large finite Sha do not force a rational point. An odd-degree cycle only kills a torsor when its period is coprime to that degree. |
| Arithmetic tensors and exterior-square descent | Exhibit a compatible arithmetic tensor or determinant class and show that its image comes from the rational point subspace, rather than only the full Selmer space. Derive the identification with a central derivative if the construction uses one. | Tensor powers amplify existing structure; they do not by themselves supply the missing descent. |
| Heights and effective windows | Separate an upper bound on the count of integral points from a bound on the coordinates of all points. For Vojta-type arguments, identify the precise uniform height input and handle its exceptional set. | Conditional height control off an exceptional set does not prove equality or uniqueness on that set. It also does not manufacture the first rational point. |
| Same hypotenuse beyond rank one | Classify or exclude higher-rank collision families; distinguish fixed-block or fixed-curve finiteness from a uniform statement. | A one-variable rank-one ordering, or a finite list of checked supports, does not settle the full Lowry-Duda–Hassett question. |

In particular, a proof of \(L(E_n,1)=0\Rightarrow\operatorname{rank}E_n(\mathbb Q)>0\) for all \(n\) would settle the relevant central-value implication for congruent numbers but would still not be the full weak BSD equality. Inputs from abc, Vojta, low-Selmer-corank theorems, and relative Selmer variation must each be cited at the range actually used.

## 5. Working with this collection

Start with C2 for a self-contained special case and C3 for the distinction between growth of Selmer classes and growth of points. Use C1 and C4–C6 for the companion arithmetic and reproducibility records. Read C7 before treating any analytic-to-arithmetic route as a theorem. Existing PDFs, sources, certificates and DOI versions have not been overwritten. For any new result, add the precise statement, hypothesis status, exact source revision, and which finite checks were actually rerun; do not promote a proposed bridge into the results table.
