# Related Conjectures and Scope Notes

This index separates special cases, reductions and neighboring questions from complete statements. “Not established here” describes the linked work, not the literature as a whole.

| Topic | Repository evidence | Scope note |
| --- | --- | --- |
| Gaussian Gabor optimization | [Double-endpoint preprint](../Gaussian_Gabor_Hexagonal_Optimality.pdf) · [density 3](../Gaussian_Gabor_Density_Three.pdf) · [density 4/3](../Gabor_Density_Four_Thirds.pdf) · [Lean shell count](../lean/HexagonalShell.lean) | Optimizing the ratio and separately optimizing both endpoints are different claims. The separate Landau problem on schlicht disks is not resolved by this Gabor preprint. |
| Audenaert norm compression | [Trace norm p = 1](../24771247-audenaert-trace-norm-endpoint.pdf) · [Lean project](../lean/Audenaert_TraceNorm_Endpoint_Lean4331.zip) · [diagonal-block manuscript](../AudenaertDiagonalBlockCompression.pdf) | An endpoint or a diagonal-block family is not the unrestricted all-p statement for arbitrary blocks. |
| Goebel–Kirk and fixed points | [Hilbert threshold](../24769992-sharp-hilbert-space-fixed-point-threshold.pdf) · [c₀ two thresholds](../24790005-goebel-c0-thresholds.pdf) · [positive displacement](../goebel-positive-displacement.pdf) | Distinguish the underlying space, the uniform bound on iterates and the endpoint examples. The c₀ case is not a threshold for all Banach spaces. |
| Gasull 12, 24 and 26 | [Period convexity](../24725134.pdf) · [four-step Poncelet family](../lean/Poncelet_Cubic_FourStep_Lean_4.33.1.zip) · [cubic cube moments](../lean/CubicCubeMoments-Lean-4.33.1.zip) · [univariate moments](../24725553.pdf) | Missing-degree range, a cubic example family, degree at most three and a one-dimensional unweighted variant, respectively. |
| Gaussian polynomial stability | [Continuous time](../24725055.pdf) · [discrete time](../24724965.pdf) | The distributions and conclusions differ. A monotonicity or asymptotic result in one regime does not transfer automatically. |
| Graph metrics and Banach–Mazur distance | [GNRS for K₃,₃](../24776572-gnrs-k33-l1.pdf) · [five-dimensional Banach–Mazur estimate](../24772358-five-dimensional-banach-mazur-distance.pdf) · [Lean project](../lean/Banach_Mazur_5_Lean4331.zip) | A particular graph, not general GNRS; an upper bound, not the exact distance. |
| Yang–Mills in 2+1 dimensions | [Conditional proof and remaining steps](../24424455-ym-proof.pdf) · [conditional resampling](../24468943-ym2.pdf) | These are not completed continuum mass-gap proofs. |
| Fröberg and Tingley | [Degree bounds](../24375612-froberg.pdf) · [strictly convex spaces with a nonsmooth point](../23094991-a-proof-of-tingley-s-conjecture-for-finite-dimensional-real-strictly-convex-spaces-wi.pdf) | Keep the degree and norm hypotheses; no unrestricted statement follows from these records. |
| Plane-branch Bernoulli moments | [Manuscript](../Bernoulli_Moments_of_Plane_Branches.pdf) · [centered sine sum in Lean](../lean/CenteredRectangle.lean) | The Lean file checks the finite-sum identity, not the full spectral-moment theorem. |

- [Quadratic twists with a point of almost minimal height](quadratic-twists-small-height/): English preprint on family-level counting; not an individual-rank or BSD criterion.

- [Rank Bounds for Integral Points on Quadratic Twists via Local Reduction and Spherical Codes](integral-points-on-quadratic-twists/): unconditional rank base 2; base 1.6112 conditional on rational abc.

- [Martinet's nine-dimensional conjecture and generation modulo two](martinet-nine-dimensional-conjecture/): preprint addressing Conjecture 1.4 by completing the cyclic quotient cases.

- [The exceptional square class in the Browning–Chan theorem](exceptional-square-class/): unconditional density and fixed moments of integral points off the rational two-torsion.

- [Squarefree values in rectangular boxes](squarefree-values-rectangular-boxes/): power-saving Euler-product density conditional on the truncated Vojta inequality.

- [Brocard–Ramanujan spectral cutoff](brocard-spectral-cutoff/): research note using a published spectral height comparison and an external search; no priority claim.

- [Congruence covers and a proposed del Pezzo Manin bound](del-pezzo-manin/): conditional bounded-degree cover and a separate unverified point-counting argument.

- [Weak Manin bounds in all dimensions and Mazur's radical counting](manin-mazur-vojta/): two research drafts; proposed conditional counting deductions, with a separate unconditional construction in the Mazur note.

- [Uniform coboundary expansion over abelian coefficients](uniform-coboundary-expansion/): two separate candidate constructions (all abelian coefficients in degrees below d, and all finite groups in degrees zero and one); independent proof audit pending.

- [Dixmier problem for locally compact groups](dixmier-locally-compact/): two scoped preprints on free lattices and the QSIN criterion; not a solution for all locally compact groups.

- [Sparse relations and coboundary expansion](sparse-coboundary-expansion/): proposed answer to Chapman–Lubotzky Problem 6.5 with uniform same-degree permutation Hamming estimates in dimension two; higher-dimensional supplements retain unresolved geometry. Separate from the [earlier discrete-coefficient preprints](uniform-coboundary-expansion/).
- [Clemens: relative primeness](clemens-relative-primeness/): candidate answer to Question 3.1 for both E₁ and its countable power under the original ccc-idealistic convention; preliminary independent check, not peer review or the general Kechris–Louveau dichotomy.
- [HOD successor-cardinal questions](hod-successor-questions/): relative affirmative deductions for Cummings–Friedman–Golshani Question 7.5 and Goldberg–Poveda Question 3, contingent on the Berkeley Group's recent Theorem 3.11.
- [Jordaan–Kumar: two-point zero interlacing](jordaan-kumar-interlacing/): proofs of Conjectures 1 and 2 (Meixner–Pollaczek and Pseudo-Jacobi); positive residues give a unique assignment of the two completion points, including same-gap and exterior cases under the stated hypotheses.
- [Liu–Ponnusamy: log-harmonic coefficient difference](liu-ponnusamy-coefficients/): elementary analytic counterexample to Conjecture 5.1(c), together with genuinely nonanalytic examples; classical Fekete–Szegő already implies the analytic failure. No claim about the other coefficient bounds or the covering conjecture.
- [Chouingou–Hilali: non-pure elliptic Sullivan models](chouingou-hilali-purity/): explicit six-generator model of total Betti number eight, with a nonclosed even indecomposable and a nonzero Massey product; refutes the literal purity assertion of Corollary 1.4, not the Hilali conjecture.
- [Debs–Saint Raymond: Borel complexity and separation rank](debs-saint-raymond/): candidate counterexample to Conjecture 8.5 and ordinal classification, with uniform Fin³ non-reducibility on positive restrictions of the constructed examples; not peer-reviewed or formalized.

- [Benhamou: successor closure of Tukey spectra and SSH](tukey-shelah-strong-hypothesis/): local equivalence with pseudopower equality at each singular cardinal, plus a relative consistency counterexample; not a proof of SSH or the Jónsson successor conjecture.

- [ABK: finite-dimensional decomposition and positive generation](abk-decomposition-positive-generation/): first conjecture and finite-coordinate strengthening have an earlier Lean project; positive generation up to ℵ₁, optimal uniform bounds and filtration dichotomy are new manuscript claims. General positive generation remains open.

- [Fermat surfaces: self-intersection formula counterexample](fermat-self-intersection-formula/): explicit elliptic quintic with self-intersection −5 rather than +5 in Wang's arXiv v3 formula; correction by off-branch defects and power-map family. Not a counterexample to bounded negativity on a fixed surface.

- [Strong Mazur conjecture and covering exponents](strong-mazur-covering-exponents/): conditional reductions (C for real closure; C and S for the quantitative exponent and discrepancy), with unconditional trace-kernel examples; not an unconditional solution or a Lean-verified theorem.

- [Five-summand classical flag manifolds: Einstein metric counts](einstein-five-summands/): candidate exact counts 5, 6 or 8 for the stated family; full computational certificate replay passed, but the general Böhm–Wang–Ziller finiteness conjecture is not addressed.

- [Ryser covering conjecture: balanced intersecting hypergraph constructions](ryser-balanced-covering/): candidate all-rank balanced counterexamples with multiple intersections, bounded intersections and infinite subsequence linear constructions. All-rank exact one-point intersection with full covering number remains open here.

- [Hall's Question 3: choice extension without an SVC witness](hall-choice-extension/): proposed ZFA countermodel preserving the pure part and atoms; not a result in pure ZF or a peer-reviewed proof.

- [Liu–Ponnusamy: sharp covering and logarithmic coefficients](logharmonic-covering-coefficients/): proposed covering conjecture 5.2 and all-degree spiral counterexample to 5.1(c); partial 5.1(b), larger computational supplement pending public deposit.

- [Common upper bounds with dependent choice](dc-common-upper-bounds/): candidate symmetric-ground hypergraph construction with DC below a regular support bound and injective KWP₁; proposed strengthening of Chen's surjective KWP₁* result for uncountable regular bounds. Not a refutation of the HOD conjecture or a result for a single classical Prikry extension.

- [Canning's conjecture: lines on Fano complete intersections](canning-complete-intersections/): candidate joint-Jacobian extension of Yu's hypersurface swept-locus bound, including the full expected dimension in the smooth Fano range; not independently peer-reviewed or formally verified.

- [Strong partition properties and ultrafilters at singular cardinals](ramsey-strong-partition/): candidate answers to Dobrinen–Hathaway Questions 7.1 and 7.2 under AD + V = L(ℝ), with Fubini preservation and a varying-root Milliken counterexample to the unrestricted reduction-order wording. No claim for all equivalent countably closed forcings or the HOD conjecture.

- [Burger–Li–Sarnak spectrum from bounded Arthur parameters](burger-li-sarnak-atc/): conditional on OpenAI ATC XXII; seven-dimensional triality included in single-level spectral inclusion, with equality only for the original congruence tower closure.

- [Local Invariant Cycles from Semistable to Regular Models: Conditional Proofs of Wu's Conjectures](wu-local-invariant-cycles/): conditional candidate proof, corrected sign convention and two-sided kernel comparison.

- [An Adjoint Criterion and Three-Dimensional Cases of Ito's Torsion Weight–Monodromy Conjecture](ito-torsion-weight-monodromy/): conditional equivalences and partial three-dimensional results; general conjecture remains open in v1.

- [Integral Detection of Cycle Classes and Torsion Weight–Monodromy](ito-torsion-weight-monodromy/): version 2, general conditional candidate under ATC V and Chen; two field-coefficient rank identities and strengthened geometric arguments.

- [Restriction Mass on the Full Imaginary Axis and Young's Logarithmic Asymptotic](young-restriction-mass/): conditional individual-form theorem and proposed unconditional density-one results.

- [Large Partial Quotient Transfer and the Square-Root Endpoint in the Marmi–Moussa–Yoccoz Conjecture: A Variational Revision](mmy-variational-revision/): candidate square-root Hölder estimate under uniform parabolic-explosion input A0; analytic induction and external input not independently verified.

- [The Joint Discrepancy Spectrum of Primitive Representations of Degree Three](martin-walji-discrepancy-spectrum/): candidate full two-sided primitive spectrum; automorphic application conditional on ATC VIII.

- [Stable Lattices and the First Failure of Semisimple Reduction](stable-lattices/): two-copy stable-lattice criterion and Smith-form defect formula; arithmetic applications conditional on ATC.

- [Dewar–Kitson–Nixon sparsity conjecture](dkn-sparsity-rigidity/): AI-assisted candidate proofs through dimension five and arbitrary dimension for odd/noninteger p; small even p in dimension six and higher remain outside scope. Finite certificates are not general proof verification.

See the [complete-statement index](../solved-conjectures/) and [preliminary archive](../preliminary/).
