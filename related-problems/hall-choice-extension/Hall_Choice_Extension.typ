#set document(title:"A choice extension with no SVC witness", description:"On Eric J. Hall’s Question 3 in Permutation Models and SVC. Research draft for verification.")
#let ink = rgb("#152E45")
#let sea = rgb("#00675C")
#let soft = rgb("#4B6270")
#let linec = rgb("#AEC4C8")
#let sans = "Liberation Sans"
#set page(paper:"a4", margin:(x:25mm,top:24mm,bottom:24mm),
  header: [
    #set text(font:sans, size:8.5pt,fill:soft)
    SET THEORY   /   MODELS WITH ATOMS #h(1fr) RESEARCH DRAFT   ·   27 DEC 2026
    #v(1pt)
    #line(length:100%,stroke:.6pt+linec)
  ],footer:[
    #line(length:100%,stroke:.6pt+linec)
    #v(2pt)
    #set text(font:sans,size:8.5pt,fill:soft)
    A choice extension with no SVC witness #h(1fr) #context counter(page).display("1")
  ])
#set text(font:"Libertinus Serif",lang:"en",size:12.7pt,fill:rgb("#182A37"))
#set par(justify:true,leading:.81em,spacing:1.04em)
#show math.equation: set text(font:"New Computer Modern Math",size:1em)
#show math.equation.where(block:true): set block(above:.84em,below:.84em)
#show strong: set text(fill:ink)
#show link: set text(fill:sea)
#let hd(n,title) = {
 show heading: it=>it.body
 heading(level:1,bookmarked:true)[#text(font:sans,fill:sea,size:10pt,weight:"bold")[#n]]
 v(5pt)
 block(above:0pt,below:14pt)[#text(font:"Libertinus Serif",fill:ink,weight:"bold",size:21pt)[#title]]
}
#let sub(t) = block(above:11pt,below:6pt)[#text(font:sans,size:11pt,weight:"bold",fill:sea)[#t]]
#let panel(t)=block(width:100%,inset:(x:11pt,y:9pt),fill:rgb("#EEF5F5"),stroke:(left:2pt+sea),above:11pt,below:11pt)[#t]
#let svc = math.upright("SVC")
#let zfa = math.upright("ZFA")
#let zfac = math.upright("ZFAC")
#let ac = math.upright("AC")
#let oo = math.upright("Ord")
#let diff = math.op("△")
#let struc = math.frak("A")
#let syn = math.cal("T")
#let end = box(text(fill:sea)[□])
#let rn(n) = text(size:10pt,fill:sea)[\[#n\]]
#hd("01    /    Hall’s Question 3",[A choice extension with no SVC witness])

*Abstract.* We give a proposed negative answer to both parts of Question 3 in Eric J. Hall’s _Permutation Models and SVC_ #rn(1). In a universe with choice and a countably infinite set of atoms we construct a transitive inner class with all the same atoms and pure sets. For every proposed witness to Small Violations of Choice there is an infinite set on which all the corresponding functions have finite range. The construction uses a tree of equivalence classes modulo finite difference. It requires neither forcing nor a large cardinal.

Work in $zfa$ with a set of all atoms. Write $zfac$ for the addition of choice. A set is pure if no atom occurs in its transitive closure. In Hall’s terminology, a *choice extension* is an outer model of $zfac$ with the same atoms and pure part. The principle $svc$ asks for a set $S$ such that every nonempty set is a surjective image of $S times nu$ for some ordinal $nu$.

#panel[*Theorem.* Let $P$ be a universe of $zfac$ whose set $A$ of all atoms is countably infinite. There is a definable inner class $J$ of $P$, using an enumeration of $A$ as an external parameter, with the same atoms and pure sets, such that $J models zfa$ and, in $J$,
$ forall S quad exists E " infinite " quad forall nu in oo quad forall f:S times nu arrow.r E, $
$ f " has finite range." $
In fact $E$ can be taken amorphous. Thus $P$ is a choice extension of $J$ and no set forcing over $J$ can yield choice.]

The theorem is an inner model construction. Over ZFC one may interpret the ambient universe by the cumulative hierarchy over countably many disjoint tagged atoms. With a transitive set model as ambient universe all class constructions below are taken internally to it.

The finite range assertion will follow from a stronger fact about arbitrary relations. Once $S$ is fixed, almost all elements of a sufficiently high level have identical columns in each given relation on $S times nu$ and that level. The exceptional finite set may depend on the relation, but is uniform in the input.
#pagebreak()
#hd("02    /    Combinatorial data",[Independent subsets in every cone])

Fix in $P$ a bijection $a_0:omega arrow.r A$. All choices of pure combinatorial data are made in the constructible universe of the pure part $K$ of $P$. This makes the construction uniform through the ordinals. No assertion about preservation of constructible cardinals in $P$ is needed.

*Labels.* In $L$ put $kappa_alpha=max(aleph_0,|alpha|)$. The live labels at height $alpha$ form a set $I_alpha$. A label consists of a natural number and a sequence $s$ of length $alpha$ with $s(beta)<kappa_beta$ and only finitely many nonzero values. Identify $I_0$ with $omega$. Restriction preserves the first coordinate. In addition take a disjoint countably infinite set $D_alpha$ of terminal labels at step $alpha$. Terminal labels are never extended.

A cone at level $alpha$ consists of the extensions of a fixed label from a level $beta<alpha$. Include the whole level among the allowed regions at every height, including height zero. Each region has size $kappa_alpha$ in $L$. At successor height the last coordinate suffices. At a limit, after fixing the prefix we can put a single nonzero value at a later coordinate. If the fixed prefix already has cardinality $|alpha|$, the range of an available coordinate suffices. Otherwise the remaining positions alone suffice, with the countable case immediate.

#sub[Simultaneous independence]
For each $t in I_(alpha+1) union D_alpha$ choose $X_t^alpha subset.eq I_alpha$. Require that for every region $C$, every finite set $F$ of distinct such labels and every $epsilon:F arrow.r 2$, infinitely many $u in C$ satisfy
$ forall t in F quad (u in X_t^alpha <=> epsilon(t)=1). $
There are $kappa_alpha$ many requirements even with countably many repetitions. Well order them in that cardinal length, choosing an unused point of the required region at each step. Assign the specified bits there and fill unused entries with zero. Choose the constructibly least successful family at each level. This recursion works also at singular cardinals, since fewer than $kappa_alpha$ points have been used at any given step.

The assertion only concerns finite lists of old labels and existence of arbitrarily many distinct old points. It remains true in $P$. Distinct columns differ infinitely often. Modifying each of finitely many distinct columns at finitely many points leaves every pattern realized infinitely often in every region. #end
#pagebreak()
#hd("03    /    The structure",[Nodes, representatives and terminal classes])

Recursively define bijections $a_alpha:I_alpha arrow.r A_alpha$ in $P$, starting with $A_0=A$. Write $[x]_alpha$ for the family of all subsets of $A_alpha$ having finite symmetric difference with $x$. For $t in I_(alpha+1) union D_alpha$ put
$ x_t=a_(alpha)[X_t^alpha], quad c_t=[x_t]_alpha . $
For live labels set $a_(alpha+1)(t)=c_t$, with range $A_(alpha+1)$. Put $E_alpha={c_t:t in D_alpha}$. At a nonzero limit $lambda$ use the graph
$ a_(lambda)(t)={ (beta,a_(beta)(t ↾ beta)):beta<lambda } . $
The step index on $x_t,c_t$ is suppressed. The bijections exist by independence at successors and uniqueness of a label from its restrictions at limits. Let $pi_beta$ denote projection of live nodes to height $beta$ by taking prefixes.

#sub[The permitted relations]
For an ordinal $lambda$, the many-sorted structure $struc_lambda$ has the following sorts and relations, with equality on each sort.

+ Live nodes $A_alpha$ for $alpha<=lambda$, with the graphs of all lower projections.
+ Terminal classes $E_alpha$ for $alpha<lambda$. These have no projections.
+ For $alpha<lambda$, a sort $R_alpha$ consisting of all representatives in the classes of $A_(alpha+1) union E_alpha$. The relations specify the owner of $r in R_alpha$ and incidence $u in r$ for $u in A_alpha$.

Use sorted copies whenever necessary. Each representative has a unique owner at that step. The structure gives no enumeration of any sort. In particular no distinguished representatives, label maps or predicates for individual atoms are in the language. The full set-theoretic objects underlying these sorts will later be recovered by terms.

The structures cohere under restriction of the language. Formulas have pure, well-founded set codes, allow negation, set-sized disjunctions and one-variable existential quantifiers, and have only finitely many free variables at each subformula. Their truth at an assignment is defined in $P$ by recursion on a set. Formula codes have no constants for actual elements of a sort. We next give a back-and-forth argument for these formulas, in a fixed $struc_lambda$.
#pagebreak()
#hd("04    /    Finite tuples",[How to match a new path])

Close a finite tuple in three steps. Add the owners of the listed representatives. For every pair of listed representatives of the same owner add all nodes in their symmetric difference. Finally add the entire predecessor path of every recorded live node. The resulting record can meet infinitely many levels, but it has only finitely many paths, finitely many listed representatives, and finitely many points on each level.

A match is a sort-preserving bijection of the two records respecting tuple positions, equality, projection, ownership and incidence. For representatives of the same owner it must take the entire difference set onto the corresponding difference set. Extra finitely many entries before closing are allowed, so that previous decisions can be retained.

*Extension lemma, first part.* A match can be extended to include any given live node $u$ of height $beta$ on the left.

*Proof.* Follow the path to $u$. If the node is already recorded there is nothing to do. Otherwise let $gamma$ be the least height at which this path is absent from the record. Above that height it is absent as well. The ordinal $gamma$ cannot be a nonzero limit. Indeed, some one of the finitely many recorded paths would then have to agree cofinally below $gamma$, reach $gamma$, and have the same node there by the limit definition.

At height zero choose a new point in the whole root sort. At a successor split choose a new point in the cone over the image of the last shared predecessor. In either case avoid the finitely many recorded points on the level. Impose all required incidences with already listed representatives on this level. For a fixed owner these requirements agree at a new point because all differences were recorded. For the different owners the independence of Section 2, unaffected by finite changes, gives infinitely many choices.

Continue through the finitely many higher levels up to $beta$ on which some listed representative has to be tested. At each, work in the cone over the last point chosen. Extend to height $beta$ if necessary. Fill all intervening levels by the projections of the final point. No later point can meet an old path again. Only finitely many choices have been prescribed, so the finite support requirement is respected even at a limit. This constructs the required extension. #end
#pagebreak()
#hd("05    /    Back and forth",[Representatives and finite differences])

*Extension lemma, second part.* A match extends to include a new terminal class or representative. Every extension step works in either direction.

*Proof.* For a fresh terminal class choose any unrecorded terminal class of the same sort. No recorded representative has this new owner. No projection or incidence can involve it as a live node.

For a representative $r in R_alpha$, first match its owner by the preceding step or Section 4. If no representative of this owner has yet been listed, take any member of the matched class. Change it on the finitely many recorded nodes of height $alpha$ to produce the prescribed incidences. It remains in the class.

Otherwise let $r_0$ be one of the earlier representatives of this owner. Add the finitely many nodes of $r diff r_0$ using Section 4, respecting all previous incidences. On the right, change the match of $r_0$ exactly on the images of these nodes. For every other listed representative $r_1$ of the same owner we have
$ r diff r_1=(r diff r_0) diff (r_0 diff r_1) . $
This gives precisely all required differences and incidences, including the case of equality. All additions were symmetric between the two sides. #end

#sub[Indiscernibility]
*Lemma 1.* Matched tuples have the same truth value for every formula of Section 3.

*Proof.* Induct on the well-founded formula code, simultaneously for all matches. Atomic formulas are preserved by definition. Negation and disjunction follow immediately. For an existential quantifier extend the match to a witness and apply the induction hypothesis. The reverse implication uses the extension in the other direction. #end

In particular, fix a tuple and an ordinal $delta<lambda$. Any two members of $E_delta$ outside its record may be substituted for each other as one further argument. The record is fixed pointwise, and the new terminal entries have no other relations to the record. This assertion applies to arbitrarily large pure formula codes. It does not presume that a single permutation of the atoms acts on the entire tower in the indicated way. The extension argument only matches the entries demanded by a formula, one witness at a time.
#pagebreak()
#hd("06    /    Syntax and valuation",[A transitive class of term values])

All syntax below belongs to $K$. A context is a finite list of sorts. A term has a context, and evaluation assigns one actual element to each of its variables in $P$. Every term and all its guards use the language of some $struc_lambda$. Enlarging $lambda$ has no effect on evaluation.

An atom term selects a variable of sort $A_0$. A set term $t$ with context $u$ has a pure set $I$ of clauses. A clause $j in I$ specifies a finite additional context $v_j$, a formula $phi_(j)(u,v_j)$ of Section 3 and an earlier term $t_(j)(u,v_j)$. Its semantics, with bars denoting assignments, is
$ t(overline(u))= { t_(j)(overline(u),overline(v)) : j in I, quad overline(v) " of type " v_j, quad struc_lambda models phi_(j)(overline(u),overline(v)) } . $
Here and below a context may be empty. Renaming, repeating or ignoring finitely many variables is implemented by substitution in the entire code, with bound variables renamed. Use well-founded nested codes that include the subterm codes, their types and their guards. Evaluation is a set recursion in $P$. The empty set has a term with no clauses. Every pure set has a closed term by rank recursion using one unconditional clause per member.

#sub[What the terms can name]
For each sort there is a one-variable term returning its underlying object. Start with the atom term. For a representative use one additional live variable and the incidence guard, returning that live object. For a successor node or terminal class range over its representatives with the ownership guard. At a limit take one clause per lower height and return the ordered pair of that height and the corresponding live object using the projection guard. Pairs are formed by unconditional finite set terms. This recursion goes from live level $alpha$ to its representatives, then to the next level and the terminals. It gives a closed term for $E_delta$ by letting one variable range over that sort.

Let $J$ be the class of all term values. It is definable in $P$ from $a_0$ since every individual construction has a set bound. It is transitive by the clause semantics and contains the entire pure part, $A$ and all atoms. The only parameters supplied from the structure in any one presentation are its finitely many input values.
#pagebreak()
#hd("07    /    Translation",[Why formulas about terms respect a match])

*Lemma 2.* Given terms in a common finite context and a bounded formula in the language of membership with the predicate for atoms, there is a pure formula of Section 3 in that context which tests the bounded formula on their actual values.

*Proof.* First translate equality. Two atom terms are compared by equality in the root sort. An atom is unequal to a set. For two set terms $t,w$, write the clauses of $w$ as $(z_k,psi_k,w_k)$, $k in H$, suppressing the common free variables. The assertion that every member of $t$ has an equal member of $w$ translates as
$ ⋀_(j in I) forall v_j (phi_j arrow.r ⋁_(k in H) exists z_k (psi_k and "Eq"(t_j,w_k))) . $
Quantifiers over contexts mean finite strings of individual quantifiers. Use the conjunction of this assertion and its reverse. The two terms in each recursive comparison are children of the original terms. Thus the definition is well founded. It compares actual values even when the two codes have quite different origins.

Membership in an atom is false. Membership of $t$ in a set term $w$ is the disjunction over $k$ of $exists z_k (psi_k and "Eq"(t,w_k))$. The atom predicate is determined by term type. Boolean operations are immediate. For a bounded existential quantifier over a set term expand over its clauses, conjoining the guard and translating the shorter formula with the corresponding child term as witness. For an atom the bounded existential is false. The translation builds a pure set code and never adds an actual value as a constant. #end

#sub[Basic closure]
The class $J$ is closed under pairing, since two terms can be placed in a common finite context. For union, concatenate each clause of the outer term with each clause of its child, conjoining the guards and using the combined extra variables. Atom children contribute nothing. To separate by a bounded formula, append the test from Lemma 2 to each child’s guard. These constructions also permit all necessary finite tuple operations.

In particular, a membership test involving a relation in $J$ and a tuple of term values is preserved by the matches of Lemma 1. This conclusion requires no definition of the whole class $J$ inside the sorted structure.
#pagebreak()
#hd("08    /    Reflection",[Verification of the axioms of ZFA])

The previous closure statements concern bounded formulas. We now verify full Separation and Replacement. This step takes place in $P$ and uses only ordinary reflection for a definable increasing family of sets. No class satisfaction predicate is needed.

Choose the nested syntax of Section 6 so that a child term has smaller pure code rank than its parent. Say that a bound $lambda$ suffices for a code when all sorts and relations occurring anywhere in the code are available in $struc_lambda$. For each ordinal $beta$, let $T_beta$ consist of all values of terms of pure code rank below $beta$ with some sufficient bound $lambda<beta$, evaluated on all assignments of their finite contexts.

*Lemma 3.* The sets $T_beta$ are transitive members of $J$. They increase, are continuous at limits and have union $J$.

*Proof.* The codes being used form a pure set by separation in $K$, with the bound test entirely syntactic. A single closed term has one unconditional clause for each such code. Its extra variables are the entire context of that code, and the clause returns the term itself. This is a legitimate term over $struc_beta$. Its value is $T_beta$. Every member of a value is a value of a child with the same available bound. This gives transitivity. Continuity follows from the two strict bounds, and every term eventually occurs. #end

Fix a finite list of formulas closed under subformulas. Begin at a stage containing the parameters of interest. In $P$, for each existential subformula and each tuple in the current stage for which it holds in $J$, take the least stage containing a witness. This is definable by relativizing each of the finitely many fixed formulas to $J$. Go to a strictly later stage beyond these bounds, and iterate for $omega$ steps. By continuity and the witness test, the stage at the supremum is correct for the list.

Relativize to this stage and use bounded separation. For Replacement, separate the outputs inside the correct stage, since a witness for each input lies there. The same bound gives Collection. For the power set of $a$, bound the stages of all subsets of $a$ in $J$ using the power set in $P$, then separate in that stage. Extensionality for sets and Foundation follow from transitivity. Infinity holds in the pure part. Together with Section 7 and the set $A$ of atoms this proves $J models zfa$. #end
#pagebreak()
#hd("09    /    The obstruction",[One exceptional set for every input])

*Lemma 4.* Fix a set $S in J$. There is an ordinal $delta_0$ such that for all $delta>=delta_0$, all ordinals $nu$ and every relation $R in J$ contained in $(S times nu) times E_delta$, there is a finite $F subset.eq E_delta$ for which
$ ((s,i),e) in R quad <=> quad ((s,i),e') in R $
whenever $s in S$, $i<nu$ and $e,e' in E_delta without F$.

*Proof.* Choose a term and assignment for $S$ and a sufficient bound $delta_0$. Every $s in S$ is the value of a child term with further arguments from that same bounded language. No uniform choice of presentations of the members is needed.

Fix $delta>=delta_0$ and a presentation of $R$. Close the finite tuple of actual arguments of $R$ as in Section 4. Let $F$ be the recorded terminal entries of sort $E_delta$, including the owners of any displayed representatives at this step that have terminal owners. It is finite. In particular $F in J$ by finite set formation.

For any one $s$ take a presentation as above. Adding all its arguments to the record introduces no terminal of sort $E_delta$. Every representative used there belongs to a strictly earlier step. Differences create only live nodes and projections also stay live. Moreover $i$ has a pure closed term. In a large enough common structure, the identity match on the combined record extends by matching $e$ with $e'$ whenever both are outside $F$. Translate the displayed membership test by Lemma 2 using the one-variable terminal term from Section 6. Lemma 1 proves the equivalence. The same $F$ works for all $s,i$. #end

#sub[Consequences inside the model]
Every $E_delta$ is infinite because in $P$ it has infinitely many elements and all its finite tuples are in $J$. Every subset of $E_delta$ in $J$ is finite or cofinite, by Lemmas 1 and 2 with just that subset’s arguments fixed. Thus $E_delta$ is amorphous in $J$.

Apply Lemma 4 to a function graph. Any value outside $F$ could be replaced by a distinct one, contradicting uniqueness. The range is therefore contained in $F$. For every proposed $S$ there is an infinite target defeating all ordinals simultaneously. This proves $J models not svc$. #end
#pagebreak()
#hd("10    /    The choice extension",[Why set forcing cannot give the outer model])

Since $K$ is the whole pure part of both models, each pure set has in $J$ a pure well-order from $K$. The model $J$ has the same ordinals and the same set of atoms as $P$. Consequently $P$ is a choice extension in the precise sense of Hall #rn(1), Section 2. The enumeration $a_0$ used to define the construction in $P$ is unavailable in $J$. Indeed it would yield choice by coding the hierarchy over the atoms by pure sets. Also $E_0$ has an external enumeration but is amorphous in $J$.

Suppose a set forcing $Q$ over $J$ gave a model of choice. For each nonempty old set $x$, take an ordinal $eta$ and a name for a surjection from $eta$ onto $x$, with a condition forcing this assertion. Such witnesses exist by the truth lemma. This is done for one $x$ at a time and uses no choice of a family of names in $J$. In $J$, send $(q,i)$ to $y in x$ whenever $q$ below that condition decides the value at $i$ to be $y$. This partial function on $Q times eta$ is onto since every old $y$ occurs and a condition can decide its occurrence at a particular ordinal. Fill undefined entries with one fixed member of $x$. Thus $Q$ witnesses $svc$, contrary to Section 9.

This proves the claimed obstruction to both parts of Question 3. Hall’s Theorem 1 further implies that $J$ is not a permutation submodel of $P$ in his sense. Larson and Shelah #rn(2) gave a model admitting no choice extension preserving the pure part. The present construction starts with such an extension available. The use of independent columns in cones and classes modulo finite change is indebted to Hayut and Shani #rn(3). Here atoms supply the root sort and terminal classes give the uniform obstruction.

#sub[References]
#rn(1) E. J. Hall. #link("https://h.web.umkc.edu/halle/PapersForEveryone/PermSVC.pdf")[Permutation Models and SVC]. _Notre Dame Journal of Formal Logic_ *48* (2007), 229–235. Theorems 1–2 and Question 3. #link("https://doi.org/10.1305/ndjfl/1179323265")[DOI].

#rn(2) P. B. Larson and S. Shelah. #link("https://shelah.logic.at/papers/1105/")[A model of ZFA + PAC with no outer model of ZFAC with the same pure part]. _Archive for Mathematical Logic_ *57* (2018), 853–859.

#rn(3) Y. Hayut and A. Shani. #link("https://arxiv.org/abs/2407.02033")[Intermediate models with deep failure of choice]. arXiv:2407.02033 (2024), especially Definitions 4.1–4.2 and Section 8.
