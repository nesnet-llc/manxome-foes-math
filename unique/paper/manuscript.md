# Exponential limits on certified readouts for unique strict 3-SAT

**Chris Christensen**    ·    AI-assisted research manuscript    ·    [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

**Abstract.** A matrix evaluated on selected bits of a Boolean formula can propose a word whenever it has a nonzero kernel vector. We study certificates that justify this test by deriving matrix equations on low-degree signals. We construct linear-size strict 3-CNFs with a single satisfying assignment on which every such certificate of sufficiently small linear degree leaves exponentially many words possible. One argument works over every field, even with local information exchanged through auxiliary commutative rings. For separating eigenvalue lists we exclude every finite signal dimension. The construction makes the solution easy to guess.

## 1   Statement

Write *n* for the number of selected bits, *N* for the total number of variables and *m* for the number of clauses. A strict clause excludes one pattern on three **distinct** variables. Write *z(w)* for the selected word in an assignment *w*. A matrix B(z) with finite column set I accepts z if B(z)v = 0 for some v ≠ 0. Its entries can be arbitrary functions of z. The row family can even be infinite.

**Theorem 1.** For every positive integer k put n = 2<super>128</super>k. There are a strict 3-CNF Φ and n distinct selected positions with

> n ≤ N,      N + m ≤ 2<super>52</super>n,      Models(Φ) = {0}.     (1)

For any field K and d ≤ k, suppose the functions F<sub>i</sub>(w) over K have degree at most d, the column F(0) is nonzero, and the rules of §2 derive every row of B(z(w))F(w) = 0 through degree d. Then

> |{z ∈ {0,1}<super>n</super>  with  ker B(z) ≠ {0}}| > 2<super>n/2</super>.     (2)

**Stronger conclusion.** If the equations say that fixed matrices act on F by an injective list of eigenvalues encoding z, then no such certificate exists for any finite number of entries. At degree N a one-entry signal with per-bit equations selects precisely the model word.

**Scope.** The order of choices is essential. The same instance works for every coefficient field, matrix and proof. The claim concerns certification in a specified calculus. It gives no running-time bound for general SAT solvers and no conclusion about P versus NP.

*Prepared for independent review · Formalized in Lean 4 · 13 December 2026*

~ Main statement  §  PlatosKey.Unique.unique_readouts
---
# 2   Which equations count as certified?

For the set V of N physical variables, write W = {0,1}<super>V</super>. A function reads a set T if two inputs agreeing there give equal outputs. For any commutative ring R with identity, let L<sub>d</sub> be the sums of functions W → R each reading at most d positions, including the empty sum. The supports of distinct summands may be unrelated.

This is Boolean degree at most d. A local table is a linear combination of products of literals x and 1 − x, one product per table entry. A multilinear monomial of degree at most d reads at most d positions. Products and equality are taken pointwise on the cube throughout.

## Derivation under a pattern

A block forbids the assignments matching a specified partial pattern. Initially the forbidden blocks are the clause failures. A context c pins some bits to specified values. The empty context pins none. Each line denotes f = 0 under c. The five rules below specify the entire inner proof.

**Seed.** Choose a known forbidden block b and a table f on at most d bits. On assignments matching c, nonzero f must imply a match to b. This includes failure indicators at d ≥ 3. If d ≥ 1 it also permits the equation for a pinned bit, since its violation is impossible under c and one may cite any input block.

**Addition and product.** Add two derived functions in one ring. Multiply a derived f by any g in L<sub>d</sub> provided fg belongs to L<sub>d</sub>. Actual degree after Boolean reduction and cancellation governs the product. There is no bound on the number of summands.

**Change of ring.** If derived f and proposed g both read a common set of at most d bits and f = 0 implies g = 0 on every assignment, derive g. The rings may differ. Also allow composing any derived function with a zero-preserving additive map, without a locality restriction on that function.

## Learning, exchange and reuse

Derive a nonzero constant under c to export c as a new forbidden block. Use any finite sequence of such additions. Every exported block has width at most d, even when many earlier blocks are reused. Inputs are exempt from this width check. A certified equation ends with an empty-context derivation. Each row may have its own sequence. The number of steps and reuses is unrestricted.

These rules are sound on models. Induct on the inner proof at a model matching the pins. A seed must vanish by validity of its cited block. The remaining rules preserve zero. A nonzero constant therefore rules out that pattern, justifying the next learning step.

~ Formal rules  §  Reuse.Derive, Reuse.Run, Unique.Short, Unique.Proves
---
# 3   Two graphs on one set of variables

Let P be a set of n positions. A graph D sends each position to a set of at most six neighbours on the right. Write N<sub>D</sub>(S) for the union of the neighbour sets of S. Say D expands through t if |N<sub>D</sub>(S)| ≥ 4|S| whenever |S| ≤ t. For a right vertex h, R<sub>D</sub>(h) denotes its incident positions.

We need graphs A and G with the following parameters. The bounds already account for splitting crowded right vertices. Section 4 proves their simultaneous availability by two applications of a finite counting lemma.

|Graph|Right side|Expansion and right degree|
|---|---|---|
|A, checks Q|q ≤ 2<super>126</super>k|Through 2<super>89</super>k, degree ≤ 48|
|G, holes H|h ≤ 2<super>89</super>k|Through 36k, degree ≤ 6 · 2<super>40</super>|

## The binary code

Let C contain the words z for which every check of A sees an even number of ones. Syndromes add under bitwise XOR. Any nonempty syndrome fibre injects into C by translation by one member of that fibre. There are at most 2<super>q</super> possible syndromes, including zero. Thus C is a binary linear code and

> |C| ≥ 2<super>n−q</super> ≥ 2<super>3n/4</super>.     (3)

If S is the support of a codeword, every neighbour of S has at least two incidences from S. Hence 2|N<sub>A</sub>(S)| ≤ 6|S|. Expansion would give 8|S| ≤ 6|S| for |S| ≤ h. Only the empty set qualifies.

<!-- graph -->

For G, require every active position i to occupy at least one hole of G(i). No hole may be occupied by two different positions. Choosing one occupied hole per active position gives an injection into H. Combining the two constraints forces z = 0. The second use of G, in §§7–9, will explain why deriving this fact at low degree is difficult.

~ The two support bounds  §  code_size, distance, Net.only
---
# 4   Existence by finite counting

**Lemma 2.** Suppose m and R are positive integers, |P| = Rm and 2<super>33</super>Rt ≤ m. There is a graph on P with at most 2m right vertices, left degree at most six, right degree at most 6R and expansion through t.

**Proof.** Put a label from m possible right vertices in each of six ordered slots of each row. Repetition is allowed. Take the set of labels in each row as its neighbours. There are M = (m<super>6</super>)<super>Rm</super> slot assignments. Write b(a,s) for the binomial coefficient. For 1 ≤ s ≤ t the hypothesis gives 4s ≤ m. Any violation at size s is contained in the event that some s rows use only a specified set of 4s labels, allowing the set to be padded. For fixed sets, restrict the slot function to the chosen rows and their complement. This injects it into two independent tables with alphabets of sizes 4s and m. The union over the two sets has cardinality at most

> b(Rm,s) b(m,4s) (4s)<super>6s</super> m<super>6(Rm−s)</super>.     (4)

For completeness, b(a,s)s<super>s</super> ≤ (16a)<super>s</super>. Indeed s<super>s</super> ≤ 16<super>s</super>s! by induction. For s ≥ 2 put u = ⌊s/2⌋. Bound the first u factors by 4u and the others by 4(u+1). The induction bound gives 4<super>s</super>16<super>u</super>u!(u+1)<super>s−u</super> ≤ 16<super>s</super>s!, since 2u ≤ s. The initial cases are immediate. Multiply by b(a,s) and bound the falling factorial by a<super>s</super>.

Using the estimate twice and weakening (4s)<super>4s</super> to s<super>4s</super> in the denominator, the ratio of (4) to M is at most

> (16<super>5</super> · 4<super>6</super> · R s / m)<super>s</super> ≤ 2<super>−s</super>.

Here 2 · 16<super>5</super> · 4<super>6</super> = 2<super>33</super>. Summing the finite geometric series gives a strict bound below one, including the case t = 0. Lean clears denominators and counts finite sets throughout.

## Bounding congestion

Replace a right vertex of degree a by ⌊a/(6R)⌋ + 1 bins. Number its incidences from zero and send incidence j to bin ⌊j/(6R)⌋. Each bin receives at most 6R incidences. Total incidence is at most 6Rm, so there are at most 2m bins. The projection to original labels maps every new neighbourhood onto its old one. Expansion survives.

For A use (m,R,t) = (2<super>125</super>k, 8, 2<super>89</super>k). For G use (2<super>88</super>k, 2<super>40</super>, 36k). Both products Rm equal n and both satisfy the hypothesis. This proves the claims in §3.

~ Finite sampling and splitting  §  tail, geometric, sample_exists, split_graph, obtain_graph
---
# 5   Compiling the unique assignment

Use one bit z<sub>i</sub> per position. For each incidence h ∈ G(i) introduce a bit u<sub>ih</sub>. A true bit records occupation of that hole. For every subset S of G(i), including the empty set, introduce an output a<sub>i,S</sub>. For every check j and every subset T of R<sub>A</sub>(j), introduce a parity bit p<sub>j,T</sub>. Impose the following tests.

**Local gates.** Empty outputs are false. Choose one predecessor element h ∈ S and one i ∈ T for each nonempty set, fixed once for the formula. Using smaller subsets, require

> a<sub>i,S</sub> = u<sub>ih</sub> OR a<sub>i,S∖{h}</sub>,       p<sub>j,T</sub> = z<sub>i</sub> XOR p<sub>j,T∖{i}</sub>.     (5)

In (5) the indices on the two sides range independently. Strong induction on subsets gives the intended OR and parity. Conversely these values satisfy every gate. The complete subset tables simplify indexing at a large constant cost.

**Ends and collisions.** Set a<sub>i,G(i)</sub> = z<sub>i</sub> and set the full parity at j to zero. At each hole, for every ordered pair of incident positions, require that simultaneous occupation implies equal positions. There is no functionality constraint on a single position. The argument of §3 forces every shared bit to zero. The OR equalities then force all incidence bits to zero. Every gate value is determined and zero, which also satisfies every test.

## From predicates to strict clauses

Each predicate depends on at most three distinct variables. Extend that set to three using existing positions, possible since N ≥ n ≥ 3. Exclude each of the at most eight failing triples by one signed clause. Truth of the predicate is equivalent to truth of this bank of clauses for every assignment. Union preserves the equivalence and the upper bound on size. No extra padding variables are created.

Writing L = 6 · 2<super>40</super>, the physical and clause counts obey

> N ≤ n + 6n + 2<super>6</super>n + 2<super>48</super>q,

> m ≤ 8[(2<super>6</super>+1)n + (2<super>48</super>+1)q + hL<super>2</super>].     (6)

Substitute q ≤ n/4 and h ≤ n/2<super>39</super> to obtain (1). The selected bits belong to a separate summand of the variable type, so their map is injective. In Lean a clause stores its three-element set and a total pattern. Only the pattern restricted to that set affects clause failure.

~ Strict compiler  §  tiny, gates, Net.compile, Net.plant, Net.only, Net.size
---
# 6   A twelve-variable example

Consider two positions 0 and 1, a single parity check touching both, and a single hole incident to both. This example illustrates the Boolean construction. Its graph fails the expansion hypothesis already on one position. No asymptotic conclusion uses it.

Let the incidence bits be e<sub>0</sub> and e<sub>1</sub>. Each row has an empty OR a<sub>i</sub> and a singleton OR b<sub>i</sub>. Name the parity outputs p, q, r, s in the order ∅, {0}, {1}, {0,1}. The shared positions, two edges, four OR bits and four parity bits give twelve variables.

> a<sub>i</sub> = 0,      b<sub>i</sub> = e<sub>i</sub> OR a<sub>i</sub>,      b<sub>i</sub> = z<sub>i</sub>.

> p = 0,    q = z<sub>0</sub> XOR p,    r = z<sub>1</sub> XOR p,    s = z<sub>0</sub> XOR r,    s = 0.

The collision rule excludes e<sub>0</sub> = e<sub>1</sub> = 1. The parity check forces z<sub>0</sub> = z<sub>1</sub>. If both are true the hole must serve both rows, which is impossible. The zero word extends uniquely. For example, the gate for s excludes the triple (s,z<sub>0</sub>,r) = (1,0,0) by the strict clause (¬s ∨ z<sub>0</sub> ∨ r). A unary test such as p = 0 excludes four triples using two padding positions.

## A label is a proof device

Label the single hole by x ∈ {0,1}. Given a codeword z, set e<sub>i</sub> to one exactly when z<sub>i</sub> = 1 and x = i. Evaluate all gates. The full OR equalities are the only tests that can now fail.

|Word|Hole label|Edges and failing test|
|---|---|---|
|00|0 or 1|00, all tests pass|
|11|0|10, row 1 lacks a hole|
|11|1|01, row 0 lacks a hole|

The label is absent from the physical variables. The first line represents one model. The last two lines illustrate how covering an individual row repairs its own test.

The companion Python check pads with the first unused positions in a fixed ordering and removes duplicate clauses. Its 46 strict clauses agree with the gates and with the intended subset functions on all 4,096 assignments. Only the all-zero assignment passes.

~ Reproduce  §  python unique/example.py     ·     python unique/example.py --dimacs
---
# 7   Local coverage and private holes

For the rest of the proof put r = 18k, so G expands through 2r. Let X be the product of one copy of P for each hole of G. For x ∈ X say x **covers** S ⊆ P if every i ∈ S has some h ∈ G(i) with x(h) = i. There is no requirement on x(h) at unused holes.

For a Boolean word z define a physical assignment E(z,x) by retaining z, setting

> u<sub>ih</sub> = z<sub>i</sub> · 1[x(h) = i],     (7)

and evaluating the full subset tables. E(0,x) = 0 for every x. For fixed z each output reads at most six labels. For fixed x each output reads at most 48 shared bits. The first bound comes from the G rows, the second from the right degrees of A. Both count the auxiliary wires.

For z ∈ C every input clause is true at E(z,x) whenever x covers an associated set of at most one row. The empty set works for gates, parity ends and collisions. Covering i enforces its OR end even when z<sub>i</sub> is true. Padding preserves the assertion for every compiled clause.

## Closing a set of observations

Call S closed relative to T ⊆ H if every neighbour private to a row of S, meaning incident to exactly one row in S, lies in T. For |S| ≤ 2r, counting incidences as in §3 gives

> 8|S| ≤ 2|N<sub>G</sub>(S)| ≤ 6|S| + |T|.     (8)

For |T| ≤ r, there is a greatest closed set S<sub>T</sub> of size at most r. The union of two candidates is closed and initially has size at most 2r. By (8) its size is at most |T|/2. Maximal cardinality therefore yields a greatest element. In particular S<sub>∅</sub> = ∅.

**Lemma 3.** For each U of at most r rows there is a map σ on X fixing T, each output depending only on the input at the same coordinate, which sends covers of S<sub>T</sub> to covers of U and preserves covers of U.

**Proof.** If U is closed take the identity. Otherwise peel off a row i with a private h outside T. Apply the inductive map for U ∖ {i}, then set x(h) to i. No remaining row uses h. Both coverage assertions and both coordinate conditions follow. This proves the lemma without assuming that all rows can be covered at once.

~ Coverage and restriction  §  Net.inLabels, Net.inShared, boundary, closure, peel
---
# 8   Projection after cancellation

Fix a commutative ring R. In this section A denotes a family of subsets of H. Let L(A) be the sums of R-valued functions on X each reading a member of A. Write W(A) for sums of functions g ∈ L(A) each vanishing on all covers of **some** set of at most r rows. The row set may vary with the summand. A single g may itself have many local terms. Write L<sub>b</sub> and W<sub>b</sub> for the family of scopes of size at most b. The row budget r stays fixed.

**Lemma 4 (projection).** For every family A one has

> W<sub>r</sub> ∩ L(A) ⊆ W(A).     (9)

**Proof.** Suppose f belongs to the left side. Start with B equal to A enlarged by every scope of size at most r. Then f ∈ W(B). We remove any T ∈ B ∖ A while preserving this membership for the smaller family. Finiteness will give the result.

For each summand g in a representation of f in W(B), choose the map σ from Lemma 3 for its row set U and the same T. Split g as

> g = (g − g ∘ σ) + g ∘ σ.

The difference belongs to L(B ∖ {T}). Indeed in a local expansion of g all terms on T cancel because σ fixes T. Every other term retains its old scope since substitution acts coordinate by coordinate. The difference still vanishes on covers of U, by the preservation assertion of Lemma 3.

Sum the differences to get u ∈ W(B ∖ {T}). All remaining terms together give v = f − u. Each vanishes on covers of the same S<sub>T</sub>, though their maps σ may differ. Since f ∈ L(A), the whole v belongs to L(B ∖ {T}). Thus v is itself an admissible single summand for the smaller family. This completes the deletion step. No closure under subsets of A is needed.

## Local consequences

If f ∈ W<sub>r</sub> reads only T with |T| ≤ r, project to the subsets of T. For each resulting summand g, the map for its row set fixes g, so g vanishes on covers of S<sub>T</sub>. The same holds for f. Taking T empty shows that W<sub>r</sub> contains no nonzero constant, since X is nonempty and the empty row set is covered by every x. The argument never divides by a ring element.

~ Removing an unwanted scope  §  Space.pull, separate, project, Error.localize, Error.constant
---
# 9   The invariant under deductions

Fix z ∈ C. A forbidden block b is **valid** if some set of at most r rows certifies it, meaning that whenever x covers those rows, E(z,x) avoids b. Section 7 gives validity for all inputs. For a context c of width at most d and a line f define

> f<sub>c</sub>(x) = 1[c matches E(z,x)] · f(E(z,x)).     (10)

We use the subscript only for this guarded substitution. Each physical position reads at most six labels. A table on d physical positions therefore reads at most 6d labels. Substitution preserves sums, so a line of degree d pulls back to L<sub>6d</sub>. With its guard the bound becomes L<sub>12d</sub>.

**Lemma 5.** Suppose 18d ≤ r. If every known block is valid, each inner derivation under c satisfies f<sub>c</sub> ∈ W<sub>12d</sub> over the ring of the line.

**Proof by induction on the rules.** A guarded seed is local on at most 12d labels and vanishes whenever the rows for its cited block are covered. Addition concatenates sums. A zero-preserving additive map sends each local expansion to the sum of the transformed pieces, preserves vanishing and commutes with a guard taking values zero or one in the respective rings.

For a product fg, multiply each vanishing summand of f<sub>c</sub> by the pullback of g. Products of local terms read the union of their scopes. This gives W<sub>18d</sub> ⊆ W<sub>r</sub>. The result is exactly (fg)<sub>c</sub> and belongs to L<sub>12d</sub> since the physical product is low by hypothesis. Project using (9) to recover W<sub>12d</sub> before any further multiplication.

For a local implication from f to g both guarded lines read a common set T of at most 12d labels. The local consequence of Lemma 4 gives vanishing of f<sub>c</sub> on covers of S<sub>T</sub>. When the guard holds, apply the implication. When it fails, g<sub>c</sub> is zero anyway. Hence g<sub>c</sub> is a single admissible summand over its new ring.

**Learning.** A derived nonzero constant under c becomes a function supported exactly on the context matches. It reads at most 6d labels. Localization therefore proves validity of the new forbidden block c. Induction on the learning sequence proves validity at every stage. In the empty context the guard is one. Thus every certified equation pulls back into W<sub>r</sub>, with no dependence on the number of stages.

**Local exchange in practice.** Within a common table of d bits, a forbidden pattern supplies its indicator in any desired ring. For a finite list of exclusions, partition the forbidden tuples by the first exclusion that covers them. Seed the requested table on each part and add. A local derived equation can first be turned into the indicator of its nonzero tuples by the change rule.

~ Rings, pins and reuse  §  scope, low_guard, invariant, valid, certified
---
# 10   One linear functional for every word

Fix the final field K. For K-valued functions on X, W<sub>r</sub> is a linear subspace. It contains zero and is closed under scalar multiplication and addition. Lemma 4 excludes the constant one. By linear separation there exists a K-linear functional μ on the space of **all** functions X → K with

> μ(1) ≠ 0,              μ(g) = 0 for all g ∈ W<sub>r</sub>.     (11)

For example, append the constant function 1 to a basis of W<sub>r</sub>, then extend to a basis of the full space. Set μ to one on that extra vector and zero on the rest. No positivity or probability measure is required. Most importantly W<sub>r</sub> was defined from G and r alone once K was fixed.

## Turning a proof into a kernel vector

For all Boolean words z, define a column v(z) indexed by I via

> v<sub>i</sub>(z) = μ(x ↦ F<sub>i</sub>(E(z,x))).     (12)

At z = 0, equation (7) gives E(0,x) = 0, including all gate outputs. Thus v(0) = μ(1)F(0) ≠ 0. Fix an index a for which v<sub>a</sub>(0) ≠ 0.

Whenever z ∈ C, any row j of the certified equation pulls back into W<sub>r</sub> by Lemma 5. For every x, the selected word of E(z,x) equals z. Consequently each B<sub>ji</sub>(z) factors out of μ. By linearity,

> 0 = μ(x ↦ ∑<sub>i</sub> B<sub>ji</sub>(z) F<sub>i</sub>(E(z,x))) = ∑<sub>i</sub> B<sub>ji</sub>(z) v<sub>i</sub>(z).     (13)

The same v(z) works for all rows. This holds even when separate proofs exchange different blocks and use different intermediate rings. Among the matrix indices only the column set must be finite. No low-degree bound is placed on B by itself. What matters is certification of the resulting functions of w on the entire physical cube.

## Why the column cannot be concentrated at zero

For fixed x, each physical bit reads at most 48 shared bits. Every entry in (12) is a linear combination of these substituted signals, using the coefficients μ(1<sub>{x}</sub>) of the point indicators on X. These coefficients are independent of z. Hence v<sub>a</sub> has degree at most 48d **on the entire binary cube**. Choosing a different functional for each z would have lost this degree bound.

~ From certified equations to a common kernel  §  functional, integrate, kernels
---
# 11   Counting accepted words

**Lemma 6.** Suppose C is a binary linear code on n positions. If u is a function on the cube over any field, u(0) ≠ 0 and u has degree at most D ≤ n, then

> |C| ≤ b(n,D) 2<super>D</super> · |{z ∈ C  with  u(z) ≠ 0}|.     (14)

**Proof.** All translates z ↦ u(y XOR z) for y ∈ C have degree at most D. A local function on fewer than D positions is a table on a padded set of exactly D positions. For each such set use its 2<super>D</super> pattern indicators. These span every table on the set, so the dimension of the translation span is at most b(n,D) 2<super>D</super>.

Choose a basis from the translates. For every z ∈ C, translation by z gives value u(0) at z. If all basis functions vanished there so would every translate. Thus the supports of the basis functions cover C. Each has the same support size on C as u, since translation permutes C. The union bound proves (14). This is the transitive permutation module support inequality [3] with an explicit degree estimate.

## The exponent

Apply (14) to u = v<sub>a</sub> from §10 with D = 64k. This pads 48d to one uniform degree. Write A for the number of accepted Boolean words, counting the entire cube. By (13), every codeword where u is nonzero contributes to A. Equations (3) and (14) imply

> 2<super>n</super> ≤ 2<super>q</super> b(n,D) 2<super>D</super> A.     (15)

By the factorial bound in §4 and n = 2<super>122</super>D,

> b(n,D) 2<super>D</super> ≤ (32n / D)<super>D</super> = 2<super>127D</super>.

Since q ≤ n/4 and 127D = 8128k < n/4, assuming A ≤ 2<super>n/2</super> in (15) would give 2<super>n</super> < 2<super>n</super>. This proves (2). The proof counts distinct words even when several rows encode related information. Only one of those words can extend to a model.

All inequalities in this calculation use integers in Lean. The very large scale factor in n supplies room for both graph constructions and the dimension estimate. It has no claim to optimality.

**A nontrivial accepting matrix.** In the specific gate construction of §5 over the binary field, take one constant signal 1 and one row per parity check with entry its syndrome bit. Each gate residual is a sum of its failing triple indicators. Add the residuals down the chosen chain from the full subset to the empty one and use the two end constraints. Every intermediate output occurs twice. This degree-three proof leaves exactly C accepted when k ≥ 3. This observation illustrates the rules and is separate from the formal lower bound.

~ Translation, rank and arithmetic  §  charts_card, low_span, covering, entropy, many
---
# 12   Dimension and the full-degree converse

Let T index constant square matrices M<sub>t</sub> over K on the signal coordinates. Fix any injective map e from Boolean words to lists of scalars indexed by T. Stack the rows of

> M<sub>t</sub> F(w) = e<sub>t</sub>(z(w)) F(w)       for all t ∈ T.     (16)

Moving the right sides to the left gives a matrix of the form in Theorem 1. A single injective scalar encoding is permitted when it exists over K. Alternatively use one matrix per position and e<sub>t</sub>(z) equal to the field value of the bit. The latter works even in characteristic two.

**Independence.** Choose a nonzero joint eigenvector for each accepted word. In a nontrivial dependence of minimal support take two distinct indices i and j with nonzero coefficients. A singleton relation is impossible. Choose t separating the eigenvalue lists for i and j. Apply the operator

> M<sub>t</sub> − e<sub>t</sub>(j) Id

to the relation. It removes j and preserves a nonzero coefficient at i. This contradicts minimality. No commutation hypothesis on the matrices is used. Consequently the number of columns is at least the number of accepted words, proving the exponential dimension bound for (16). Section 13 turns this necessary dimension into an impossibility result.

## At degree N one signal suffices

Consider any unique formula on a nonempty set of N variables with model w<sub>0</sub>. Every function g vanishing at w<sub>0</sub> is derivable in the empty context at degree N. Indeed, expand it as a sum over complete assignments y of

> g(y) · 1[w = y].

Each nonzero term is a table on N positions whose nonzero set violates an input clause, since y differs from the unique model. A zero term can cite any clause. There is at least one clause because the cube has at least two points and the model is unique. Add these seeds.

Now use the single signal F = 1. For each selected position take a one-by-one matrix containing the corresponding model bit. All equations in (16) vanish at the model and are therefore derivable by the preceding argument. A nonzero scalar kernel exists exactly at the target word. This upper bound permits exponentially many terms and knowledge of the target.

~ Eigenvalue lists and exact selection  §  eigen_independent, dimension, signals, full, exact_signal
---
# 13   Why no finite dimension suffices

**Lemma 7 (compression).** Suppose (16) has a certified signal with entries of degree at most d in N physical bits. For d ≤ a ≤ N, there is a certified signal for the same eigenvalue list at the same degree, with at most b(N,a) 2<super>a</super> entries. The constant matrices can change.

**Proof.** View the entries F<sub>i</sub> as functions on all 2<super>N</super> assignments. Select a basis G of their linear span from those entries, with G<sub>j</sub> = F<sub>ρ(j)</sub>. Write F = A G with a constant coefficient matrix A. The bound on the number of basis elements follows from the indicator tables of §11, now on the physical cube. Each retained entry has its original degree, and G(0) ≠ 0 since F(0) ≠ 0.

Let R select the rows indexed by ρ, so RF = G. Define the smaller square matrices D<sub>t</sub> = R M<sub>t</sub> A. For every w one has

> D<sub>t</sub> G(w) − e<sub>t</sub>(z(w)) G(w) = R (M<sub>t</sub> F(w) − e<sub>t</sub>(z(w)) F(w)).     (17)

Each new row function is exactly one old row function. Reuse that row’s proof. There is no inference combining different learning histories, no appeal to identities valid only on models and no multiplication spending additional degree. The proof rules operate on functions, so equality on the cube is enough.

## The dimension contradiction

**Theorem 8.** Suppose n ≥ 2<super>128</super>, n ≤ N ≤ 2<super>53</super>n and every certified matrix at degree d ≤ a = ⌊n/2<super>128</super>⌋ accepts more than 2<super>⌊n/3⌋</super> words. Then (16) with injective e has no certified signal in any finite dimension at that degree.

Indeed a ≥ 1 and n < 2<super>128</super>(a+1) ≤ 2<super>129</super>a. By §4,

> b(N,a) 2<super>a</super> ≤ (32N/a)<super>a</super> ≤ 2<super>187a</super> ≤ 2<super>⌊n/3⌋</super>.

Apply Lemma 7. The dimension bound of §12 would require strictly more entries than the last quantity. This proves the claim, in particular for Theorem 1. Repeating entries, using dependent features, or supplying more constant matrices cannot overcome this bound.

## One live tag is already too much

Suppose a scalar function g is nonzero at the model and for a proposed word y one can certify (z<sub>i</sub> − y<sub>i</sub>)g = 0 for every selected position i. Take the one-entry signal g, one-by-one matrices containing y<sub>i</sub> and the bit labels of §12. Reversing the sign of each equation is an additive map. Theorem 8 excludes this low-degree tag as well. A function vanishing at the model cannot serve as this witness.

~ Compression on the physical cube  §  reduce_signal, compress, rank_limit, impossible
---
# 14   Every large length and the degree scale

**Corollary 9.** For every n ≥ 3 · 2<super>128</super> there is a unique strict instance with n selected bits and N + m ≤ 2<super>53</super>n. For d ≤ ⌊n/2<super>128</super>⌋ the accepted set has size greater than 2<super>⌊n/3⌋</super>.

**Proof.** Put k = ⌊n/2<super>128</super>⌋ + 1 and write 2<super>128</super>k = n + b. Then 1 ≤ b ≤ 2<super>128</super>. Use Theorem 1 with n + b positions and keep only the first n as selected. All physical variables and clauses stay in the formula. Extend B to the longer word by ignoring the last b positions. The certified functions are literally unchanged. Every accepted short word has at most 2<super>b</super> completions. Since b ≤ n/3,

> ⌊n/3⌋ + b ≤ ⌊(n+b)/2⌋.

The exponential bound follows, and n+b ≤ 2n gives the stated size bound. For an injective eigenvalue list on the retained bits apply §§12–13 to the short words. The rank estimate there allows the larger size constant.

## Consequences for certification

On the sequence in Theorem 1, put S = N + m. Then k ≥ S/2<super>180</super> and n/2 ≥ S/2<super>53</super>. The restriction allows linear degree in the full physical size. The candidate count is exponential in S, and (16) is impossible in every finite dimension. Counting variable names in binary gives an O(S log S) bit description in a conventional list of triples. The candidate bound is superpolynomial in that description length.

For exact isolation, (2) prevents success even with arbitrarily many columns at degree at most k. Section 12 gives success at degree N. Thus the minimum degree permitting exact isolation on this family grows linearly with N. The constants leave a large gap. There is no sharp threshold claim.

## What can escape the bound?

Testing the all-zero assignment succeeds immediately. Even the matrix that accepts only zero is easy to write down. The difficulty is deriving its equations with a nonzero low-degree signal. A constant zero matrix accepts everything with one column, so an unrestricted matrix has no general dimension lower bound here. The calculus also gives no lower bound for arbitrary preprocessing, new extension variables, branching on dense equations or unrestricted reasoning with inequalities.

~ Additional length theorem  §  completions, all_lengths     ·     Size conversions are arithmetic consequences
---
# 15   Context and provenance

**Expansion.** Sipser and Spielman [1] use expansion to obtain codes with strong distance properties. We use the elementary special case where even parity prevents a private neighbour of a nonzero support. We need existence and a bound on right degree. We do not need an efficient decoder or an explicit expander construction.

**Proof complexity.** Mikša and Nordström [2] use graph expansion in degree lower bounds for polynomial calculus and treat graph pigeonhole principles. Here the input has a model. Coverage takes place in a separate product of hole labels, with a coordinatewise operation that preserves already covered rows. The projection in §8 deals with cancellations before a local consequence can be exchanged across rings. One field-linear functional then serves the entire code. A lower bound for refuting an inconsistent formula alone would not give this matrix statement.

**Support and eigenvalues.** The translate argument in §11 is a specialization of Goldstein, Guralnick and Isaacs [3, Theorem B]. It is valid over arbitrary fields. The extra estimate uses tables on exactly D coordinates. Multiplication matrices in finite-dimensional quotient algebras give a classical route from equations to eigenvalues [4]. Our dimension result assumes only the displayed certified relations. It requires no claim about how an algorithm obtained the matrices.

## Relation to the project

Earlier unpublished notes on linear readouts propose two systems over different prime fields. The proof here retains the shared word, sparse binary checks and support argument. It replaces the two prime-field systems with a single graph of possible occupations. This proves the stated type of limitation by a different family. It leaves the original random-system analysis and any extra positivity rules outside the theorem. The guarded calculus comes from the earlier Lean study of modular deductions with reuse.

## References

[1] M. Sipser and D. A. Spielman. [Expander codes](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/expandersIT.pdf). IEEE Transactions on Information Theory 42(6), 1710–1722, 1996.

[2] M. Mikša and J. Nordström. [A generalized method for proving polynomial calculus degree lower bounds](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf). Journal of the ACM 71(6), article 37, 2024. DOI 10.1145/3675668.

[3] D. Goldstein, R. M. Guralnick and I. M. Isaacs. [Inequalities for finite group permutation modules](https://arxiv.org/pdf/math/0310169). Transactions of the American Mathematical Society 357, 2005. Theorem B.

[4] Y. Billig and J. D. Dixon. [An eigenvalue theorem for systems of polynomial equations](https://people.math.carleton.ca/~jdixon/SolvingPolylEqns.pdf). American Mathematical Monthly 121(2), 2014.

~ These comparisons identify prior ingredients. No priority or peer-review claim is made.
---
# 16   Reproducing the proof

The public entry point is PlatosKey.Unique.Paper. The main statement unfolds the quantifiers on the matrices and includes the full-degree converse. The smaller family theorem is useful for applying the result to a chosen index type. The row type may be infinite, while the signals form a finite vector. All types of rings and indices are taken in Lean’s first type universe.

|Part of the argument|Lean declarations in PlatosKey.Unique|
|---|---|
|Quantifiers, degree and acceptance|Signal, Accepts, Hard, unique_readouts|
|Existence and congestion|sample_exists, split_graph, obtain_graph|
|Code and deterministic gates|code_size, distance, gates, Net.compile|
|Uniqueness and locality|Net.only, Net.inLabels, Net.inShared|
|Projection and guarded proofs|peel, project, invariant, certified|
|Duality and the support estimate|functional, covering, integrate, kernels|
|Simultaneous eigenvectors|eigen_independent, dimension, signals|
|Family and arbitrary large lengths|family, many, all_lengths|
|Compression and nonexistence|compress, impossible, no_eigen_readout|
|Exact readout at full degree|full, separates, exact_signal|

## Verification protocol

Use the directory containing lean-toolchain and lake-manifest.json. The reference toolchain is Lean 4.35.0. The manifest pins mathlib. The first command fetches the relevant cache, builds the paper module, prints definitions, checks theorem dependencies, replays the import closure and checks a fresh export with Nanoda. The second runs the small example.

> python unique/verify.py --cache --fresh --second

> python unique/example.py

The review package includes the transcript, declaration export, independent checker configuration and SHA-256 hashes. The allowed axioms are propext, Classical.choice and Quot.sound. The reference run audited 84 named theorems. See unique/README.md for installation and offline checking details.

**What is checked.** The formal statements use finite functions and predicates directly. The identification with multilinear degree in §2, comparisons with other systems, consequences for bit encodings and the Python example are explanatory mathematics or separate tests. The existence proof uses classical choice and supplies no practical generator for graphs at the stated constants. Kernel checks establish the formal deductions relative to the definitions. Independent mathematical review remains necessary.

~ Reproducibility  §  unique/Audit.lean     ·     unique/verification/transcript.txt
