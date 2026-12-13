# Degree limits of integer certificates for strict 3-SAT

**Chris Christensen**    ·    AI-assisted research manuscript    ·    [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Abstract

Can a fixed degree certify every unsatisfiable 3-CNF if the verifier permits any modulus and any nonzero constant? We give a negative answer for direct sums of clause failures times Boolean monomials. A single integer moment table defeats all moduli simultaneously. On the same formulas, two degree-two identities force incompatible Boolean values for one variable. The construction, size bounds, change of coordinates to signed local tables and a four-bit example are checked in Lean 4.

## 1  Main results

A strict clause contains exactly three distinct variables. Its failure indicator *F*<sub>C</sub> is one on its unique forbidden pattern and zero otherwise. Write *x*<super>S</super> for the product of the bits in *S*. At multiplier degree *d* the proposed refutation [1] has the form

> ∑<sub>C ∈ Φ</sub>  ∑<sub>|S| ≤ d</sub>  *a*<sub>C,S</sub> *x*<super>S</super> *F*<sub>C</sub>(*x*)  =  *b*  ≠  0     in ℤ/*q*ℤ.   (1)

Here *q* ≥ 2 is chosen by the prover. The identity must hold on all Boolean words. The constant can be a nonunit. Count size by *N* = number of variables plus number of clauses.

**Theorem 1 (separation).** For every integer *d* ≥ 0, there exists an unsatisfiable strict 3-CNF of size *N* ≤ 10,560(*d* + 6)² + 1 admitting no identity (1). Indeed, the corresponding integer moment equations have a common solution. On that same formula, two sums of multiplier degree at most two yield 1 − *z* modulo two and *z* modulo three, respectively, for one Boolean variable *z*.

**Corollary 2.** There are arbitrarily large examples on which any direct refutation of degree *r* satisfies *N* ≤ 42,241*r*². Conversely, every unsatisfiable strict formula on *n* variables has a direct refutation with degree at most *n* − 3.

Theorem 1 disproves uniform bounded-degree completeness. The two outputs in Theorem 1 can be combined by a Boolean case split. That rule goes beyond a single constant identity. Section 10 relates the square-root bound for this family to a stronger worst-case bound from the literature.

**Proof idea.** The two values of the selector activate different inconsistent grids. One grid supplies local counts whose total mass is a power of two. The other supplies counts whose mass is a power of three. A signed combination has total mass one and satisfies every required row. The selector moment can then take an integer value forbidden to an actual bit.

~ Main.lean   §   separation   ·   degree_lower_bound   ·   incomplete

---

# The precise certificate system

## 2.1  From a forbidden pattern to a linear row

Let *V* be a finite variable set. A word is a function *V* → {0,1}. A clause *C* has scope *D* with |*D*| = 3. Partition *D* into *P* and *Z*, the coordinates fixed to one and to zero by its forbidden pattern. A variable in *P* occurs negatively in the clause. In the Boolean quotient, where *x*<sub>i</sub>² = *x*<sub>i</sub>, its failure is

> *F*<sub>C</sub>(*x*)  =  *x*<super>P</super>  ∏<sub>i ∈ Z</sub> (1 − *x*<sub>i</sub>).

A moment table *y* assigns a ring element to every subset of *V*. Replace each multilinear monomial by its coordinate. The row for multiplying the failure by *x*<super>S</super> is

> *R*<sub>C,S</sub>(*y*)  =  ∑<sub>T ⊆ Z</sub> (−1)<super>|T|</super> *y*<sub>S ∪ P ∪ T</sub>.   (2)

The use of unions matters. If *S* meets *Z*, paired subsets cancel. If *S* meets *P*, the repeated variable is counted just once in the resulting coordinate. The multiplier still costs |*S*|. Its product with the failure has total degree at most *d* + 3.

**Example.** The clause *x*₁ ∨ ¬*x*₂ ∨ *x*₃ fails on (0,1,0). Multiplying by *x*₄ produces the row below, writing consecutive indices for their set.

> *y*<sub>24</sub> − *y*<sub>124</sub> − *y*<sub>234</sub> + *y*<sub>1234</sub> = 0.

This is a degree-one multiplier despite the fourth-order coordinate. Choosing *x*₁ as multiplier instead gives the zero row.

For a word *w*, let *m*(*w*)<sub>S</sub> = *w*<super>S</super>. Expanding the product of the zero-bit factors gives *R*<sub>C,S</sub>(*m*(*w*)) = *w*<super>S</super> *F*<sub>C</sub>(*w*). This equality is proved for every commutative ring.

## 2.2  Integer feasibility

A degree-*d* integer point is an unrestricted signed integer table satisfying

> *y*<sub>∅</sub> = 1,       *R*<sub>C,S</sub>(*y*) = 0     for all *C* ∈ Φ and |*S*| ≤ *d*.   (3)

Coordinates absent from these equations are immaterial and may be filled arbitrarily. Every model gives a point by taking products. A point need not be multiplicative, and even singleton coordinates need not be bits.

**Lemma 3 (obstruction).** If (3) has a solution, any scalar coefficient identity with these rows has zero constant over any commutative ring with identity.

**Proof.** A coefficient identity means that the weighted sum of rows equals *b y*<sub>∅</sub> on every table. Map the integer point into the chosen ring by the canonical homomorphism. Each row still vanishes by (2), whereas its empty coordinate is one. Evaluation gives *b* = 0. ∎

~ Rows.lean   §   row_word   ·   Point   ·   Identities.lean   §   Point.zero

---

# Coefficients and Boolean evaluation

## 2.3  Why the two identity tests agree

Over a composite residue ring, an argument that divides by an arbitrary nonzero element could fail. The required change of basis has diagonal entries one, so division never arises.

**Lemma 4.** A weighted sum in (1) equals *b* on every Boolean word if and only if the same weights give the coefficient identity on every table. The same holds with a target *b* + *r x*<super>U</super> and coefficient target *b y*<sub>∅</sub> + *r y*<sub>U</sub>.

**Proof.** Substituting *m*(*w*) proves one direction. For the converse let *g* be the difference of the two linear forms on tables. For a subset *S*, let *w*<sub>S</sub> be the word equal to one exactly on *S*. Write *e*<sub>T</sub> for the table equal to one at *T* and zero elsewhere. Then

> *m*(*w*<sub>S</sub>)  =  ∑<sub>T ⊆ S</sub> *e*<sub>T</sub>.   (4)

By hypothesis *g* annihilates the left side. Induct on |*S*| and remove all proper subsets from the sum, obtaining *g*(*e*<sub>S</sub>) = 0. Every table is a finite linear combination of these unit tables, so *g* vanishes everywhere. ∎

This proves that Lemma 3 excludes even a certificate checked by evaluating every word. In particular, the lower bound permits the prover to choose the modulus after examining the entire formula.

## 2.4  Completeness when degree is allowed to grow

**Proposition 5.** On a finite strict 3-CNF with *n* variables, unsatisfiability is equivalent to the existence of a direct refutation at multiplier degree at most *n* − 3.

**Proof.** A satisfying word makes the left side of (1) zero. Conversely, for each word *w* pick a clause it falsifies. Multiply that failure by the indicator fixing all bits outside the clause to their values in *w*. The product is the point indicator [*x* = *w*]. Its multiplier involves exactly *n* − 3 variables.

Expand each negative factor 1 − *x*<sub>i</sub>. Every resulting monomial uses a subset of those outside variables. Summing over words yields constant one in any commutative ring, hence in particular modulo two. Lemma 4 converts this to a coefficient identity. ∎

The proof can enumerate 2<super>n</super> words. Its role is to show completeness with growing degree. For *n* < 3 a strict unsatisfiable formula cannot exist, and Lean uses truncated subtraction.

~ Identities.lean   §   extend   ·   coeff_iff   ·   Algebra.lean   §   Span.literal   ·   complete_iff

---

# A four-variable test case

## 3  Nine clauses of minimum degree one

Index the 16 Boolean words by *x*₁ + 2*x*₂ + 4*x*₃ + 8*x*₄. A three-variable clause fails on exactly two words that differ on the omitted bit. The following nine edges therefore specify the entire formula. Each list of signed integers denotes a disjunction, with a minus sign indicating negation.

| Clause | Failing words | Signed literals |
| C₀ | 0, 1 | 2, 3, 4 |
| C₁ | 0, 2 | 1, 3, 4 |
| C₂ | 3, 7 | −1, −2, 4 |
| C₃ | 4, 5 | 2, −3, 4 |
| C₄ | 6, 7 | −2, −3, 4 |
| C₅ | 8, 9 | 2, 3, −4 |
| C₆ | 10, 11 | −2, 3, −4 |
| C₇ | 12, 13 | 2, −3, −4 |
| C₈ | 14, 15 | −2, −3, −4 |

Every word lies in a failing pair. Put weights −1, +1 and +1 on words 0, 1 and 2, respectively, and zero elsewhere. Their sum is one. Every failing pair has total weight zero. Thus *y* = *m*(1) + *m*(2) − *m*(0) solves (3) at degree zero, where the arguments denote word indices. This already excludes every modulus.

**An explicit degree-one refutation.** Write *F*<sub>i</sub> for the corresponding failure. Only words 0 and 7 are covered twice. Restrict *F*₀ to word 1 and *F*₄ to word 6. The resulting indicators partition the cube, giving the integer identity

> ∑<sub>i = 0,…,8</sub> *F*<sub>i</sub>  −  (1 − *x*₁)*F*₀  −  *x*₁*F*₄  =  1.   (5)

Lean checks the cover and the signed cancellation, then applies Proposition 5 to establish the exact degree. A separate script checks (5) on all 16 words. The script also checks the signed witness at degree zero and the integer identity at degree one. These tests cover the finite instance alone.

~ Example.lean   §   exact_degree   ·   integer/example.py

---

# Two inconsistent grids

## 4  Compiling a unit imbalance

Fix a degree budget *d*. Take *n* = *d* + 6 rows and *m* = *d* + 5 columns. For each *p* ∈ {2,3}, consider an *n* by *m* grid over ℤ/*p*ℤ. Call each whole row or column a star. A star is correct if its entries sum to one. The sum of all column residuals minus the sum of all row residuals is

> ∑<sub>j</sub> (∑<sub>i</sub> *X*<sub>ij</sub> − 1) − ∑<sub>i</sub> (∑<sub>j</sub> *X*<sub>ij</sub> − 1)  =  *n* − *m*  =  1.   (6)

**Lemma 6.** For each such *p* there is a strict formula with at most *B* clauses and 3*B* variables, where

> *B* = 8 [110*nm* + 6(*n* + *m*)].

Its bare failures have a weighted sum identically one modulo *p*. A grid decodes to a word such that each bit depends on one owner star, and each clause has one controlling star whose correctness guarantees satisfaction of that clause.

**Proof.** Apply the checked binary compiler from [2] with three digits, valid since 2*p* ≤ 8. Here are the details needed for the bound. A residual on at most three bits is a sum of at most eight failure indicators. Pad to three distinct names, use the residual value at each pattern as weight, and omit zero weights. A residual vanishing on all decodings correct at one star has that star as its controller.

A half adder uses three residuals *a* + *c* − *x*, *b* + *c* − *y*, *a* + *b* − *s*, where *c* is the conjunction, *a* and *b* indicate that just their respective input is one, and *s* is the exclusive or. Subtracting the first two residuals from the third gives *x* + *y* − *s* − 2*c*. Two halves and a carry sum give seven per full adder. A digit link gives eight per place. Fixing both ends gives 8*k* + 2 for *k* digits. Compute a residue addition by equating the ordinary sum to the output plus *p* times one carry bit. Two such ordinary additions and *k* carry-product digits cost 17*k* + 4.

Accumulate each length-ℓ star from zero and impose a final one. At *k* = 3 this costs 55ℓ + 6 residuals. Wires name Boolean functions of one row or one column. The same function has the same name across stars. Shared entry bits therefore cancel in (6) on every word. Summing costs yields *B*. Trimming unused names bounds the final variable type by 3*B*. The constant one proves unsatisfiability. ∎

**Scope of the compiler.** Equality of Boolean functions identifies names in this existence proof. An arbitrary word assigns one bit per name and need not simulate any grid. The cancellation still holds on these words. We make no runtime claim for computing the names or generating the resulting formulas.

~ Obstruction.lean   §   side   ·   Compiler.lean   §   compile   ·   Trim.lean   §   trim_encoding

---

# Joining the grids with one bit

## 5  A strict encoding of the disjunction

Use disjoint copies of the formulas from Lemma 6. Call the binary side *A* and the ternary side *D*. Introduce one selector *z*. The active value β is zero for *A* and one for *D*. A direct guard on a three-variable clause would use four variables. The following gadget keeps arity three and preserves the owner bound.

For each old clause choose one distinguished variable. Let *L* be the indicator that its literal is false. Let *T* indicate that the other two literals are also false. Thus the old failure is *LT*. Write *S* = [*z* = β] and introduce one private bit *h*. In place of the old clause use exactly the following two forbidden patterns.

> Gate     *G* = *SL*(1 − *h*)             Body     *H* = *hT*   (7)

Each indicator is a product of three literals on distinct variables. The gate uses the selector, the distinguished variable and the helper. The body uses the helper and the two remaining variables.

<!-- gate -->

**Lemma 7.** The joined formula Φ is unsatisfiable. It has a valid grid encoding for each of the two moduli separately, with every Boolean bit still owned by one star.

**Proof.** On the active side, an old failure has *L* = *T* = 1. If *h* = 0 the gate fails. If *h* = 1 the body fails. Consequently a satisfying word would satisfy all original clauses on whichever side the selector activates, contradicting Lemma 6.

To decode a grid of one side, select that side, decode its original bits and set each active helper to *L*. Set every bit on the dormant side to zero. Each active gate holds and its body has the old failure, hence the old controller works. Dormant gates and bodies hold automatically. A helper takes the owner of its distinguished variable. Any star may own a constant. ∎

This step permits two separate explanations of local satisfiability for the very same Boolean clauses. It does not supply a globally satisfying assignment for either grid.

~ Gate.lean   §   gate_iff   ·   body_iff   ·   Join.lean   §   join_unsat   ·   first   ·   second

---

# Counting with one hidden row

## 6  A common mass for all local tests

Fix one of the encodings of Φ over *R* = ℤ/*p*ℤ. The grid is always the same size. Let *K* be the additive subgroup of grids with every row and column sum zero. Its size *M* divides *p*<super>nm</super> by Lagrange’s theorem. We will count all members of a translate of *K*, without dividing by *M*.

Let Δ = *m* − *n* = −1 in *R*. For a chosen exceptional row *a*, require row margin 1 + Δ there and one everywhere else, including every column. The total prescribed on the rows now equals the total prescribed on the columns.

**Existence.** Start from zero. Add the desired row totals down one column. Correct each remaining column error in a single row. The second set of changes sums to zero, so it preserves the row totals. This gives a base grid *X*<sub>a</sub>. All grids meeting the prescription form *X*<sub>a</sub> + *K*.

**Lemma 8 (invisibility).** Let a test depend only on entries of a specified set of stars. Suppose *a* and *a*′ are unobserved rows and *b* is an unobserved column. The sum of the test over the prescribed grids is the same for both exceptional rows.

**Proof.** Move the defect from *a* to *a*′ by subtracting Δ in cell (*a*,*b*) and adding Δ in cell (*a*′,*b*). The shift preserves every column, changes only the two intended row totals and leaves every tested entry fixed. Its inverse reverses the two changes. Translation thus gives a bijection of the two cosets with identical test values. ∎

<!-- defect -->

This argument respects the distinction between owners and controllers. To evaluate a clause multiple we may have to avoid one more star than the owners of its bits. That is why the smaller grid dimension is *d* + 5.

**A counting check.** One can fill the first *n* − 1 rows and *m* − 1 columns of a zero-margin grid freely. The other entries are then forced, with the last cell agreeing by equality of totals. Thus *M* = *p*<super>(n−1)(m−1)</super>. The formal proof needs only divisibility and uses the subgroup argument above.

~ Counts.lean   §   Except   ·   fill   ·   move   ·   mass_dvd

---

# One integer point for all moduli

## 7.1  Annihilating the rows

**Lemma 9.** For each grid alphabet *p* there is an integer table *Y*<sub>p</sub> with empty coordinate *M*<sub>p</sub> dividing *p*<super>nm</super> and with all degree-*d* rows zero.

**Proof.** For each bit set *U* of size at most *d* + 3 choose an exceptional row outside its owners. Define *Y*<sub>p</sub>(*U*) by summing the monomial on the decoded words over that whole coset. Put zero in larger coordinates. The empty monomial sums to the group order *M*<sub>p</sub>.

Fix a row (2). Every coordinate used lies in the union of the multiplier and the clause scope. This union has at most *d* + 3 bits. Add the controller to their owner stars. At most *d* + 4 stars have been named, so there is still an unseen row and an unseen column. Use that row as the common exception. Lemma 8 lets us evaluate every coordinate in this row of equations on that same coset, since its original exception was also outside its own owners.

Equation (2) now sums actual clause multiples. The controller is correct everywhere in the coset, so every summand vanishes. ∎

## 7.2  Coprime normalization

The two masses divide powers of two and three, respectively, so they are coprime. Choose integers *a*, *b* by Bézout’s identity. Set

> *aM*₂ + *bM*₃ = 1,             *y* = *aY*₂ + *bY*₃.   (8)

Linearity preserves every zero row. The empty coordinate becomes one. Lemmas 3 and 4 now exclude (1) for all moduli, including composites and prime powers. Neither the table nor the choice of *a*, *b* refers to a candidate modulus.

The order of the quantifiers is important. We first fix the multiplier budget, then construct the formula and the integer table. After that the prover may choose any commutative ring with identity and any target constant. The table forces every such target to vanish.

## 7.3  Size and degree

There are at most 4*B* new clauses, 6*B* old variables, 2*B* helpers and one selector. Thus *N* ≤ 12*B* + 1 ≤ 10,560(*d* + 6)² + 1, using *m* = *n* − 1. For an arbitrary threshold *t*, take *d* = *t* + 4. Proposition 5 and monotonicity imply that *n*<sub>bits</sub> − 3 > *d*, so *N* > *t*. Every successful degree *r* exceeds *d*, hence *d* + 6 ≤ 2*r*. This gives *N* ≤ 42,241*r*², proving Corollary 2.

~ Obstruction.lean   §   bezout   ·   construction   ·   Main.lean   §   degree_lower_bound

---

# Why one Boolean split succeeds

## 8.1  Two nonconstant outputs

The integer point explains failure of a single direct proof. The selector reveals what such a proof misses. Recall the gate and body from (7) and the old clause failure *LT*. The following identity holds on all words, including arbitrary helper assignments.

> *T G* + *SL H*  =  *TSL*(1 − *h*) + *SLhT*  =  *S LT*.   (9)

The gate multiplier *T* and the body multiplier *SL* each inspect two bits. Each is a signed literal product, which expands into ordinary monomials of degree at most two. Equality holds even on the dormant side because the body term carries its own factor *S*.

For one side, multiply (9) by the old clause weights from Lemma 6 and sum. The old failures sum with those weights to one on every old word. The new sum therefore equals *S*. Applying this separately on both sides gives

> 1 − *z*   in the degree-two span modulo 2,
> *z*   in the degree-two span modulo 3.   (10)

Every satisfying word must make both outputs zero. The first says *z* = 1, and the second says *z* = 0. Equivalently, the Boolean branches *z* = 0 and *z* = 1 each have a constant contradiction after restriction. This completes Theorem 1.

## 8.2  A forced non-Boolean coordinate

**Proposition 10.** For any degree at least two, every integer point of the joined formula has a selector coordinate *u* = *y*<sub>{z}</sub> satisfying

> *u* ≡ 1   (mod 2),          *u* ≡ 0   (mod 3).   (11)

**Proof.** By Lemma 4 the identities (10) act on arbitrary tables with outputs *y*<sub>∅</sub> − *u* and *u*. Reduce the integer point in both rings. All rows vanish and its empty coordinate is one, giving (11). ∎

Hence *u* lies in 3 + 6ℤ. For example, 3 meets these two congruences. Neither 0 nor 1 does. The argument does not require the whole table to exist with *u* exactly 3. The existence result in (8) applies up to the chosen budget. It follows that demanding Boolean singleton values would already reject these examples when the budget is at least two.

~ Selector.lean   §   Port.piece   ·   Port.expose   ·   Split.residues   ·   Split.nonBoolean

---

# Exact relation to affine integer tables

## 9  The offset is three variables

For a set *U* of variables, a signed integer table assigns integer weights of total one to the bit patterns on *U*. A pattern violating a clause contained in *U* must have weight zero. For *T* ⊆ *U*, summing over all extensions of a pattern on *T* must give its weight at *T*. We use this projection-consistent version of the affine integer programming (AIP) hierarchy [3, Definition 3.1].

**Theorem 11.** On strict Boolean 3-CNF, a degree-*d* integer point exists if and only if such tables exist on every set of at most *d* + 3 variables.

**From local tables to moments.** Set *y*<sub>S</sub> to the weight of the all-one pattern on *S* and fill larger coordinates by zero. Each row (2) fits inside a set *U* of at most *d* + 3 bits. Consistency allows all its moments to be computed using the table at *U*. Expanding the row gives a weighted sum of failure multiples. Each term is zero by local satisfaction or zero weight. Normalization gives *y*<sub>∅</sub> = 1.

**From moments to local tables.** Equation (4) expresses each unit table as an integer combination of Boolean monomial tables by induction. Consequently there are integer weights μ on full words with

> *y*<sub>S</sub>  =  ∑<sub>w</sub> μ(*w*) *w*<super>S</super>     for all *S* ⊆ *V*.   (12)

These weights can be negative. Project them to each *U* of size at most *d* + 3 by summing over words with the same restriction. Their total is one and projections agree.

Suppose a pattern on *U* violates a clause *C* whose three variables lie in *U*. Its indicator equals *F*<sub>C</sub> times the indicator of the prescribed bits on *U* outside that clause. The latter uses at most *d* variables. Its literal expansion is therefore permitted. By (2), (3) and (12), the pattern has projected weight zero. This proves legality and the converse. ∎

Lean represents each local table by full words, with unused coordinates ignored. In the constructed projection they are set to false. Equality on local tests is equivalent to agreement of all pattern weights, since the indicators form a partition. This representation entails no positivity or multiplicativity requirement.

In particular, a small projected table can have zero weight on an illegal pattern through cancellation between extensions. Equation (12) does not say that individual full words of nonzero weight are models of Φ.

~ Marginals.lean   §   represent   ·   legal_projection   ·   point_iff_local

---

# Worst-case consequences and prior work

## 10.1  A stronger bound using an external theorem

**Corollary 12 (literature-dependent).** The worst-case minimum degree of direct certificates is linear in the number of variables. The same growth is attained along a family with a linear number of clauses. This corollary uses an external probabilistic result. Its full proof is outside Lean.

**Argument.** Use the random 3-SAT model of Chan, Ng and Peng [3, Definition B.1], with *n* variables and 6*n* independent clauses. Each has three distinct variables and a uniform forbidden pattern. Their Proposition 4.4 gives pairwise neutrality for AIP. Their Theorem 1.1, with τ = 2 and fixed density six, gives consistent legal integer tables up to some level at least *cn* with probability tending to one, for a constant *c* > 0.

Every fixed word satisfies each random clause with probability 7/8. By a union bound the probability of any satisfying word is at most

> 2<super>n</super> (7/8)<super>6n</super>  =  [ 2 (7/8)⁶ ]<super>n</super>  →  0.   (13)

Both properties thus hold together for some instances at every sufficiently large *n*. The probability of even one repeated signed clause is O(1/*n*), by a union bound on pairs among 6*n* draws from 8 binom(*n*, 3) possibilities. Thus we can also take the clauses to be distinct. By Theorem 11 and Lemma 3, degree ⌊*cn*⌋ − 3 fails on these instances. Their size is at most 7*n*. The upper bound follows from Proposition 5. ∎

## 10.2  What the explicit construction adds

Berkholz and Grohe [4] use linear Diophantine systems and group constraints. Lichter and Pago [5] combine two incompatible systems over the binary and ternary groups by a disjunction and coprime normalization. These are close antecedents of Sections 4–7. The general failure of bounded affine integer relaxations and the underlying coprime idea have clear precedents.

Our self-contained argument uses dense grids, a two-clause Boolean guard and an explicit size bound. It proves a square-root obstruction and the degree-two selector identities together on one family. The random lower bound above does not assert that those instances have the same selector property.

The lower bound concerns one direct coefficient identity. It leaves open the complexity of adaptive branching, transfer of derived equations, and stronger arithmetic proof systems. No runtime lower bound for general SAT or resolution of P versus NP follows.

~ External input   §   Chan, Ng and Peng [3]   ·   Formal implication   §   Results.lean

---

# Verification and references

## 11  Reproducing the result

Use the pinned Lean 4.35.0 and mathlib v4.35.0 environment. From the root containing the Lake manifest, the following command builds the project, checks the axiom list, replays the imported declarations in an empty Lean environment and invokes Nanoda on a fresh proof export.

> python integer/verify.py --cache --fresh --second

| Claim | Declaration in PlatosKey.Integer |
| No fixed degree works | incomplete |
| One formula for both bounds | separation |
| Input-size inequality | degree_lower_bound |
| Full support is complete | complete_iff |
| Exact affine integer correspondence | point_iff_local |
| Four-bit example | Example.exact_degree |

The 29 audited statements depend only on propositional extensionality, classical choice and quotient soundness. Nanoda independently checked 10,296 declarations in their exported dependency closure [6]. The archive contains the exact transcript, signed-table definitions, proof sources, export, checksums and small-instance test. The audit does not certify the source of the Python solver, the external random-instance theorem, priority or runtime claims.

## References

[1] C. Christensen. Integer identities for the original neuron violations. Unpublished mathematical note, 2026.

[2] C. Christensen. Prime-square certificates and the limits of local field reasoning. Companion manuscript and Lean modules Certificate, Binary, Residue, Compiler and Trim, 2026.

[3] S. O. Chan, H. T. Ng and S. Peng. [How random CSPs fool hierarchies](https://eccc.weizmann.ac.il/report/2024/066/revision/2/download/). ECCC TR24-066, revision 2, 2025. Theorem 1.1, Definition 3.1, Proposition 4.4 and Definition B.1.

[4] C. Berkholz and M. Grohe. [Linear Diophantine equations, group CSPs, and graph isomorphism](https://arxiv.org/abs/1607.04287). SODA 2017.

[5] M. Lichter and B. Pago. [Limitations of affine integer relaxations for solving constraint satisfaction problems](https://doi.org/10.4230/LIPIcs.ICALP.2025.166). ICALP 2025, article 166. See Sections 1, 3 and 4.

[6] Lean contributors. [Validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/). Lean Language Reference. See also the [Nanoda external checker](https://github.com/ammkrn/nanoda_lib).

~ Prepared for independent review   ·   Formalized in Lean 4   ·   13 December 2026
