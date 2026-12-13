# Prime-square certificates and the limits of local field reasoning

**Chris Christensen**    ·    AI-assisted research manuscript    ·    [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Abstract

A weighted sum of clause failures can detect inconsistency modulo *p*² even when reducing the weights modulo *p* erases the contradiction. We construct strict Boolean 3-CNFs with an identity of this kind using only scalar coefficients. On the same formulas, any direct field refutation needs support linear in *p*, even if the field can change after every local deduction. A counting argument gives a one-round upper bound within a constant factor. Lean checks the construction, both bounds and the failure of every fixed cutoff.

## 1  Main result

Write *F*<sub>C</sub>(*w*) for the indicator that a Boolean word *w* falsifies clause *C*. A strict clause uses exactly three distinct variables. Support measures how many Boolean coordinates a summand can inspect. Section 2 gives the rules for combining summands.

**Theorem 1.** For every prime *p* ≥ 5 there is a strict 3-CNF Φ on a finite set *V* with at most *B* clauses and at most 3*B* variables. Define

> *n* = 2*p* − 1,     *m* = *p* − 1,     *k* = ⌊log₂(2*p*²)⌋ + 1,
> *B* = 8 [ 2*nm*(17*k* + 4) + 2*k*(*n* + *m*) ].

The formula is unsatisfiable. There are fixed coefficients in ℤ/*p*²ℤ such that, for every Boolean word, including arbitrary assignments of the auxiliary bits,

> ∑<sub>C ∈ Φ</sub>  *a*<sub>C</sub> *F*<sub>C</sub>(*w*)  =  *p*     in ℤ/*p*²ℤ.   (1)

No semantic field refutation exists at support *d* if 2*d* + 2 < *p*. A direct span refutation exists in one round over the field of *p* elements at support 3*p*. Thus the minimum widths of the semantic and direct rules both lie in

> (*p* − 1) / 2   ≤   width   ≤   3*p*.   (2)

The size bound is O(*p*² log *p*). Since primes are unbounded, no fixed support suffices on all unsatisfiable strict 3-CNFs. This conclusion concerns the two rules defined here. In terms of the actual size *N* = |*V*| + |Φ|, Corollary 10 gives a lower bound of Ω(√(*N* / log *N*)) along an unbounded family.

**Proof idea.** A rectangular array has more rows than columns. Asking both sets of sums to equal one creates an imbalance of *p*. Modulo *p*² this gives a contradiction. Each field admits consistent local evaluations even after fixing any admissible pattern. Consequently no deduction of small support can exclude such a pattern.

~ Lean declarations   §   primeSquare   ·   Span.note   ·   no_fixed_cutoff

---

# Two ways to exchange local deductions

A word assigns bits to the finite set *V*. A pattern (*S*, *b*) fixes those in *S* to the values of a representative word *b*. Write [*S* = *b*] for its indicator. A function reads *S* if it agrees on all words that agree there. In particular, the failure of a clause is one pattern indicator on its three variables.

## 2.1  The semantic rule

Fix the support limit *d*. Initially there are no bans. Retain earlier bans at every round. To make a deduction in the next round, choose a field *K* and finitely many functions *f*<sub>i</sub> from words to *K*. Each reads some *T* of size at most *d* and satisfies one of the following conditions.

**Original clause.** There is a fixed *C* in Φ such that *f*<sub>i</sub>(*w*) ≠ 0 implies that *C* fails at *w*.

**Earlier ban.** Whenever *f*<sub>i</sub>(*w*) ≠ 0, some *U* ⊆ *T* has (*U*, *w*) banned in the preceding round. The witness *U* may depend on *w*.

If the sum reads *S* and is nonzero at *b*, ban (*S*, *b*). The separate summands may use different coordinates far outside *S*. Each deduction can choose its own field. A refutation bans the empty pattern after finitely many rounds. Outputs may have any size, but only outputs of size at most *d* can serve as premises.

**Lemma 2 (soundness).** A satisfying word survives every round. Indeed, all terms vanish on that word by the two conditions and induction. A sum reading *S* vanishes on every word with the same restriction. Hence the empty pattern survives. ∎

## 2.2  The direct span rule

Require |*S*| ≤ *d* for a new ban. Each summand has the form

> α [*U* = *z*] [*T* = *v*],        |*U*| + |*T*| ≤ *d*,        α ∈ *K*.

The first indicator is an original failure or an earlier ban. The second is a product of literals. Overlap is charged twice. Taking *v* all ones recovers ordinary square-free monomials. Expanding factors 1 − *x* introduces only subsets of *T*, so the usual positive-monomial span has the same deductions. This last expansion is an elementary observation outside the Lean development.

**Lemma 3 (inclusion).** Each direct ban is a semantic ban. The product reads *U* ∪ *T*. If it is nonzero, its first pattern holds. Induct on the round, using that a ban depends only on the representative’s restriction. ∎

~ Transfer.lean   §   bans_sound   ·   Span.lean   §   embed

---

# Compiling the modular contradiction

Let *R* = ℤ/*M*ℤ with *M* = *p*². An *n* by *m* grid over *R* has a **star** for each whole row and each whole column. A star is correct when its sum is one. Summing the column residuals (sum minus one) and subtracting the row residuals gives *n* − *m* = *p*. We need this identity on arbitrary Boolean words while retaining information about correctly decoded stars.

## 3.1  Wire names and local tables

Use a wire name for a Boolean function of the grid readable from one star. The same function has the same name, including when read from different stars. Add three distinct spare names. A grid decodes to a word by evaluating the named functions and setting the spares to zero. An arbitrary word can set every name independently. Choose an owner star for each wire that reads it. A constant wire permits any owner.

**Lemma 4 (table expansion).** Suppose a residual *g* reads at most three wires and vanishes on all decodings correct at a designated star. Then *g* is a weighted sum of at most eight strict clause failures. Each such clause is satisfied whenever that star is correct.

**Proof.** Extend the set of distinct wires to three. For each three-bit pattern use its value of *g* as coefficient of the clause that fails exactly there. Omit zero coefficients. Exactly one of the eight patterns occurs on any word. A correct decoding can only encounter a zero coefficient. Repeated input names cause no problem because the set was formed before padding. ∎

## 3.2  Binary addition by residuals

Call one application of Lemma 4 a table. On decoded inputs *x*, *y*, let *c* be their conjunction, *a* and *b* indicate just the first or just the second input, and *s* be their exclusive or. The three relations

> *a* + *c* = *x*,          *b* + *c* = *y*,          *a* + *b* = *s*

give a weighted identity for *x* + *y* − *s* − 2*c* on arbitrary words. Two half adders and one table adding the mutually exclusive carries give a full adder at cost seven. One further table links its sum bit to the specified output digit.

Multiply the next digit’s residual by two and add. Induction through *k* places costs 8*k* + 1 tables, including the zero final carry. Fixing the incoming carry to zero costs one more. Thus *A* + *B* − *T* costs 8*k* + 2 whenever the intended natural-number identity holds on correct views and *T* fits in *k* bits. The uppercase letters here denote the binary values read from the word.

**Why use residuals?** A circuit encoding alone would only imply a constraint on words that simulate the gates. Lemma 4 represents the error of each gate by its own failure indicators. Adding the residuals with their place values cancels the internal wires algebraically, so incorrect simulations are covered too.

~ Certificate.lean   §   Cost.table   ·   Binary.lean   §   Panel.ripple

---

# Sharing bits and counting clauses

## 3.3  Modular addition

Use the canonical representatives *a*, *b* of two input residues, *c* of their sum, and define *t* = *a* + *b*, *q* = [*t* ≥ *M*]. Then *t* = *c* + *Mq*. All these nonnegative quantities fit in *k* bits because *t* < 2*M* ≤ 2ᵏ. Let capital letters denote the corresponding word values, with *Q* encoding *Mq* and *u* the single carry wire for *q*.

> (*A* + *B* − *T*) − (*C* + *Q* − *T*) + (*Q* − *Mu*)  =  *A* + *B* − *C*     in *R*.   (3)

The first two residuals cost two natural additions. The third fixes each digit of *Q* to the corresponding digit of *M* times *u*. This costs *k* tables. The right side follows because *M* vanishes in *R*, even on a word that encodes the carry incorrectly.

For instance, with *p* = 5 the intended inputs 19 and 21 give *t* = 40, *c* = 15 and *Mq* = 25. The two natural additions meet at the same six-bit total 40. Their difference records the lost 25, which is zero modulo 25.

| Operation | Tables | Justification |
| Half adder | 3 | Three split equations |
| Full adder | 7 | Two halves and one carry sum |
| Natural addition | 8k + 2 | Eight per digit and two endpoints |
| Residue addition | 17k + 4 | Two additions and k bit equations |
| Star of length ℓ | ℓ(17k + 4) + 2k | Start at zero and finish at one |

## 3.4  Cancellation on the Boolean cube

Accumulate a star starting at the zero residue. Fix the start and the final one using *k* tables apiece. All intermediate residues cancel. Every clause has a controlling star on whose correct decodings it holds. The controller need not equal the owner chosen for a particular bit.

By equality of wire names, each cell contributes the very same binary word value *X*<sub>ij</sub> to its two stars. Subtract the row identities from the column identities to obtain

> ∑<sub>j</sub> (∑<sub>i</sub> *X*<sub>ij</sub> − 1) − ∑<sub>i</sub> (∑<sub>j</sub> *X*<sub>ij</sub> − 1)  =  *n* − *m*  =  *p*.   (4)

Adding table counts and multiplying by eight gives *B*. Restrict the wire type to the union of the clause scopes, adding weights of clauses that merge. This retains (1), owners and controllers and leaves at most 3*B* variables. Since 0 < *p* < *p*², a satisfying word would force the nonzero residue *p* to be zero. This proves the certificate and size assertions of Theorem 1.

~ Residue.lean   §   Panel.addRes   ·   Compiler.lean   §   compile   ·   Trim.lean

---

# Local evaluations with fixed data

## 4.1  The invariant needed for a lower bound

Fix *d* with 2*d* + 2 < *p*. A pattern on at most *d* bits is **admissible** if some grid decodes to it and is correct on the owners of those bits. Fix such a grid *x* and let *P* be these owner stars. Pinning *P* means keeping all entries in those stars equal to *x*. For a query *U* of at most *d* + 1 stars we want an additive, constant-preserving evaluation *L*<sub>U</sub> of functions from grids to the chosen field *K*.

**Support.** If a function equals a constant on all grids matching the pin and correct on *U*, its evaluation equals that constant.

**Compatibility.** If *T* ⊆ *U* and the function sees only entries in stars of *T*, its evaluations at *T* and *U* agree.

All evaluations use arithmetic in *K*. These conditions allow signed weights. We have |*P*| + |*U*| ≤ 2*d* + 1 < *m*, so at least one row and one column lie outside the two sets.

**Lemma 5 (prescribing margins).** Row and column totals with equal grand total can be realized while retaining a pin, provided the pinned totals agree and there is an unpinned row and column.

**Proof.** In an unpinned column add the error of each row, zero on pinned rows. Now column errors sum to zero. Add each in an unpinned row. This preserves every row total and every pinned entry. ∎

<!-- corrections -->

## 4.2  Fields in which p is nonzero

For each *U*, choose a row *a* outside *P* ∪ *U*. Give it total 1 + Δ where Δ = *m* − *n*. Set every other margin to one. Lemma 5 supplies a grid *y*<sub>U</sub> matching the pin. Average over *y*<sub>U</sub> + *H*, where *H* is the additive subgroup of grids zero on the pin with every margin zero. Its order divides (*p*²)<super>nm</super>, hence is invertible in *K*. The coset consists of grids correct on *U*.

For *T* ⊆ *U*, choose a column *b* outside *P* ∪ *U*. Shift Δ between the two chosen exceptional rows in column *b*, adding at the new location and subtracting at the old. This translates one coset bijectively to the other, because the margins and pinned entries characterize the cosets. Neither changed entry is visible to *T*. Thus the averages agree on every test reading *T*.

~ Stars.lean   §   Atlas   ·   prescribe   ·   Uniform.lean   §   uniformAtlas

---

# Why characteristic p also survives

## 5.1  A matching process with a fixed initial grid

When *p* = 0 in *K*, the previous division can fail. Put *h* = |*P*|. Enlarge the pinned row set and the pinned column set separately to size *h*. Call those rows and columns locked. Prescribe margin one on locked stars and zero elsewhere. Both totals are *h*, so Lemma 5 gives an initial grid matching the original pin. The added locks impose margins, without fixing extra entries in advance.

Process the query in any order. A locked star does nothing. For a free row, take the field average over free columns. In each summand add one to the entry at the intersection in *R* and lock both endpoints. Interchange rows and columns for a free column. No locked margin or pinned entry can change. Every star processed is correct thereafter.

After *j* actual pairs, the numbers of free rows and columns are respectively

> *r* = *n* − *h* − *j*,         *c* = *m* − *h* − *j*,         *r* − *c* = *p*.   (5)

They are equal as elements of *K*. For the entire query, *h* + *j* ≤ 2*d* + 1 < *m* and *m* = *p* − 1. Thus 1 ≤ *c* < *p*, and both counts are units in *K*. Dividing either sum by *r* preserves constants. Additivity follows step by step. The terminal grids prove support.

For example, take *p* = 11 and four pinned stars. The first draw sees 17 rows and 6 columns. Both counts are 6 in the field. Five new pairs leave 12 rows and one column. Both counts are now 1. The process only needs the draws within this budget.

## 5.2  Order independence and restriction

**Lemma 6.** Any two successive queries commute as operators on tests of the terminal state.

**Proof.** A locked endpoint remains locked. Two distinct free rows sum over ordered pairs of distinct columns. Exchanging the sums and reversing the two updates gives identical final grids, free sets and denominators. The same holds for two columns.

For a free row *i* and free column *j*, isolate the choice of the pair (*i*, *j*). It has weight 1/*r* in either order, and the second query then does nothing. Every other branch chooses a free *b* ≠ *j* and a free *a* ≠ *i*, makes pairs (*i*, *b*) and (*a*, *j*), and has weight 1/[*r*(*r* − 1)]. Reversing their order preserves the state and weight. ∎

Move any subquery *T* to the front by adjacent exchanges. Later steps cannot change its locked entries. Their averages preserve constants, so every test on *T* has its original value after averaging the suffix. This is compatibility. No global perfect matching is needed.

~ Draw.lean   §   mixed_comm   ·   perm   ·   Matching.lean   §   matchingAtlas

---

# From local evaluations to all rounds

A deduction can contain summands on many different sets. Its union of variables may be the whole formula. To justify evaluating the sum we extend the compatible evaluations to a single additive map on functions of Boolean words.

## 6.1  Gluing without positivity

**Lemma 7.** Suppose a finite downward-closed family of star sets has compatible evaluations on words, where a set sees the bits owned by its stars. Then one additive, constant-preserving evaluation agrees with each local evaluation on the functions it sees.

**Proof.** On the empty family take any normalized evaluation, for instance evaluation at the zero word. Otherwise remove a largest member *S* and use induction to obtain *N* on the rest. Let π<sub>S</sub> set all bits owned outside *S* to zero. For any function *f*, define

> *N*′(*f*) = *N*(*f*) + *L*<sub>S</sub>(*f* ∘ π<sub>S</sub>) − *N*(*f* ∘ π<sub>S</sub>).   (6)

This map is additive and preserves constants. On functions reading *S* the first and last terms cancel. If *f* reads another member *T*, the masked function reads *S* ∩ *T*, still in the smaller family. Compatibility and induction make the last two terms cancel. ∎

Apply this lemma to all star sets of size at most *d* + 1 after composing Boolean tests with the decoder. Agreement of grids on a star set implies agreement of decoded bits owned there. This gives the required compatibility.

## 6.2  The induction on bans

Assume admissible patterns have survived *r* rounds. Take an admissible output of size at most *d* and a proposed deduction against it. Use its witnessing grid and construct the preceding evaluation in the field of that deduction. The evaluation of the sum equals its nonzero value on the pin, since the sum reads only the output bits.

Each original-clause term evaluates to zero. Query its at most *d* owners together with the clause’s controlling star. Correctness there forces the clause to hold. For an earlier-ban term, query just its owners. Every subpattern on the term’s coordinates is then admissible, so induction forces that term to vanish as well. Additivity gives a contradiction.

Initially no pattern is banned. The empty pattern is admissible using any grid. This proves the lower bound in Theorem 1 over all choices of fields and all finite numbers of rounds. The extra controller query accounts for the +1 in the query budget.

The key point for field changes is that admissibility only refers to grids over ℤ/*p*²ℤ. We can therefore construct the evaluation anew in each chosen field while maintaining exactly the same class of surviving patterns.

~ Local.lean   §   glue   ·   Transfer.lean   §   Encoding.survives   ·   field_barrier

---

# Recovering the second base-p digit

## 7.1  A converse for any strict formula

**Theorem 8.** Let *p* be prime. Any strict 3-CNF admitting (1) has a one-round direct span refutation over the field of *p* elements at support at most 3*p*.

**Proof.** Represent each coefficient by an integer from 0 through *p*² − 1 and make that many distinctly labelled copies of its clause. For a word *w*, let *L* count copies of failed clauses. Equation (1) says *L* ≡ *p* modulo *p*². In particular the second base-*p* digit of *L* is one. Lucas’s congruence [5] gives

> binom(*L*, *p*)  ≡  ⌊*L* / *p*⌋  ≡  1   (mod *p*).   (7)

Sum over every *p*-element subset of labelled copies, giving each the indicator that all its clauses fail. Exactly binom(*L*, *p*) subsets contribute. Thus the sum is the constant one and excludes the empty pattern.

Each indicator reads at most 3*p* bits. Designate any one clause in the subset. If the failures conflict, take coefficient zero. Otherwise fix a common failing word. The indicator is the designated failure times the pattern of that word on the other variables in the union, excluding the designated clause’s three. This is a direct term even with overlap charged twice. ∎

Applying Theorem 8 to the compiled identity and Lemma 3 to the lower bound completes Theorem 1. This proof controls support. If there are *L*₀ copies, the displayed construction can enumerate binom(*L*₀, *p*) terms.

## 7.2  Reading the bounds

| Prime p | Proved lower bound | Sufficient width | Clause ceiling B |
| 5 | 2 | 15 | 62,304 |
| 11 | 5 | 33 | 474,368 |
| 101 | 50 | 303 | 83,366,640 |

These entries evaluate the formulas in Theorem 1. The first column of widths is a lower bound and the second an upper bound. For *p* = 5 the lower bound is weaker than the elementary three-bit cost of a clause. At *p* = 101 even 49-bit summands cannot refute the constructed instance. The size figures are ceilings, independent of any measurements from a SAT solver.

~ Upper.lean   §   digit   ·   choose_identity   ·   Span.lean   §   copies_term   ·   one_round

---

# A bound in terms of the formula size

## 7.3  Full support is complete

**Lemma 9.** Every finite unsatisfiable strict 3-CNF has a one-round direct refutation at support |*V*| over the two-element field.

**Proof.** For every word *w*, choose a clause that fails at *w*. Multiply that failure by the indicator fixing all bits outside the clause to their values in *w*. The three bits in the clause and the remaining |*V*| − 3 bits are disjoint. The product is exactly the indicator of the single word *w*. Summing these indicators over all words gives the constant one. ∎

This establishes completeness if support can grow all the way to the number of variables. The construction uses 2<super>|V|</super> terms. The lemma also prevents an unbounded width lower bound from being an artifact of applying a large parameter to a small formula.

## 7.4  Eliminating the prime

Count size by *N* = |*V*| + |Φ|. This is a count of variables and clauses, without charging for the binary length of their names.

**Corollary 10.** For every size threshold there is a larger unsatisfiable strict 3-CNF for which every semantic refutation of support *d* satisfies

> *N*  ≤  25,920 *d*² [ ⌊log₂(18*N*²)⌋ + 1 ].   (8)

In particular both rules require Ω(√(*N* / log *N*)) support along an unbounded sequence of formula sizes.

**Proof.** Given a threshold *t*, choose a prime *p* ≥ 2*t* + 5 and take the formula of Theorem 1. For every successful width *d*, the lower bound gives *p* ≤ 2*d* + 2. By Lemmas 3 and 9 this also holds for *d* = |*V*|. Hence *N* ≥ |*V*| > *t*. Both widths are at least two, so *p* ≤ 3*d* and *p* ≤ 3*N*.

For the size ceiling, substitute *n* ≤ 2*p*, *m* ≤ *p* and 17*k* + 4 ≤ 21*k* into *B*. This gives

> *N* ≤ 4*B* ≤ 2,688 *p*²*k* + 192 *pk* ≤ 2,880 *p*²*k*.

Use *p* ≤ 3*d* in the quadratic factor and *p* ≤ 3*N* in the definition of *k*. This proves (8). Taking square roots gives the stated asymptotic lower bound, and Lemma 3 transfers it to direct refutations. ∎

The formal theorem checks the threshold quantifier and inequality (8). The asymptotic notation is a consequence of that inequality. The bound applies to support throughout a proof and does not measure the time taken to find one.

~ Size.lean   §   Span.exhaustive   ·   ceiling   ·   size_lower_bound

---

# Scope and relation to earlier work

## 8.1  Which part of the research survives?

The project note [7] proposes an existential separation at support ⌊*p* / 100⌋. Theorem 1 proves this statement with a stronger range for a different witness family. The note splits stars into cycles of ports. Here each arithmetic wire has one whole row or column as owner. That choice permits the simple correction of two margins in Lemma 5 and limits the cost of checking any clause to one additional star.

The existence proof uses equality of functions as wire identity and classical choices of owners. It supplies a finite bound on the resulting Boolean instance. It gives no efficient algorithm to compute these names. It also makes no assertion about the particular formulas, measurements or Python programs in [7]. In both constructions the ring contradiction uses the nonzero, nonunit constant *p*. Requiring a unit on the right of (1) would change the question.

## 8.2  Nearby results

Buss, Grigoriev, Impagliazzo and Pitassi [1] prove degree separations for polynomial calculus in different characteristics. Their model can use derived polynomials as intermediates. Here a field can change at each deduction and the information passed on consists of forbidden local patterns. One cannot infer a general polynomial-calculus degree lower bound from Lemma 3.

Barto, Hadek and Zhuk [2] study the level needed by an affine relaxation over the prime field for equations modulo *p*². Gkantzounis [3, Theorem 3.1] gives the exact height *p* for this coefficient change in a saturated hierarchy. In particular [3, Lemma A.9] uses the same part sizes and reciprocal falling factorials as the matching argument here. Peng and Wu [4, Theorem 3.2] give a factor *p* for a related change of coefficients in pinned fixed points at modulus *p*².

These results make priority claims about the matching weights or the linear factor unwarranted. The comparison here puts two explicit local deduction rules, all field choices, a strict Boolean encoding, its clause count and a matching order of growth in one checked argument. Whether that combination is new requires further comparison with the literature. The recent preprints are context only. No theorem from them is an axiom in the proof.

## 8.3  Implications for P versus NP

A fixed support bound would have been one way to restrict the search for refutations. The counterexamples eliminate that route for these rules. They leave open the effects of global intermediate equations, other coefficient rings, different proof systems and arbitrary algorithms. Neither direction of P versus NP follows.

~ Scope   §   Local support, coefficient choices and proof strength

---

# Verification and references

## 9  Reproducing the argument

The project pins Lean 4.35.0 and mathlib v4.35.0. From the artifact root with the pinned toolchain on the search path, run the command below. The Python wrapper uses only the standard library. Source files and a captured transcript accompany this paper.

> python verify.py --cache --fresh --second

| Claim | Declaration in namespace PlatosKey |
| Semantic separation and size | primeSquare |
| Direct rule and original cutoff | Span.note |
| No uniform finite cutoff | no_fixed_cutoff |
| Width in terms of size | size_lower_bound |
| Transfer for any valid encoding | field_barrier |
| One round for any identity (1) | Span.one_round |

The axiom audit covers fifteen declarations. Each uses only propositional extensionality, classical choice and quotient soundness. Lean’s kernel replays the import closure in an empty environment. Nanoda separately checks the exported declarations and their dependencies under the same axiom policy [6]. Verification establishes the formal statements. Their interpretation, the historical comparison and the informal asymptotic consequences remain subject to human review.

## References

[1] S. Buss, D. Grigoriev, R. Impagliazzo and T. Pitassi. [Linear gaps between degrees for the polynomial calculus modulo distinct primes](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf). Journal of Computer and System Sciences 62(2), 2001.

[2] L. Barto, M. Hadek and D. Zhuk. [Toward a uniform algorithm and uniform reduction for constraint problems](https://arxiv.org/abs/2604.06335). arXiv:2604.06335, 2026.

[3] A. Gkantzounis. [Affine hierarchies: Exact coefficient heights and algebraic completeness](https://doi.org/10.5281/zenodo.24368757). Zenodo preprint, 19 November 2026. Theorem 3.1 and Lemma A.9.

[4] Q. Peng and P. Wu. [A prime-field rank logic dichotomy for finite-template CSPs](https://hexagonmath.org/pdf/2612.00515v3#page=6). Preprint, 5 December 2026. Theorem 3.2.

[5] Mathlib contributors. [Lucas’s theorem for binomial coefficients](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/Data/Nat/Choose/Lucas.lean). Mathlib.Data.Nat.Choose.Lucas, v4.35.0.

[6] Lean contributors. [Validating proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/). Lean Language Reference. See also [Nanoda](https://github.com/ammkrn/nanoda_lib), an external type checker.

[7] C. Christensen. Where a prime square sees more than every field, and Integer identities for the original neuron violations. Unpublished mathematical notes, 2026.

~ Prepared for independent review   ·   Formalized in Lean 4   ·   13 December 2026
