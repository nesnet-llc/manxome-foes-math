# A size lower bound for clause learning with modular deductions

**Chris Christensen**    ·    AI-assisted research manuscript    ·    [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Abstract

Can a fixed algebraic degree suffice for short refutations of every unsatisfiable strict 3-CNF if one can change moduli, split on Boolean variables and share learned clauses? We give a negative answer for a calculus in which each learned clause may use an arbitrarily long algebraic proof under the assignment falsifying that clause. Earlier clauses of any width remain available. Even counting only distinct learned clauses, a family of pigeonhole formulas requires exponentially many in the number of holes.

The proof combines a cancellation lemma for functions on partial injections with a counting argument for clauses. It works over arbitrary commutative rings with identity. We verify the proof rules, the encoding, the quantitative bound and the negation of polynomial boundedness in Lean 4.

## 1   Main theorem

Write *N* for variables plus input clauses. A strict clause has three distinct variables. The degree *D* is the total degree of a multilinear function on the Boolean cube. For the rules in §2, let *S* be the number of distinct learned clauses, including the empty clause. Neither references to earlier lines nor arithmetic operations contribute to *S*.

**Theorem 1 (uniform lower bound).** For every integer *k* ≥ 1 there exists an unsatisfiable strict 3-CNF Φ<sub>k</sub> such that

> *k* ≤ *N*,      *N* + 1 ≤ 2<super>34</super> *k*³,      *D*² ≤ 5*k*   implies   *S* ≥ 2<super>k</super>.    (1)

The same input works simultaneously for all degrees in this range. In particular, at any fixed degree the logarithm of proof size on this family grows at least as fast as a constant times *N*<super>1/3</super>. No constants *D*, *A*, *r* give a bound *A*(*N* + 1)<super>r</super> on all unsatisfiable inputs. The system is complete for *D* ≥ 1.

**Scope.** Shared Boolean conclusions are clauses over the input bits. Dense polynomial equations can be reused in compatible contexts. The theorem allows no general rule for branching on dense modular equations or introducing new circuit variables. These choices specify the proof language and are essential to interpreting the result.

**Proof strategy.** If each learned clause could be justified by a small group of pigeons, then so could the empty clause. A projection lemma shows when modular calculations preserve such justifications. Clauses that escape the lemma have many satisfying pigeon–hole pairs. Repeatedly fixing one pair then removes a constant fraction of those clauses, which forces a large proof.

~ Research draft for independent review   /   Formalized in Lean 4

---

# 2   Proof rules and cost

**Clause memory.** Represent a clause by a block *C* = (*T*, σ), where *T* is a set of bits and σ gives a Boolean value to each. Write hit(*C*, *w*) if *w* agrees with σ on *T*. This is the event that the clause fails. For example, (*x* ∨ ¬*y*) fails at (*x*, *y*) = (0, 1). The empty clause fails on every word. A block is known if it is an input or an earlier learned clause.

**Learning.** Fix a target block *C*. Work under hit(*C*, *w*). An equation is a function *f* from full Boolean words to a commutative ring with identity, interpreted as *f* = 0. Rings can differ between equations. A function is local to *U* if it reads only bits in *U*. It is low of degree *D* if it is a finite sum of functions each local to at most *D* bits. On Boolean inputs this is equivalent to multilinear degree at most *D*. Expand a local truth table in point indicators for one direction and use monomials for the other.

**Seed.** Choose one known block *B* and a function *f* local to at most *D* bits. Admit the equation if for every word *w*,

> hit(*C*, *w*) and *f*(*w*) ≠ 0    imply    hit(*B*, *w*).    (2)

The witness *B* is fixed for that seed. Choosing the violated clause afresh at each word would trivialize proof size. The seed 1 alone could then certify any unsatisfiable input.

**Algebra.** Add derived functions over the same ring. Multiply a derived function *f* by any low function *g* when the product *fg* is also low of degree *D*. All equalities are on the full cube, even though the target assignment is available in (2). Multipliers may be dense sums. Premises are never consumed.

**Transfer.** Apply any zero-preserving additive map between the underlying additive groups. Also, given *f* = 0, infer *g* = 0 over any ring if both functions are local to a common set of at most *D* bits and *f*(*w*) = 0 implies *g*(*w*) = 0 for every *w*. This permits arbitrary local changes of modulus, including composite moduli.

**One example of transfer.** If a derived function of *x* and *y* equals 2 modulo six at (1, 0), it excludes that pair. One may infer *x*(1 − *y*) = 0 modulo three, provided *D* ≥ 2. The nonzero value need not be invertible. A nonlinear test on an equation with thousands of inputs requires separate justification.

**Discharge.** Deriving a nonzero constant learns *C*. Add it to memory. A refutation learns the empty clause. The cost ignores repeated copies, irrelevant pattern bits and all work inside each discharge. This generous cost makes a lower bound apply to any explicit implementation of these rules.

~ System.lean   /   Derive, Learn, Run and Refutes

---

# 3   Boolean reasoning and earlier certificates

**Proposition 2 (soundness and completeness).** Any refutation implies unsatisfiability. For *D* ≥ 1 every unsatisfiable finite input has a refutation.

*Proof.* Suppose a word satisfies all known clauses and fails the target. Every seed vanishes at that word by (2). All subsequent rules preserve zero, so a nonzero constant cannot be obtained. Induction over learned blocks proves soundness.

To weaken a known clause, use constant 1 under an assignment already falsifying it. For resolution on bit *v*, assume that the target fails. If the choice *v* = 0 forces the first parent to fail, use the seed 1 − *v*. If *v* = 1 forces the second parent to fail, use *v*. Their sum is 1. This covers ordinary resolution even if the parents omit some target literals. At a full assignment of an unsatisfiable input some clause fails. Learn the full block by weakening. Recursively process both settings of each unset bit, retaining all prior lines, then resolve. The root is the empty clause. □

**Reuse.** The inner derivation is inductively presented. A previously derived equation can be cited whenever the new known set contains the old one and the new target assignment implies the old target assignment. Induction preserves each seed witness and every other step. Unfolding shared algebraic derivations costs nothing here. A known clause can also be used in an unrelated context through a new seed. No tree-size estimate enters the proof.

## Relation to the integer certificate system

Let *F*<sub>B</sub> be the indicator of a failed strict input clause. A direct certificate with multiplier degree *d* is a sum of terms *a x*<super>U</super>*F*<sub>B</sub> with |*U*| ≤ *d*. Every term reads at most *d* + 3 variables and is a seed under any target. A nonzero constant sum learns the empty clause in a single step. The Lean bridge also handles nonconstant sums.

**Proposition 3 (separation).** For each *d* there is an input resisting every direct degree-*d* modular certificate but admitting at most three learned clauses at total degree five.

*Proof.* The companion construction [1] supplies sums equal to 1 − *z* modulo two and *z* modulo three, with multiplier degree two. Under each corresponding forbidden bit value the sum is 1. Add the complementary indicator, zero under the assumption, to make the identity constant on the full cube. Learn the two unit clauses and resolve. □

~ System.lean and Bridge.lean   /   sound, complete, reuse, span and separation

---

# 4   A shared deduction in four lines

Use bits *x*, *y*, *z*, *t*. For each pair (*a*, *b*) in {0,1}² introduce the two strict clauses specified by their respective forbidden patterns

> *L*<sub>ab</sub>   on (*x*, *y*, *z*) at (0, *a*, *b*),      *R*<sub>ab</sub>   on (*x*, *t*, *z*) at (1, *a*, *b*).

Thus there are eight clauses. In line A, assume *x* = 0. For each left clause use the indicator [*y* = *a*][*z* = *b*]. These four degree-two seeds sum to 1 modulo two on the entire cube. Discharge the assumption, learning *x* = 1.

<!-- graph -->

**Figure 1.** Both outgoing edges of A refer to the same stored clause. Labels give the Boolean conclusions after discharge. B and C use different coefficient rings.

In line B, assume *t* = 0. Use [*x* = 0] from A and the two indicators [*x* = 1][*z* = *b*] from *R*<sub>0b</sub>. For every word exactly one of these three indicators equals 1. The sum is 1 modulo three, and the learned clause is *t* = 1.

In line C, assume *t* = 1. Reuse A and take the two right clauses indexed by 1 and *b*. The same partition gives 1 modulo six. Learn *t* = 0. Finally use the two units in a resolution step under the empty assignment.

| Line | Assumption | Prior learned lines |
| --- | --- | --- |
| A | *x* = 0 | None |
| B | *t* = 0 | A |
| C | *t* = 1 | A |
| D | Empty | B and C |

The example demonstrates reuse and ring changes. It makes no minimality claim. The Lean proof constructs all four steps. A separate Python check evaluates every conditional seed sum and tests the eight clauses on all sixteen words.

~ Example.lean   /   first, branch and shared

---

# 5   A strict pigeonhole encoding

Take *m* + 1 pigeons and *m* holes numbered from 0. For each pigeon *i*, introduce boundary bits *e*<sub>ij</sub> for 0 ≤ *j* ≤ *m* and occupancy bits *u*<sub>ih</sub> for 0 ≤ *h* < *m*. Add two bits for padding. Require both endpoints, a witness for each upward transition and pairwise exclusion.

> *e*<sub>i0</sub> = 0,      *e*<sub>im</sub> = 1,      (¬*e*<sub>ih</sub> ∧ *e*<sub>i,h+1</sub>) → *u*<sub>ih</sub>.    (3)

> *u*<sub>ih</sub> ∧ *u*<sub>jh</sub>  →  *i* = *j*.    (4)

**Unsatisfiability.** If no occupancy bit in row *i* is true, (3) propagates zero all the way to the final boundary, a contradiction. Choose a true occupancy in each row. By (4) this injects *m* + 1 pigeons into *m* holes. There is no need to enforce monotonicity or uniqueness within a row.

**Local views.** A full map *x* from pigeons to holes supplies the word

> *e*<sub>ij</sub> = [*x*(*i*) < *j*],      *u*<sub>ih</sub> = [*x*(*i*) = *h*].    (5)

<!-- row -->

**Figure 2.** With four holes, the displayed row assigns hole 2. The transition occurs between boundaries 2 and 3. Each bit is read from one pigeon. Padding bits can be constant with any fixed owner.

**Compilation.** Each test reads at most three variables. Extend its scope to three distinct bits and forbid every failing assignment there. This uses at most eight strict clauses per test and preserves satisfaction. In particular every compiled clause has a set of at most three pigeons such that any map injective on that set makes the clause true. For (3) take the empty set, for (4) take the two row indices. This property is called Encodes in Lean.

There are (*m* + 1)(2*m* + 1) + 2 bits and at most (*m* + 1)(2 + *m* + (*m* + 1)*m*) tests. The final count includes ordered pairs and the harmless diagonal. The executable generator omits repeated and tautological tests. For each binary test it adds a padding literal in both signs. For a unary test it uses all four signs of two padding bits. This produces exactly (*m* + 1)(8 + *m* + *m*²) strict clauses. The formal bound allows any choice of padding that meets the compilation rule.

~ PHP.lean   /   compile, legal_rule, impossible and instance_exists

---

# 6   Local obstructions on partial injections

We next isolate the algebraic part of the proof. Write *P* for a finite set of pigeons, *H* for a nonempty finite set of holes and *L*<sub>i</sub> ⊆ *H* for the list of values allowed at *i*. Our functions have domain the **full** product of all maps *x* from *P* to *H* and codomain an arbitrary commutative ring. Every equality of functions below holds on this product. A pigeon is a single coordinate even when it owns many Boolean bits.

A map is legal on *S* ⊆ *P* if its values on *S* are pairwise distinct and each belongs to its list. A function on *S* means one that reads only *S*. Call it null on *S* if it vanishes on every map legal there. Let Bad(*d*) be sums of such null functions on sets of size at most *d*. Let Low(*d*) be the analogous class without the vanishing requirement.

**Example.** The indicator [*x*(*i*) = *x*(*j*)] is null on {*i*, *j*} for distinct pigeons. The indicator [*x*(*i*) ∉ *L*<sub>i</sub>] is null on {*i*}. Their sum belongs to Bad(2). When there are more pigeons than holes, no globally legal point exists. Evaluating the sum at a single global solution is therefore unavailable.

## The cancellation problem

A modular calculation can sum many null functions and produce a result with much smaller support. The resulting expression may use coordinates outside its true support. We need to remove those coordinates while keeping each summand null.

**Lemma 4 (projection).** Suppose every list has at least *d*(*d* + 1) elements. Let A be any downward closed family of pigeon sets. If *f* belongs to Bad(*d*) and also has an expression as a sum of functions on sets in A, then it has such an expression with every summand null on its own set.

Two consequences will be used. Taking A to consist of sets of cardinality at most *r* allows shrinking a degree bound. Taking A to consist of subsets of *S* shows that any *S*-local member of Bad(*d*) is null on *S*. In particular a constant in Bad(*d*) is zero, since the empty assignment is legal.

The proof in §§7–9 uses subtraction and finite sums. No averaging, ordering, division, or assumption on the characteristic is needed. The quantitative loss in the list size comes from reserving values during induction.

**Why multiplication matters.** Without the product rule, one only needs to recognize local outputs after adding terms. With reuse, the next multiplication could increase the support budget again. Projection restores the original budget after each permitted product, so the number of times an equation is reused never enters the estimate.

~ Local.lean and Project.lean   /   Legal, Null, Low, Bad and project

---

# 7   Eliminating a full support

**Lemma 5 (one support).** Let |*S*| = *s*. Suppose |*L*<sub>i</sub>| ≥ *s*(*s* + 1) for every *i* in *S*. Suppose *f* is on *S*, is null there, and can be expressed as a sum of terms each missing some coordinate of *S*. Those terms may depend on coordinates outside *S*. Then *f* is a sum of functions on proper subsets of *S*, each null on its own subset.

The distinction between the hypothesis and conclusion is important. The first expression can use arbitrary functions whose supports omit at least one member of *S*. The new expression lies entirely inside *S* and respects every list and collision constraint on the smaller supports.

## Private values

First suppose each *i* in *S* has a private value *a*<sub>i</sub> in its list which appears in no other list in *S*. For a function *g* define *R*<sub>i</sub>*g* by replacing the input at *i* with that private value. Put

> Δ<sub>i</sub>*g* = *g* − *R*<sub>i</sub>*g*,      Δ<sub>S</sub> = product of the Δ<sub>i</sub> over *i* in *S*.    (6)

Choose any order for this product. Each difference preserves independence from a missing coordinate. When the difference at the missing coordinate is reached the term becomes zero. By additivity Δ<sub>S</sub>*f* = 0, even when the summands witnessing the hypothesis have variables outside *S*.

If *g* is on *S* and null there, then *R*<sub>i</sub>*g* is on *S* with *i* removed and is null on this smaller support. Indeed a legal assignment of the remaining pigeons extends by giving *i* its private value. In particular Δ<sub>i</sub>*g* is again null on *S*.

Apply these differences in order starting with *f*. Each step subtracts a term null on a proper subset. The final remainder is Δ<sub>S</sub>*f* = 0. Summing the subtracted terms proves the desired representation. For *S* empty, the hypothesis on the missing coordinates already forces *f* = 0.

## Obtaining the private values

For general lists first choose distinct values *a*<sub>i</sub> greedily. This is possible since each list has at least *s* elements. Remove the values chosen by other pigeons from each list. The resulting lists have private values, and shrinking the lists preserves nullity. We must now enlarge the lists again while retaining a valid decomposition.

~ Local.lean   /   diff_absent, Miss.diff_eq, legal_fix and private_drop

---

# 8   Restoring the deleted list entries

Continue the proof of Lemma 5 by strong induction on *s*. The private-value construction supplies an initial decomposition. Restore each removed pair (*i*, *c*) in turn. Denote the current lists by *L* and the enlarged lists by *M*. We explain one restoration in full.

**Step 1. Separate the slice.** Keep every summand whose support omits *i*. Replace each remaining summand *h* by [*x*(*i*) ≠ *c*] *h*. These modified terms are null under *M*. If the newly admitted entry is used they vanish. Otherwise the old nullity applies. Let *g* be the sum of kept and modified terms. Then on the full product

> *f*(*x*) = *g*(*x*) + [*x*(*i*) = *c*] *v*(*x*).    (7)

Here *v* is the sum of the affected original terms with *i* set to *c*. It reads only *T* = *S* with *i* removed. Every summand of *v* misses a member of *T*, because its original support was proper in *S* and contained *i*.

**Step 2. Apply the smaller induction.** Delete the hole *c* from every list *M*<sub>j</sub> on *T*. Under these reduced lists, a legal assignment on *T* extends to a legal assignment on *S* by setting *i* to *c*. Both *f* and *g* vanish on this extension. For *f*, use nullity under the original full lists. For *g*, use the nullity just proved. Equation (7) therefore gives *v* = 0 on legal assignments of *T*.

Each original list lost at most *s* − 1 private values and may lose *c* once more. It still has at least

> *s*(*s* + 1) − (*s* − 1) − 1 = *s*² ≥ (*s* − 1)*s*    (8)

entries. The induction hypothesis decomposes *v* into null functions on proper subsets of *T* for these reduced lists.

For example, if *S* = {1, 2, 3} and the restored pair is (1, *c*), the affected summands can read {1, 2}, {1, 3}, or {1} before slicing. After slicing, *v* is a sum of a function of 2, a function of 3 and a constant. Neither of the two remaining pigeons can use *c* on the legal assignments relevant to this slice.

**Step 3. Lift the correction.** Multiply each new term by [*x*(*i*) = *c*]. Adding *i* to a proper subset of *T* gives a proper subset of *S*. On a legal assignment of this enlarged support, either the indicator is zero or no other pigeon can use *c*. In the second case nullity on the reduced lists applies. These are exactly the missing corrections in (7).

Every restoration preserves the conclusion for the enlarged lists. Restoring all entries proves Lemma 5. □

~ Restore.lean   /   extend, peel, liftSlice and drop

---

# 9   Projection and the modular invariant

**Proof of Lemma 4.** Keep a downward closed set of allowed supports, initially all sets of size at most *d* together with A. Pick an inclusion-maximal allowed support *S* outside A. No set in A contains *S*. Group every obstruction summand on exactly *S* into *g*, leaving a remainder *u*.

The function *g* is on *S* and null there. Every term of the remainder misses a coordinate of *S*, by maximality. So does every term of the given expression for *f* on A. Consequently *g* = *f* − *u* meets the missing-coordinate hypothesis of Lemma 5. Replace *g* by null terms on proper subsets of *S* and delete *S* from the allowed family. Downward closure is preserved. There are finitely many supports, so the process ends with the required expression. □

## Testing a proposed learning step

Use a view *E* that reads each Boolean bit from one pigeon. A test for target *C* consists of lists and a view with the following property. For every known block *B*, every pigeon set *T* of size at most *D* and every legal assignment *x* there, there exists a full Boolean word *w* satisfying all three conditions

> hit(*C*, *w*),      ¬hit(*B*, *w*),      *w* agrees with *E*(*x*) on bits owned by *T*.    (9)

The extension in (9) may depend on *B*. Simultaneously satisfying all known clauses is unnecessary. The order of quantifiers is crucial. Fix a seed first, take its particular witness clause, and then find a word preserving that seed’s inputs. Neither its degree nor the number of summands in another equation affects this choice.

**Lemma 6.** If each list has size at least 2*D*(2*D* + 1), a test rules out learning *C*.

*Proof.* After substitution by *E*, each equation lies in Bad(*D*). A seed sees at most *D* owners. A nonzero value on a legal assignment would persist in (9), contradicting (2). Sums and additive maps preserve the null decomposition term by term. A product first belongs to Bad(2*D*) by multiplying each null term by each local multiplier term. The substituted product belongs to Low(*D*) since a bit has only one owner. Lemma 4 shrinks the decomposition back to Bad(*D*).

For a local transfer, apply Lemma 4 to the common owner set. The source equation vanishes on every legal assignment there. The target therefore vanishes there as well and supplies a single null term. Finally a constant in Bad(*D*) is zero by projection to the empty set. □

~ Project.lean and Invariant.lean   /   Bad.shrink, Bad.localize, invariant and no_learn

---

# 10   A clause that survives a partial matching

Put *m* = 16*b* with *b* ≥ 1. Fix an injection of the pigeons in a set *U* into the holes, |*U*| ≤ *b*. Assume *D* ≤ *b* and 2*D*(2*D* + 1) ≤ *b*. A hole is a way for pigeon *i* to satisfy a clause if the view (5) makes some literal owned by *i* true there. A clause is killed if a fixed pigeon already satisfies such a literal.

Call a pigeon heavy for a clause if it has at least 4*b* ways to satisfy it. Call the clause wide if at least 4*b* pigeons are heavy. Both definitions use the original holes, independent of the partial matching.

**Lemma 7.** In any refutation at least one learned clause is wide and survives the matching.

*Proof.* A clause has a core if there is a set *S* of at most 4*b* pigeons such that every full map agreeing with the matching and injective on *U* ∪ *S* makes it true. Input clauses have cores by §5. Killed clauses have the empty core.

Suppose every wide learned clause is killed. Work in learning order. Consider a remaining clause *C* with heavy set *A*, |*A*| < 4*b*. We show *A* is a core. Otherwise fix a map making *C* false that extends the matching and is injective on *T* = *U* ∪ *A*. Freeze the values on *T* in a new view *E*. Every unfrozen pigeon retains as its list all holes except those used on *T* and those satisfying any of its literals of *C*. A frozen pigeon can use the list of all holes unused on *T*, since *E* ignores its input. Each list has at least

> 16*b* − 5*b* − 4*b* = 7*b*   holes.    (10)

To verify (9), take one earlier clause with core *S* and any legal assignment on at most *D* pigeons. Extend that assignment in the lists to include *S*. At most *D* + 4*b* ≤ 5*b* pigeons are involved, so a greedy extension works. Give every other pigeon an arbitrary listed value, then use the frozen values on *T*.

This map is injective on *U* ∪ *S* because unfrozen values avoid the frozen holes. The known clause holds by its core. Every literal of *C* is false, and the initially observed bits agree with *E*. Lemma 6 excludes this learning step. Thus every learned clause has a core. The empty clause cannot have one, since the matching extends to any such core. □

**Where sharing enters.** The core for each earlier clause is fixed for the chosen matching. Testing a new clause can call on that same core many times. Different calls may extend a partial injection differently. Thus the induction requires no assumption about how many descendants a line has or which other branches use it.

~ Core.lean   /   ways, heavy, core_step and bottleneck

---

# 11   Counting distinct learned clauses

**Lemma 8 (progress).** For a matching of at most *b* pigeons let *M* be the number of surviving wide learned clauses. If *M* > 0, some unused pigeon and unused hole kill at least *M*/32 of them.

*Proof.* Count triples (*C*, *i*, *h*) such that *C* is a surviving wide clause and assigning unused pigeon *i* to unused hole *h* satisfies one of its literals. Each *C* contributes at least 3*b* unused heavy pigeons. For each of these, at least 3*b* satisfying holes are unused. There are at most (16*b* + 1)16*b* ≤ 272*b*² pairs in total. Consequently the average number of clauses killed per available pair is at least

> (3*b*)² *M* / (272*b*²) = 9*M* / 272 ≥ *M* / 32.    (11)

A pair at least as good as the average exists. The Lean argument clears the denominators and uses only natural numbers. □

**Proposition 9 (counting).** Under the hypotheses of Lemma 7 the number of learned clauses satisfies 32<super>b</super> ≤ 31<super>b</super>*S*.

*Proof.* At every node of the following process the matching is arbitrary. Lemma 7 ensures the set of surviving wide clauses is nonempty. Use Lemma 8 to extend the matching by one pair, decreasing the count by a factor of at least 32/31. Existing satisfied literals stay satisfied. After *b* extensions at least one clause still survives. Hence

> 1 ≤ (31/32)<super>b</super> *S*.    (12)

The count is on the final set of clauses and ignores the number of references to each one. It applies to a directed acyclic derivation in any topological order. □

## Canonical clauses

In the Lean implementation a block uses a finite scope and a full word. Word entries outside the scope do not change the clause. Replacing every such entry by false preserves the hit predicate. Normalize every learned block and every reference to one. Induction on inner proofs and then on the learning sequence proves that the image of the final memory is still a valid refutation. Counting this image gives (12) even when all duplicate representations are merged.

Inputs need no charge. If a learned copy of an input is counted as a learned line, omitting that copy and citing the input instead preserves every seed. No blow-up from unfolding shared subproofs is used in (12).

~ Count.lean and Canonical.lean   /   incidence, count, exponential and normalized

---

# 12   No polynomial upper bound

**Proof of Theorem 1.** Set *b* = 32*k* and *m* = 16*b* = 512*k*. If *D*² ≤ 5*k*, then *D* ≤ *D*² and

> 2*D*(2*D* + 1) = 4*D*² + 2*D* ≤ 30*k* ≤ *b*.    (13)

The conditions of Lemma 7 hold. Since 32<super>32</super> ≥ 2 · 31<super>32</super>, Proposition 9 gives *S* ≥ 2<super>k</super>. The strict instance of §5 is independent of *D*. Its variables alone number at least *k*. The bound of eight clauses per test gives

> *N* + 1 ≤ 8*m*³ + 26*m*² + 35*m* + 20 ≤ 89*m*³ ≤ 2<super>34</super>*k*³.    (14)

Thus *k* ≥ ((*N* + 1)/2<super>34</super>)<super>1/3</super>. This proves (1) and its stated asymptotic consequence. □

**Corollary 10.** For every *D*, *A*, *r* and threshold *n* there is an unsatisfiable strict 3-CNF of size *N* > *n* for which every degree-*D* refutation has more than *A*(*N* + 1)<super>r</super> distinct learned clauses.

*Proof.* Choose an integer *M* at least *n* and *D*². Put *t* = *M* + *A* + 40*r* + 1 and *k* = 2<super>2t</super>. Since *t* < 2<super>t</super>, we have *t*² < *k*. In particular *k* > *M*. The following comparison uses *t* ≥ 1 and *A* + 40*r* ≤ *t*.

> *A* + (34 + 6*t*)*r* ≤ *t*(*A* + 40*r*) ≤ *t*² < *k*.    (15)

Using *A* ≤ 2<super>A</super> and (14), the proposed polynomial is at most 2 raised to the left-hand side of (15), strictly less than 2<super>k</super>. Apply Theorem 1. □

Any fixed polynomial bound is dominated on nonnegative sizes by one of these expressions, using the sum of absolute coefficients rounded up. A usual explicit binary encoding of an indexed three-literal formula costs at most a polynomial in *N*. Thus a polynomial bound in that encoding length would also contradict the corollary. This argument concerns explicit learned clauses. It imposes no restriction on a different language that describes whole collections of consequences implicitly.

## Scale of the bound

| Parameter *k* | Holes | Covered degrees and lower bound |
| --- | --- | --- |
| 5 | 2,560 | *D* ≤ 5 implies *S* ≥ 32 |
| 20 | 10,240 | *D* ≤ 10 implies *S* ≥ 1,048,576 |
| 80 | 40,960 | *D* ≤ 20 implies *S* ≥ 2<super>80</super> |

These are guaranteed bounds from (1). The smallest examples in the executable checks illustrate the encoding only. They lie far below the scales used in this estimate.

~ Main.lean and Canonical.lean   /   family, growth, uniform and no_shared_polynomial

---

# 13   Relation to other proof systems

**Pigeonhole methods.** Haken [2] proved a length lower bound for ordinary resolution. The pseudo-width literature uses heavy pigeons and restrictions to study substantially more general pigeonhole families [3]. The algebraic degree lower bounds of Razborov and of Impagliazzo, Pudlák and Sgall [4] motivate the treatment of partial injections. Our proof uses variable lists, a private-value decomposition and entry-by-entry restoration. The constants trade degree for a short division-free proof. No optimality is claimed.

**What a Boolean line can say.** In resolution over polynomial equations [5], one line can be a disjunction of several dense polynomial equalities. In our system the persistent Boolean line is a disjunction of literals. A global equation on many bits can be used algebraically, subject to the degree restriction, but cannot automatically become a new branching predicate.

Braun [6] studies bit pigeonhole formulas in resolution over parities. Pang [7] obtains a degree–size relation over a single prime field. The present theorem permits changes between rings and counts only learned Boolean clauses. It does not imply a lower bound against unrestricted disjunctions of mixed-modulus equations. No simulation in either direction between these full systems is assumed.

**Implications.** A proof-size obstruction for the calculus in §2 does not separate P from NP or NP from coNP. Allowing arbitrary circuit definitions, permitting global modular tests as pivots or introducing extra reasoning such as integer inequalities would require separate arguments. Existing solver code is outside the formalization.

## References

[1] C. Christensen. *Degree limits of integer certificates for strict 3-SAT*. Companion research manuscript and Lean artifact, 2026. Included in the review archive.

[2] A. Haken. [The intractability of resolution](https://www.sciencedirect.com/science/article/pii/0304397585901446). Theoretical Computer Science, 1985.

[3] S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov. [Exponential resolution lower bounds for weak pigeonhole principle and perfect matching formulas over sparse graphs](https://jakobnordstrom.se/docs/publications/ExponentialResolutionLowerBoundsWPHPandPM_TheoretiCS.pdf). TheoretiCS, 2025.

[4] A. Razborov. [Lower bounds for the polynomial calculus](https://dblp.org/rec/journals/cc/Razborov98.html), 1998. R. Impagliazzo, P. Pudlák and J. Sgall. [Lower bounds for the polynomial calculus and the Groebner basis algorithm](https://eccc.weizmann.ac.il/report/1997/042/). ECCC TR97-042.

[5] E. Khaniki. [On proof complexity of resolution over polynomial calculus](https://eccc.weizmann.ac.il/report/2020/034/revision/3/download/). ECCC TR20-034, revision 3.

[6] K. Braun. [An exponential lower bound for the bit pigeonhole principle in resolution over parities](https://arxiv.org/abs/2609.23015). Preprint, 2026.

[7] S. Pang. [A degree–size relation for resolution over polynomials](https://arxiv.org/abs/2610.00837). Preprint, 2026.

~ References are for context   /   The formal proof imports no external lower bound

---

# 14   Verification and reproduction

The accompanying project pins Lean 4.35.0 and the mathlib revision in its manifest. The main import is PlatosKey.Reuse.Paper. All declarations below are in the PlatosKey.Reuse namespace. Read the definitions of Derive, Learn, Run, cost and Refutes together when assessing the mathematical interpretation.

| Claim in this paper | Principal Lean declarations |
| --- | --- |
| Theorem 1 and Corollary 10 | uniform, no_shared_polynomial |
| Soundness and completeness | sound, resolve, complete |
| Simulations and separation | reuse, span, direct, separation |
| Four-line derivation | Example.shared |
| Strict compilation | compile, PHP.instance_exists |
| Projection and one-support lemmas | project, private_drop, peel, drop |
| Invariance under products | Bad.product, Bad.shrink |
| Learning obstruction | invariant, no_learn, core_step |
| Surviving wide clause | bottleneck |
| Counting and normalization | incidence, count, normalized |
| Numerical comparisons | cubic, exponential, growth |

## Rebuild and check

From the directory containing lean-toolchain, run the command below. The first build needs network access for pinned dependencies and the mathlib cache. The README lists the tools for each check.

> python reuse/verify.py --cache --fresh --second

The reference run audited all 68 named theorems, replayed the imported environment from an empty Lean kernel and exported the designated declarations and their dependencies. Nanoda independently checked 10,894 declarations. The allowed foundational axioms were propext, Classical.choice and Quot.sound. The archive includes the export, a checker configuration, full transcript and file hashes.

**Independent finite checks.** Running python reuse/example.py exhausts the four-variable example and the one- and two-hole encodings. These checks exercise the definitions. The generator, typesetting code and verification scripts are outside the formal proof.

**Research status.** This AI-assisted manuscript and formalization are provided for independent review. Kernel checking establishes the formal statements relative to their definitions. Assessing their scope, originality and significance requires mathematical review.

~ Reproducibility   /   See reuse/README.md for offline proof checking
