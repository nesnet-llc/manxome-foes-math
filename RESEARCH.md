# Research overview

A strict 3-CNF clause here excludes one Boolean pattern on a set of three distinct coordinates. The formulas in the first three lower bounds are unsatisfiable. The fourth construction has exactly one model after counting every auxiliary wire.

## 1. Changing the coefficient domain

[Prime-square certificates](paper/manuscript.md) studies a semantic rule which communicates local forbidden patterns. For each prime p ≥ 5 there is a strict formula whose weighted failure indicators sum to the nonzero constant p modulo p². The local field rule cannot refute it at support d when 2d + 2 < p. A one-round refutation exists at support 3p. The parameter measures local support, with the two scopes charged separately in the direct span rule.

Inspect [the rules](PlatosKey/Transfer.lean), [the separation](PlatosKey/Separation.lean) and [the size conversion](PlatosKey/Size.lean). This comparison allows the field to vary between steps. Its interface communicates local information.

## 2. Charging the multiplier

[Integer certificates](integer/paper/manuscript.md) asks whether one identity formed from original clause failures suffices. For each fixed multiplier degree d, an unsatisfiable formula of size at most 10,560(d + 6)² + 1 has an integer solution to the corresponding moment equations. A solution rules out any nonzero constant target in the direct system. The full-degree converse uses multiplier degree N − 3 on N variables, truncated at zero.

The [bridge to signed local tables](PlatosKey/Integer/Marginals.lean#L194) changes degree d into level d + 3. The worst-case linear bound discussed in the paper's Corollary 12 uses an additional external probabilistic theorem. Its application is explained in the manuscript. The Lean audit covers the stated bridge and explicit family. The external theorem is outside that audit.

## 3. Learning clauses and reusing them

[Modular clause learning](reuse/paper/manuscript.md) permits inner algebraic proofs with local changes of coefficient ring. A contradiction under pins exports a clause which can be used arbitrarily often. The charge is one per distinct learned block. Paper 2's hard instances actually admit very short proofs under these stronger rules. See the [formal comparison](PlatosKey/Reuse/Bridge.lean#L113).

A different family gives a lower bound. For each positive k, one formula of size S satisfying k ≤ S and S + 1 ≤ 2³⁴ k³ needs at least 2ᵏ distinct learned blocks at every total degree D with D² ≤ 5k. [The uniform theorem](PlatosKey/Reuse/Canonical.lean#L52) distinguishes this claim from a general SAT lower bound. The formula size measure counts physical variables and clauses.

## 4. Finding a unique model by a matrix certificate

[Unique-solution readouts](unique/paper/manuscript.md) studies matrix equations B(z(w))F(w) = 0 derived on the Boolean cube. The entries of F have bounded degree and the column is nonzero at the model. The matrix depends on the selected bits z. Acceptance means a nontrivial kernel, whether or not the word extends to a model.

- Along the sequence n = 2¹²⁸ k, with k positive, the degree cap is k. More than 2^(n/2) selected words are accepted. The total number of clauses and physical bits is at most 2⁵² n.
- For every n ≥ 3 · 2¹²⁸, the cap is floor(n / 2¹²⁸). More than 2^floor(n/3) words are accepted, with size at most 2⁵³ n.
- For an injective list of eigenvalues, joint independence forces more coordinates than a [basis of the low-degree signals](PlatosKey/Unique/Compress.lean) could have. At full physical degree a [one-entry signal](PlatosKey/Unique/Full.lean) suffices. Its truth-table derivation can have exponential length.

The arbitrary constants are large and the graph existence proof is nonconstructive. In this fourth study the learned block width is capped by d. The unbounded-width result in Paper 3 uses a different family and cost argument. No inference here forbids another representation, stronger preprocessing or a direct guess of the model.

## Reading order and evidence

The namespace `PlatosKey` is retained throughout so cross-paper references are stable. The [unified entry point](ManxomeFoesMath.lean) imports all four developments. The [index](docs/theorems.md) lists named statements selected for axiom audits. Supporting lemmas are checked as part of their Lean modules. The individual guides link manuscripts, assumptions and reference transcripts. Literature comparisons and open questions are separate from machine-checked claims.
