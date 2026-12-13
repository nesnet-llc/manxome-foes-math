# Degree limits of integer certificates for strict 3-SAT

[Research manuscript](output/pdf/IntegerCertificates.pdf) · [Editable manuscript](paper/manuscript.md) · [Main Lean theorems](../PlatosKey/Integer/Main.lean) · [Formal audit](Audit.lean) · [Reference transcript](verification/transcript.txt)

**No fixed multiplier degree suffices.** For every degree d, the checked construction gives one unsatisfiable finite strict 3-CNF with an integer point satisfying all the corresponding linear moment equations. This point excludes every nonzero constant target, including nonunits, for every modulus. Passing to a different commutative coefficient ring with identity does not help in this direct system.

### Which certificates?

A certificate is a sum of original clause failures times square-free monomials of at most d variables, with arbitrary scalar coefficients. The target is a nonzero constant in the chosen residue ring. Each clause contains exactly three distinct variables. Degree counts the multiplier alone, including any overlap with the clause. Arbitrary degree-d polynomial multipliers are included by expansion. Theorem `coeff_iff` checks the equivalence between coefficient identities and evaluation on the Boolean cube. The exact inclusion-exclusion row is defined in [Rows.lean](../PlatosKey/Integer/Rows.lean).

The construction in this paper uses two complete rectangular grids and a selector. It reuses the certified compiler in the [companion paper](../output/pdf/PrimeSquare.pdf). The lower bound concerns an individual direct certificate. In fact these particular formulas have two short identities whose Boolean consequences immediately conflict. No general lower bound for branching, or for arbitrary SAT algorithms is claimed.

### Results and evidence

| Claim | Scope |
| --- | --- |
| No single finite d works for all unsatisfiable formulas | Checked in Lean, even when q and the nonzero target are chosen after the input |
| Degree at most n − 3 suffices on n variables | Checked in Lean by expanding single-word indicators |
| Explicit family of size N ≤ 10,560(d + 6)² + 1 | Checked in Lean, counting the full final variable type plus clauses |
| Arbitrarily large examples with N ≤ 42,241r² for every successful r | Checked in Lean on the same family that has a one-variable case split |
| Two degree-two identities give 1 − z modulo 2 and z modulo 3 | Checked in Lean. Any surviving integer point at degree ≥ 2 has an odd selector moment divisible by three |
| Degree-d moment feasibility equals legal signed integer tables up to level d + 3 | Both directions checked in Lean, with consistency under projection |
| Worst-case linear degree for general strict formulas | Paper Corollary 12. Uses the preceding bridge and [Chan, Ng and Peng, Theorem 1.1 and Proposition 4.4](https://eccc.weizmann.ac.il/report/2024/066/revision/2/download/). The external probabilistic theorem is outside Lean |

The disjunction of coprime systems has important prior uses, including [Lichter and Pago, ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.166). See Section 10 of the manuscript. This is an AI-assisted draft for independent review. No priority or peer-review claim is made.

## Verify from source

Run commands from the directory **above** this one, containing `lean-toolchain` and `lake-manifest.json`.

Use Git, Python 3.9 or newer, and Lean 4.35.0, for example via [elan](https://github.com/leanprover/elan). The first build needs network access for the pinned mathlib dependencies and cache. The verification script uses the Python standard library.

```sh
python integer/verify.py --cache --fresh --second
```

The default script builds `PlatosKey.Integer.Paper`, runs `integer/Audit.lean` and checks the names and axiom dependencies of 29 statements. The extra options fetch the required mathlib cache, replay the entire imported environment in an empty Lean kernel environment, and export the listed proofs and their transitive dependencies for [Nanoda](https://github.com/ammkrn/nanoda_lib). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Nanoda 0.4.19 and leanexport shipped with the Windows toolchain used for the reference run.

The two core commands are independently usable after dependency setup.

```sh
lake build PlatosKey.Integer.Paper
lake env lean integer/Audit.lean
```

## Independent offline verification

Download the full review archive from the [release](https://github.com/nesnet-llc/manxome-foes-math/releases/tag/v1.0.0). Extract it and run the following command from the directory containing `SHA256SUMS`. Python and `nanoda_bin` must be on PATH.

```sh
python check_release.py integer
```

See the [verification guide](../docs/verification.md) for the difference between the offline export and a source rebuild.

## Check the four-variable example

```sh
python integer/example.py
```

This standalone test checks all 16 words, the nine distinct scopes and patterns taken together, the cancellation with signed integer weights and an explicit degree-one identity. The minimum degree is also checked independently in [Example.lean](../PlatosKey/Integer/Example.lean). The [captured example output](verification/example.txt) accompanies the ZIP. This finite comparison is separate from verification of the general theorem.

## Source map

All declarations below have prefix `PlatosKey.Integer`.

| Proof component | Lean files | Principal declarations |
| --- | --- | --- |
| Definitions and coefficient equivalence | [Rows](../PlatosKey/Integer/Rows.lean), [Identities](../PlatosKey/Integer/Identities.lean) | `momentRow`, `row_word`, `Point`, `Refutation`, `coeff_iff`, `Point.zero` |
| Upper bound | [Algebra](../PlatosKey/Integer/Algebra.lean) | `Span.literal`, `exhaustive`, `complete_iff` |
| Strict selector construction | [Gate](../PlatosKey/Integer/Gate.lean), [Join](../PlatosKey/Integer/Join.lean) | `Port.gate`, `Port.body`, `join_unsat`, `first`, `second` |
| Integer counts and normalization | [Counts](../PlatosKey/Integer/Counts.lean), [Obstruction](../PlatosKey/Integer/Obstruction.lean) | `move`, `counts`, `mass_dvd`, `bezout`, `construction`, `no_fixed_degree` |
| Two short deductions | [Selector](../PlatosKey/Integer/Selector.lean) | `Port.piece`, `join_split`, `Split.residues`, `Split.nonBoolean` |
| Quantified bounds | [Main](../PlatosKey/Integer/Main.lean) | `separation`, `degree_lower_bound`, `incomplete` |
| Signed tables | [Marginals](../PlatosKey/Integer/Marginals.lean), [Results](../PlatosKey/Integer/Results.lean) | `represent`, `point_iff_local`, `local_barrier`, `local_separation` |
| Entry point | [Paper](../PlatosKey/Integer/Paper.lean) | Imports all paper results and the example |

To regenerate the typeset manuscript, run `python integer/paper/typeset.py` using ReportLab 4.4.10 and the Cambria, Calibri and Consolas font files under Windows Fonts or the directory in `PAPER_FONTS`. The proof checks are independent of the typesetting tools.
