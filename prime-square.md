# Prime-square certificates and the limits of local field reasoning

Read the [11-page research manuscript](output/pdf/PrimeSquare.pdf) or the [editable text](paper/manuscript.md). The statements live in [Separation.lean](PlatosKey/Separation.lean) and [Size.lean](PlatosKey/Size.lean). The [audit](Audit.lean) prints definitions, theorem statements and the axioms on which the claims depend.

The inputs to this Lean project are self-contained. None of the SAT search code, generated instances, solver logs or empirical claims is imported.

## Result

For each prime **p ≥ 5** there is a single strict 3-CNF with three distinct variables per clause and the following properties.

- A weighted sum of its bare clause failures has the constant value p modulo p² on every Boolean word. A satisfying assignment would give zero. The weights can be lifted to integer representatives.
- No refutation by the semantic local field rule at support d exists if 2d + 2 < p. The field can change at every deduction. The direct span rule from the project lies within this rule.
- There is a one-round direct span refutation over the prime field at support 3p. The number of terms can be very large.
- Counting variables plus clauses as N, arbitrarily large examples satisfy N ≤ 25,920 d² (⌊log₂(18N²)⌋ + 1) for every successful semantic width d. In particular a fixed support cutoff is incomplete. Truth-table expansion proves completeness at full variable support.

The parameter d counts Boolean coordinates per summand. The direct rule charges the two scopes separately, including any overlap. Expressions are functions on the Boolean cube. Exchanging local patterns permits deductions from earlier rounds, while unrestricted reuse of nonlocal intermediate equations lies outside the model. A support lower bound alone gives no general algorithmic time lower bound. **P versus NP remains open.**

This proof uses a different witness family from the original note. It constructs whole-row and whole-column arithmetic with shared bit names in place of port cycles. Equality of functions and classical choices serve the existence proof. The Lean theorem concerns the resulting finite formulas. It gives no efficient generator. The paper identifies related work and makes no priority claim.

## Verify from source

Use Git, Python 3.9 or newer, and the Lean version specified in [lean-toolchain](lean-toolchain). A standard [elan](https://github.com/leanprover/elan) installation selects the version in this directory. The locked mathlib revision is in [lake-manifest.json](lake-manifest.json). Start in the directory containing this README. The first build needs network access for the pinned dependencies and corresponding cache. No Python packages are needed for verification.

```sh
python verify.py --cache --fresh --second
```

Use `python3` where appropriate. For a previously built checkout, `python verify.py` runs the build and axiom audit without the two additional replays.

| Check | Meaning |
| --- | --- |
| `--cache` | Fetch cached mathlib artifacts for the imported modules. This saves build time. |
| `lake build PlatosKey` | Check the project using the pinned Lean toolchain. |
| `lake env lean Audit.lean` | Print the mathematical interface. The wrapper enforces the named list of 15 claims and permits only `propext`, `Classical.choice` and `Quot.sound`. |
| `--fresh` | Run `lake env leanchecker --fresh -v PlatosKey`. Replay the import closure with Lean’s kernel in an empty environment. This can take several minutes. |
| `--second` | Run `leanexport` on the named claims and check the resulting dependency closure with the external [Nanoda](https://github.com/ammkrn/nanoda_lib) checker. Require strict axiom filtering and confirmation that each requested theorem is present. |

The bundled Windows Lean 4.35.0 distribution includes `leanexport` and `nanoda_bin`. If your distribution omits the external checker, use Nanoda 0.4.19 on PATH. The [reference transcript](verification/transcript.txt) records the full run. No admitted proof, additional axiom, compiler-trust axiom or external SAT certificate is required.

## Independent offline verification

Download the full review archive from the [release](https://github.com/nesnet-llc/manxome-foes-math/releases/tag/v1.0.0). Extract it and run the following command from the directory containing `SHA256SUMS`. Python and `nanoda_bin` must be on PATH.

```sh
python check_release.py prime-square
```

See the [verification guide](docs/verification.md) for the difference between the offline export and a source rebuild.

## Guide to the formal argument

All public declarations below are relative to the namespace `PlatosKey`.

| Manuscript | Key declarations | File |
| --- | --- | --- |
| Theorem 1 | `primeSquare`, `Span.note`, `no_fixed_cutoff` | [Separation](PlatosKey/Separation.lean) |
| Lemmas 2–3 | `Allowed`, `Banned`, `bans_sound`, `Span.Term`, `Span.Ban`, `Span.embed` | [Transfer](PlatosKey/Transfer.lean), [Span](PlatosKey/Span.lean) |
| Lemma 4 and clause arithmetic | `Weighted.unsat`, `Cost.table`, `Panel.ripple`, `Panel.addRes` | [Certificate](PlatosKey/Certificate.lean), [Binary](PlatosKey/Binary.lean), [Residue](PlatosKey/Residue.lean) |
| Encoding and size | `Compiler.shared`, `Compiler.compile`, `trim_encoding`, `trim_weighted` | [Compiler](PlatosKey/Compiler.lean), [Trim](PlatosKey/Trim.lean) |
| Lemma 5 and fields with p nonzero | `prescribe`, `Atlas`, `uniformAtlas` | [Stars](PlatosKey/Stars.lean), [Uniform](PlatosKey/Uniform.lean) |
| Lemma 6 and characteristic p | `Draw.mixed_comm`, `Draw.perm`, `Draw.matchingAtlas` | [Draw](PlatosKey/Draw.lean), [Matching](PlatosKey/Matching.lean) |
| Lemma 7 and repeated transfers | `glue`, `Encoding.survives`, `field_barrier` | [Local](PlatosKey/Local.lean), [Transfer](PlatosKey/Transfer.lean) |
| Theorem 8 | `Upper.digit`, `Upper.choose_identity`, `Span.copies_term`, `Span.one_round` | [Upper](PlatosKey/Upper.lean), [Span](PlatosKey/Span.lean) |
| Lemma 9 and Corollary 10 | `Span.exhaustive`, `ceiling`, `size_lower_bound` | [Size](PlatosKey/Size.lean) |

## Manuscript

The editable text uses one paragraph per line. The page separators, equation lines, tables and a margin-correction figure are handled by [typeset.py](paper/typeset.py). To regenerate the PDF, run `python paper/typeset.py` with ReportLab 4.4.10 and Cambria, Calibri and Consolas available in the Windows fonts directory or a directory set via `PAPER_FONTS`. The mathematical checks have no font or PDF dependency. This is an AI-assisted research draft for review. The priority assessment, the discussion of other publications, and the conversion from exact inequalities to asymptotic notation are outside the Lean proof.
