# A size lower bound for clause learning with modular deductions

[Paper](output/pdf/ModularReuse.pdf) · [Editable manuscript](paper/manuscript.md) · [Rules](../PlatosKey/Reuse/System.lean) · [Canonical cost and main result](../PlatosKey/Reuse/Canonical.lean) · [Audit](Audit.lean) · [Reference transcript](verification/transcript.txt)

**No polynomial bound at any fixed degree.** At total degree D ≥ 1 every unsatisfiable strict 3-CNF has a proof in this system. For each positive k there is one unsatisfiable strict 3-CNF on which every proof at any D with D² ≤ 5k has at least 2^k distinct learned clauses. The size N counts variables plus input clauses. The construction has k ≤ N and N + 1 ≤ 2^34 k³. The result holds after duplicate elimination and charges nothing for inner modular derivations.

## Read the statement before checking the proof

The phrase “Boolean reasoning and reuse” can specify several different proof languages. This study uses full clause learning on the input bits. A learned clause may have unbounded width and any number of later uses. To learn it, assume its falsifying assignment and derive a nonzero constant. Each local seed has one fixed earlier or input clause as its witness. Arbitrarily many seeds can be combined.

Algebraic steps allow dense sums, products with low multipliers when the result stays low, additive maps and local implications across different rings. The bound applies to all commutative rings with identity, including every choice of modulus. A dense equation can be reused under compatible assumptions. The plan of a proof can depend on the entire input. Every finite reuse of an inner derivation can be inlined at zero cost. A clause learned under a discharged assumption is globally available.

No rule branches on an arbitrary dense modular equation, carries an unrestricted Boolean circuit as a learned line, or introduces new extension variables. Proof systems allowing these operations require separate study. This is a mathematical calculus. No polynomial-time verifier for arbitrary presentations of infinite rings is assumed. The paper gives a size lower bound for explicit proofs. It makes no general SAT running-time or P versus NP claim.

The companion [integer certificate paper](../integer/output/pdf/IntegerCertificates.pdf) counts multiplier degree d. Its terms use at most d + 3 variables and therefore fit this study at total degree D = d + 3. The Lean separation proves that for every d there is a formula defeating all direct certificates of that degree but admitting at most three learned clauses at D = 5. The lower bound here uses other formulas.

## Verification from source

Start in the directory containing `lean-toolchain` and `lake-manifest.json`, one level above this README. Use Git, Python 3.9 or newer, and the pinned Lean 4.35.0 toolchain, for example via [elan](https://github.com/leanprover/elan). The first build requires network access for dependencies and the mathlib cache.

```sh
python reuse/verify.py --cache --fresh --second
```

The standard-library script builds the paper entry point, audits 68 theorems, replays the imported environment with an empty Lean kernel, and invokes [Nanoda](https://github.com/ammkrn/nanoda_lib) on a fresh export. The Windows reference toolchain includes leanexport and nanoda_bin. Omit `--second` to perform just the Lean checks if the external tools are unavailable. The two ordinary build commands after dependency setup are

```sh
lake build PlatosKey.Reuse.Paper
lake env lean reuse/Audit.lean
```

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Look at the printed definitions and theorem types to assess the match to the manuscript. The transcript includes the exact verification commands. The external checker accepted 10,894 declarations, including dependencies.

## Independent offline verification

Download the full review archive from the [release](https://github.com/nesnet-llc/manxome-foes-math/releases/tag/v1.0.0). Extract it and run the following command from the directory containing `SHA256SUMS`. Python and `nanoda_bin` must be on PATH.

```sh
python check_release.py reuse
```

See the [verification guide](../docs/verification.md) for the difference between the offline export and a source rebuild.

## Worked example and generator

```sh
python reuse/example.py
python reuse/example.py --dimacs 2
```

The first command checks the shared four-line proof on 16 assignments and exhausts the one- and two-hole encodings. The second prints a 17-variable strict 3-CNF with 42 clauses. The generator uses two dedicated padding bits and emits (m + 1)(8 + m + m²) clauses. Large choices of m produce very large files. The [recorded example results](verification/example.txt) are independent finite checks. Lean proves an existence result with any legal padding and verifies the mathematical encoding. It does not verify Python or the DIMACS writer.

## Where to inspect each argument

All named declarations below have prefix `PlatosKey.Reuse`.

| Topic | Files and principal declarations |
| --- | --- |
| Rules and Boolean completeness | [System](../PlatosKey/Reuse/System.lean) — Derive, Learn, Run, sound, resolve, complete |
| Cancellation over arbitrary rings | [Local](../PlatosKey/Reuse/Local.lean), [Restore](../PlatosKey/Reuse/Restore.lean), [Project](../PlatosKey/Reuse/Project.lean) — private_drop, peel, drop, project, Bad.localize |
| Substitution and the matching argument | [Invariant](../PlatosKey/Reuse/Invariant.lean), [Core](../PlatosKey/Reuse/Core.lean) — invariant, no_learn, core_step, bottleneck |
| Distinct clauses and the quantitative bound | [Count](../PlatosKey/Reuse/Count.lean), [Canonical](../PlatosKey/Reuse/Canonical.lean) — incidence, count, normalized, uniform, no_shared_polynomial |
| Strict encoding and polynomial comparison | [PHP](../PlatosKey/Reuse/PHP.lean), [Main](../PlatosKey/Reuse/Main.lean) — compile, PHP.instance_exists, cubic, growth, superpolynomial, no_polynomial |
| Comparison with direct certificates | [Bridge](../PlatosKey/Reuse/Bridge.lean) — reuse, span, direct, split_three, separation |
| Two branches using one learned fact | [Example](../PlatosKey/Reuse/Example.lean) — Example.shared |
| Complete module | [Paper](../PlatosKey/Reuse/Paper.lean) |

The manuscript uses one page per section. Rebuild it with `python reuse/paper/typeset.py`, ReportLab 4.4.10 and the Cambria, Calibri and Consolas font files under Windows Fonts or a directory specified by PAPER_FONTS. These tools are independent of proof verification.

This AI-assisted research draft is ready for independent expert review. The discussion of prior work in §13 explains why no claim of publication priority is made.
