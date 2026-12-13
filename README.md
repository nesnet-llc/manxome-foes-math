# Manxome Foes Math

**Four Lean 4 studies in algebraic proof complexity for strict 3-SAT**

Chris Christensen · Research manuscripts for independent review · 13 December 2026

[![Verify Lean proofs](https://github.com/nesnet-llc/manxome-foes-math/actions/workflows/verify.yml/badge.svg)](https://github.com/nesnet-llc/manxome-foes-math/actions/workflows/verify.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-31586d)](lean-toolchain)
[![Theorem index](https://img.shields.io/badge/audited_theorems-196-08675f)](docs/theorems.md)

How much can algebraic deductions tell us about a Boolean formula when each step has limited support or degree? The first three papers study ways of proving that no solution exists. The fourth asks whether finding a *single* solution is easier for a particular matrix method.

**Start with [Paper 4](unique/output/pdf/UniqueReadouts.pdf)** for the unique-solution result. A formula has exactly one satisfying assignment, yet a certified low-degree matrix test accepts exponentially many candidate words. For eigenvalue lists that distinguish every selected word, even an arbitrarily large finite signal vector cannot provide the required certificate. The constructed solution is all zero and easy to guess. This illustrates the distinction between certifying an algebraic readout and finding an assignment.

[Download the review archive](https://github.com/nesnet-llc/manxome-foes-math/releases/download/v1.0.0/manxome-foes-math-1.0.0-review.zip) · [Verification guide](docs/verification.md) · [Theorem index](docs/theorems.md) · [Research questions](OPEN_PROBLEMS.md)

## Papers

| Study | Result and scope | Read and inspect |
| --- | --- | --- |
| **01** · Prime-square certificates | A constant identity modulo p² coexists with linear-in-p support requirements for local deductions over fields. The field can change between steps. | [PDF](output/pdf/PrimeSquare.pdf) · [Guide](prime-square.md) · [Lean](PlatosKey/Separation.lean#L36) |
| **02** · Integer certificates | Every fixed multiplier degree misses some unsatisfiable strict 3-CNFs, even with instance-dependent moduli and nonzero targets. | [PDF](integer/output/pdf/IntegerCertificates.pdf) · [Guide](integer/README.md) · [Lean](PlatosKey/Integer/Main.lean#L56) |
| **03** · Modular deductions and clause learning | At fixed total degree, the defined system admits no polynomial upper bound on the number of distinct learned clauses. Reuse and arbitrary learned widths are allowed. | [PDF](reuse/output/pdf/ModularReuse.pdf) · [Guide](reuse/README.md) · [Lean](PlatosKey/Reuse/Canonical.lean#L52) |
| **04** · Unique-solution readouts | At sufficiently small linear degree, certified kernel tests have exponential ambiguity over every field. Separating eigenvalue certificates are impossible in every finite dimension. | [PDF](unique/output/pdf/UniqueReadouts.pdf) · [Guide](unique/README.md) · [Lean](PlatosKey/Unique/Paper.lean#L18) |

The four studies use different resource measures. The [research overview](RESEARCH.md) explains the exact quantifiers and where the results stop. **P versus NP remains open.** The statements concern specified proof systems and impose no general running-time lower bound on SAT solvers.

## Verify

Use Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan). Run from the repository root. The first build downloads pinned Lean and mathlib dependencies.

```sh
git clone https://github.com/nesnet-llc/manxome-foes-math.git
cd manxome-foes-math
python3 verify_all.py --cache
```

The command checks the theorem index, reproduces three finite examples, builds [the combined Lean entry point](ManxomeFoesMath.lean) and audits all 196 named theorems. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For a fresh Lean kernel replay and an independent check, put `leanexport` and `nanoda_bin` on PATH and run

```sh
python3 verify_all.py --fresh --second
```

The [versioned release](https://github.com/nesnet-llc/manxome-foes-math/releases/tag/v1.0.0) includes PDFs, checksums and a full review archive with independently checkable proof exports. With Python and Nanoda installed, extract the review archive and run `python3 check_release.py` from the folder containing `SHA256SUMS`. The automatic GitHub source downloads omit the proof exports.

## Review and citation

This work is human-directed and AI-assisted. OpenAI Codex assisted with constructions, Lean proofs, scripts and manuscript preparation. Proof checking evaluates the formal statements relative to their definitions. It does not establish publication priority, peer review, or every informal interpretation. [Review guidance](CONTRIBUTING.md) identifies useful checks for each paper.

Please cite the paper used and the [versioned formalization](CITATION.cff). The [code and Lean proofs](LICENSE) use MIT. The manuscripts and original figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [reuse terms](LICENSING.md) and [dependency notices](NOTICE.md).
