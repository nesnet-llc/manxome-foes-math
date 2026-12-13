# Exponential limits on certified readouts for unique strict 3-SAT

[Read the 16-page manuscript](output/pdf/UniqueReadouts.pdf) · [Read the Markdown source](paper/manuscript.md) · [Inspect the Lean statement](../PlatosKey/Unique/Paper.lean) · [Review the verification transcript](verification/transcript.txt)

This AI-assisted research manuscript and formalization are available for independent review. Run commands from the directory containing `lean-toolchain`.

## Result and interpretation

Write n for the number of selected positions, N for the total number of Boolean variables and m for the number of clauses. A strict clause forbids one tuple on three distinct variables. The same formula works simultaneously for every final field. There is exactly one model, including all helper bits.

| Selected length | Degree ceiling | Size | Number of words with a nontrivial kernel |
| --- | --- | --- | --- |
| n = 2^128 k for any positive integer k | k | N + m ≤ 2^52 n | strictly more than 2^(n/2) |
| Every n ≥ 3 · 2^128 | floor(n / 2^128) | N + m ≤ 2^53 n | strictly more than 2^floor(n/3) |

The matrix B(z) can depend arbitrarily on the selected word. It has a finite number of columns. The signal F is a column of functions of all N bits, each within the degree ceiling and with at least one entry nonzero at the model. Each row of B(z(w))F(w) must be derivable at that degree. An accepted word may fail to extend to any model.

For the special equations M_t F(w) = e_t(z(w)) F(w), assume the list of eigenvalues separates words. This includes one matrix per bit and a single matrix with an injective encoding when one exists. A low-degree certificate is impossible for **every finite signal dimension**. First, eigenvector independence forces exponentially many entries. Second, a basis of the entries as functions on the entire physical cube gives a smaller certificate with fewer entries than required. No commutation or independence of the original entries is assumed.

At degree N one constant signal suffices to isolate the target word. A truth-table derivation can be exponentially long. The unique assignment in the constructed family is deliberately all zero. Directly checking that assignment succeeds immediately.

### Exact scope

The rules act on Boolean functions. Degree d means a sum of tables, each reading at most d variables, equivalently multilinear degree at most d on the cube. Proofs can add, multiply within the actual degree cap, apply additive maps, change rings by local implication, and learn forbidden patterns through contradictions under pins. Learned patterns have width at most d. Reuse, the number of rounds and separate histories for different rows are unrestricted. Intermediate coefficients may belong to different commutative rings with identity.

This proof uses sparse parity checks and a graph pigeonhole constraint. It leaves an earlier two-prime construction unverified. The theorem concerns the displayed certificates with a signal nonzero at the model. It allows neither an inference from arbitrary successful guesses nor an inference from arbitrary external elimination steps. It does not analyze the runtime of general SAT algorithms, positivity proofs or unrestricted preprocessing. It does not decide P versus NP.

## Navigate the proofs

The names below are in `PlatosKey.Unique` unless otherwise specified. The paper entry point imports the supporting declarations. The archive retains their project dependencies and the Lake package root.

| Question | Source and declarations |
| --- | --- |
| What is the exact theorem? | [Paper.lean](../PlatosKey/Unique/Paper.lean) defines the statements `unique_readouts` and `no_eigen_readout`. [Lengths.lean](../PlatosKey/Unique/Lengths.lean) gives `all_lengths`. |
| What is certified? | [Reuse/System.lean](../PlatosKey/Reuse/System.lean) gives the inherited calculus. [Calculus.lean](../PlatosKey/Unique/Calculus.lean) defines `Short` and `Proves`. [Readout.lean](../PlatosKey/Unique/Readout.lean) defines `Signal` and `Accepts`. |
| Where do the graphs come from? | [Bounds](../PlatosKey/Unique/Bounds.lean), [Sample](../PlatosKey/Unique/Sample.lean) and [Split](../PlatosKey/Unique/Split.lean) prove the finite counting argument. [Code](../PlatosKey/Unique/Code.lean) proves rate and distance. |
| Are all variables constrained? | [Net](../PlatosKey/Unique/Net.lean), [Only](../PlatosKey/Unique/Only.lean) and [Compile](../PlatosKey/Unique/Compile.lean) specify the assignments, prove uniqueness and construct the strict clauses. |
| Why does reuse fail to isolate the model? | [Graph](../PlatosKey/Unique/Graph.lean), [Project](../PlatosKey/Unique/Project.lean) and [Algebra](../PlatosKey/Unique/Algebra.lean) establish projection. The calculus invariant feeds [Support](../PlatosKey/Unique/Support.lean) and the common-kernel argument. |
| Why does dimension fail to help? | [Eigen](../PlatosKey/Unique/Eigen.lean) proves joint independence. [Compress](../PlatosKey/Unique/Compress.lean) removes dependent signals and proves impossibility. [Full](../PlatosKey/Unique/Full.lean) proves the converse at full degree. |
| How do the constants combine? | [Scale](../PlatosKey/Unique/Scale.lean) and [Family](../PlatosKey/Unique/Family.lean) give the estimates and uniform construction. |

## Check from source

Use Git, Python 3.9 or newer, and Lean 4.35.0 with Lake. The first build needs network access for dependencies and the mathlib cache. The manifest pins mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The standard-library [verification script](verify.py) supports the following full check.

```sh
python unique/verify.py --cache --fresh --second
```

The reference release used an already populated cache. The script builds the paper module, runs [Audit.lean](Audit.lean), replays the entire import closure in a fresh kernel, and invokes [Nanoda](https://github.com/ammkrn/nanoda_lib) on a newly generated declaration export. It checks the output for all 84 named theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The independent checker accepted 17,516 declarations including dependencies. Inspect the printed definitions and theorem types to verify the match to the manuscript.

The second check requires `leanexport` and `nanoda_bin` on PATH. Omit `--second` if these are unavailable. With dependencies already installed, the core build and statement audit are

```sh
lake build PlatosKey.Unique.Paper
lake env lean unique/Audit.lean
```

## Independent offline verification

Download the full review archive from the [release](https://github.com/nesnet-llc/manxome-foes-math/releases/tag/v1.0.0). Extract it and run the following command from the directory containing `SHA256SUMS`. Python and `nanoda_bin` must be on PATH.

```sh
python check_release.py unique
```

See the [verification guide](../docs/verification.md) for the difference between the offline export and a source rebuild.

## Example and typesetting

```sh
python unique/example.py
python unique/example.py --dimacs
python unique/paper/typeset.py
```

The [example](example.py) independently compares 46 strict clauses with a 12-variable circuit and the intended semantics on all 4,096 assignments. See [recorded output](verification/example.txt). The example lacks the required graph expansion and establishes no asymptotic claim. The formal construction is existential with very large constants.

Only the last command needs ReportLab. The reference renderer used ReportLab 4.4.10 and the Cambria, Calibri and Consolas font files listed in [typeset.py](paper/typeset.py). Set `PAPER_FONTS` to a local font directory if needed. The PDF is already included.
