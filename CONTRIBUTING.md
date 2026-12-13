# Reviewing and contributing

Independent review is welcome. A useful first check is to read the printed definitions in a paper's audit and compare them with the corresponding theorem statement.

| Study | Suggested review |
| --- | --- |
| [Prime-square](prime-square.md) | Check how overlapping supports are charged and which constants can witness a contradiction. |
| [Integer](integer/README.md) | Check the treatment of nonunit targets and the three-variable shift in the signed-table equivalence. |
| [Reuse](reuse/README.md) | Inspect the cost of a learned block, pin discharge and the exact normalization claim. |
| [Unique](unique/README.md) | Compare the width condition with Paper 3, and check the nonzero signal requirement in the compression step. |

For a mathematical issue, provide the paper, page or theorem name, a precise objection or proposed generalization, and a reference or small example if available. Prior results that overlap these arguments are particularly helpful. Use public information only.

For code changes, keep the Lean toolchain and manifest pinned unless the change explicitly concerns a migration. Explain any change to a theorem's hypotheses or proof rules. Add or update audited claims in both the relevant `Audit.lean` and its `verify.py`. Keep the paper counts in the unified verifier synchronized. Regenerate the declaration index after moving source lines.

```sh
python3 verify_all.py --write-index
python3 verify_all.py --cache
```

For changes to mathematical statements, please include the resulting statement and the verification command in the pull request. If the independent checker is available, include its result. Do not commit toolchains, caches or generated review ZIPs. Contributions should be compatible with the [project licenses](LICENSING.md).
