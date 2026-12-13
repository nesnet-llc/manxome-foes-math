# Verification and reproduction

## From a source checkout

Run all commands from the repository root. Use Git, Python 3.9 or newer and Lean 4.35.0 with Lake. A standard [elan installation](https://github.com/leanprover/elan) reads [lean-toolchain](../lean-toolchain). The [manifest](../lake-manifest.json) pins mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The verification scripts use the Python standard library. The first build requires network access and several gigabytes for the toolchain and dependency cache.

```sh
python3 verify_all.py --cache
python3 verify_all.py --fresh --second
```

On Windows substitute `python` for `python3` as appropriate. The combined import is [ManxomeFoesMath.lean](../ManxomeFoesMath.lean). The first invocation checks the index and examples, obtains the mathlib cache, builds all studies and verifies the axiom lists. For a populated cache the flag may be omitted. The second repeats the core checks, runs Lean's `leanchecker --fresh` over the combined import closure, and generates four separate proof exports to check with [Nanoda](https://github.com/ammkrn/nanoda_lib). These extra checks can take several minutes.

For `--second`, both `leanexport` and `nanoda_bin` must be on PATH. The reference toolchain includes them. With only the Lean tools, omit `--second`. For a quick check without Lean run `python3 verify_all.py --examples-only`. This tests the examples and source index alone.

## Inspect one study

| Study | Source check after dependency setup | Audited | Reference transcript |
| --- | --- | ---: | --- |
| Prime-square | `python3 verify.py` | 15 | [Log](../verification/transcript.txt) |
| Integer | `python3 integer/verify.py` | 29 | [Log](../integer/verification/transcript.txt) |
| Reuse | `python3 reuse/verify.py` | 68 | [Log](../reuse/verification/transcript.txt) |
| Unique | `python3 unique/verify.py` | 84 | [Log](../unique/verification/transcript.txt) |

The per-paper transcripts are records from the original formal checks. The unified verification log is attached to the [release](https://github.com/nesnet-llc/manxome-foes-math/releases/tag/v1.0.0). Each audit prints definitions and theorem signatures as well as axiom reports. The allowlist consists of `propext`, `Classical.choice` and `Quot.sound`. A match verifies the audited statements at their declared types. Check the definitions and interpretation separately. Imported dependencies overlap, so counts from different exports should not be added as if they were distinct.

The generated index comes in [Markdown](theorems.md) and [JSON](theorems.json). After moving declarations, run `python3 verify_all.py --write-index` and inspect the changed links.

## Offline review

Use the full **review ZIP** attached to the release. GitHub's automatic source downloads contain the source alone. The release also includes a file of SHA-256 hashes for the downloadable assets. After extracting the review archive, enter the folder containing `SHA256SUMS`. With Python and `nanoda_bin` available, run

```sh
python3 check_release.py
```

The script verifies the extracted file hashes, the index, the examples, the strict axiom settings and every named theorem in each exported closure. To check one export, pass `prime-square`, `integer`, `reuse` or `unique` as an argument. The direct checker command for Paper 4 is `nanoda_bin independent/unique/nanoda.json`. No Lake cache or network is required.

The included `SOURCE_COMMIT` identifies the source snapshot. Checksums detect changes but do not authenticate the author. Review the checker and compare the committed sources with the named revision before relying on the snapshot. Regenerate the exports from source to check the link between source and exported declarations.

## Rebuilding the artifacts

For PDF regeneration only, use ReportLab 4.4.10 with the Cambria, Calibri and Consolas files named in each typesetter. Set `PAPER_FONTS` to a directory containing those fonts. The supplied PDFs can be read without running the typesetters.

```sh
python3 paper/typeset.py
python3 integer/paper/typeset.py
python3 reuse/paper/typeset.py
python3 unique/paper/typeset.py
```

To create a new review archive, use a clean Git checkout, the pinned tools and a populated cache. Run `python3 package_review.py`. It builds the combined target, creates and checks a fresh export for each paper and packages the tracked tree with file hashes under `dist/`. The [GitHub workflow](../.github/workflows/verify.yml) builds and audits pushes and pull requests. Version tags and manual runs also request kernel replay and Nanoda checks.
