# Open problems

These are research questions. A possible improvement or a route to a counterexample is welcome. Include the precise inference rule or size measure in any proposed extension.

## Support and coefficient domains

1. **Sharpen the support constants.** The prime-square construction has a lower bound from 2d + 2 < p and a one-round upper bound at 3p. Can these constants be brought closer for the same deduction rule and encoding?
2. **Higher prime powers.** What support tradeoffs persist when the target ring changes from integers modulo p² to integers modulo a higher power of p? Keep track of whether the target is a unit.

## Integer certificates

3. **Explicit linear-degree families.** Can one give a direct deterministic strict 3-CNF family, with a fully formalized linear lower bound in its physical size, starting from the signed-table characterization? The manuscript discusses a separate argument using a probabilistic theorem from the literature.
4. **Cost of branching.** How does the obstruction change when a direct identity may be chosen after a bounded number of case splits? The selector family in Paper 2 illustrates why a new family may be needed.

## Modular proof size

5. **Stronger lines.** Determine whether an analogous size lower bound survives a precisely specified rule for branching on a dense modular equation. Which step in the current counting argument changes?
6. **Quantitative improvements.** Can the cubic size bound in the reusable-clause construction be reduced while retaining the number of distinct learned blocks required across the same degree range?

## Certified readouts

7. **Unbounded learned width.** Can the exponential ambiguity theorem for the unique model be extended to allow wide learned clauses if the number of such clauses is explicitly charged?
8. **Smaller constants and explicit witnesses.** Find explicit sparse graphs giving a practical scale for the unique-model family, or improve the ratio between physical size and the proven degree ceiling.
9. **Other extraction rules.** Identify a stronger certificate language that avoids the signal compression argument. State which part of the common-functional proof no longer applies and give a family separating the two languages.

See the [formal statements](docs/theorems.md) and [research overview](RESEARCH.md) before interpreting any of these questions as an algorithmic conjecture.
