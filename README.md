# Exact Recovery Frontiers for Cross-Monotonic, Affine Sequential, and Core Cost Sharing

Ronak Patel · Avon Labs

[Manuscript](Manuscript.pdf) · [LaTeX](manuscript.tex) · [Lean entry point](CostSharingHierarchy.lean) · [Primary checker](verify_primary.py) · [Independent checker](verify_independent.py)

The paper gives exact recovery frontiers for a three-player game with one exceptional pair of cost p between 2 and 3. At p = 3, cross-monotonic shares attain 2/3, affine sequential offers attain 6/7 and the grand-coalition core attains 1. Unrestricted sequential offers always attain 1 by ordered marginal costs. The affine restriction means the offer depends additively on earlier acceptances.

The unit square has different costs for different services. Rooted connectivity admits exact recovery. Edge cover admits 3/4, with full recovery first possible at a price multiplier of 4/3. The manuscript also gives a criterion for symmetric games, including zero costs, and a cutoff on receiving-coalition size for the price cap. The cutoff leaves the number of deviators unrestricted.

## Reproduction

Use Bash, Lean and Lake 4.33.1, Mathlib v4.33.1, Python 3.10 or later, Tectonic and Poppler. The prepared environment has the dependencies cached. An offline build on another machine requires the pinned dependencies and their compiled artifacts to be available locally. The `.lake/` directory is local build state. Exclude it from `SHA256SUMS.txt` and all release archives. Run from this directory.

```bash
source env.sh
nice -n 15 lean --version > lean_check.log
nice -n 15 lake build --offline >> lean_check.log 2>&1
nice -n 15 python3 verify_primary.py > primary.log
nice -n 15 python3 verify_independent.py > independent.log
nice -n 15 tectonic manuscript.tex > tex.log 2>&1 && nice -n 15 mv manuscript.pdf Manuscript.pdf
nice -n 15 pdfinfo Manuscript.pdf
```

The Lean entry point audits all 65 theorem declarations, including auxiliary lemmas. The expected axiom set is a subset of `propext`, `Classical.choice` and `Quot.sound`. The primary checker reports `PASS 943472 checks` in `primary.log`. The independent standard-library checker reports `PASS 518834 checks` in `independent.log`. It uses exact fractions and checks primal and dual feasibility and matching objectives for 1,190 linear programs. Both totals count individual checks, including negative controls. Finite bid grids serve as regression tests. Lean proves the incentive statements for arbitrary real bids.

## Formalization guide

All names use the Sharing namespace. The manuscript maps its 11 numbered results to declarations.

| Module | Contents |
| --- | --- |
| Basic | Game, shares, budgets, payments and utilities |
| Moulin | Terminating deletion, greatest affordable coalition and strong group-strategyproofness |
| Order | Sequential histories, weak group-strategyproofness and ordered marginals |
| Dual and Coordinates | Weighted inclusion certificates and basis expansion |
| Symmetric | Exact per-capita criterion by deletion of minimum-price members |
| Spike and Results | Exceptional pair, affine revenue identity, minimality, core and rooted paths |
| Cycle and Checks | Unit square costs, coverage, depot connectivity, order bounds and thresholds |
| Frontier | Multiplicative caps for sequential and affine sequential offers |

The general certificate is a weak-duality theorem. Exact optima in the examples have matching primal witnesses. The strict comparison is specific to affine offers. General weak group-strategyproofness does not imply that restriction. No external review or publication is asserted.

## License

The manuscript and explanatory text are licensed under CC BY 4.0. Original code is MIT licensed. See [LICENSE](LICENSE). Third-party dependencies retain their own licenses.
