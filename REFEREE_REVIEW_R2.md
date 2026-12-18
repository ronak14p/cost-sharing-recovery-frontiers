Verdict: APPROVE
Blockers: 0

# Referee Review R2: Diff Check and Sign-Off

**Manuscript:** *Exact Recovery Frontiers for Cross-Monotonic, Affine Sequential, and Core Cost Sharing*
**Referee role:** independent cross-family referee (R2 diff check against R1)
**Artifacts re-examined:** `manuscript.tex`, `Manuscript.pdf`, `CostSharingHierarchy.lean`, `CostSharingHierarchy/*.lean` (including the new `affineCapUpper`), `lakefile.toml`, `lake-manifest.json`, `README.md`, `zenodo-metadata.json`, `lean_check.log`, `primary.log`, `independent.log`, `tex.log` and `SHA256SUMS.txt`

---

## 1. Summary

| R1 item | Status |
|---|---|
| P1-1 (title overclaim) | Resolved |
| P2-1 (internal identifier in the Lake package name) | Resolved |
| N1–N9 | All addressed |
| New regressions | None found |

I reran every gate myself. I did not rely on the shipped logs.

---

## 2. Blocking items

### P1-1: Title. Resolved.

The new title is *Exact Recovery Frontiers for Cross-Monotonic, Affine Sequential, and Core Cost Sharing*. It is identical in all of these places:
- `manuscript.tex` line 5 (`pdftitle`) and line 19 (`\title`)
- the `pdfinfo` Title of `Manuscript.pdf`
- `README.md` line 1
- `zenodo-metadata.json` `"title"`

A case-insensitive search for `k-coalition`, `hierarchies` and `interpolation` finds no hits in `manuscript.tex`, `README.md`, `zenodo-metadata.json` or the `pdftotext` output. The abstract now says "a size cutoff for the cross-monotonicity cap". The README says the cutoff "leaves the number of deviators unrestricted". Both wordings match what Proposition 8 proves.

### P2-1: Lake package name. Resolved.

- `lakefile.toml` declares `name = "cost_sharing_hierarchy"`.
- The root `"name"` in `lake-manifest.json` is `cost_sharing_hierarchy`.
- Neither file contains any internal date or lane identifier.
- `SHA256SUMS.txt` has no `.lake/` entries. The README says to keep `.lake/` out of checksums and release archives.

**Release note (not a blocker):** R1 also advised against shipping the release archive under the internal working-directory name. This is a packaging step and cannot be checked from these files. Please confirm it when you create the archive.

---

## 3. Notes N1–N9

| Note | Resolution |
|---|---|
| N1 | `affineCapUpper` was added in `Frontier.lean` lines 135–141. It is listed in the Theorem 4 row of the mapping table and in the audit (details in §4). |
| N2 | The text after the mapping table says `sequentialThreshold` proves the case 0<1<2, and that `sequentialUpper` gives necessity in every order, tied ranks included. |
| N3 | The text now reads "Fixed times give a special case of the singleton acyclic mechanisms of Brenner and Schäfer". |
| N4 | The proof no longer cites a definition number. It now appeals to the acyclic framework in general terms. The Scope section lists this identification as outside the Lean proofs. |
| N5 | The paragraph is now headed "Metric observation (outside Lean)". The Scope section also lists the spanning-tree observation as unformalized. |
| N6 | The new sentence rules out a universal ceiling of 1/H_n, because constant cost gives exact recovery and H_n > 1 for n > 1. The argument is correct. |
| N7 | Norde and Reijnierse (GEB 41(2) 2002, 322–343), Bondareva (1963) and Shapley (1967) are now cited, and their bibliographic details are correct. |
| N8 | The abstract and Section 5 describe the 3/4 square value as a finite counterpart to the asymptotic edge-cover limitation of Immorlica, Mahdian and Mirrokni. |
| N9 | A new paragraph says that `sequentialUpper` allows ties, that `affineCapUpper` and `spikeUpper` need no nonnegativity, and that `treeExact` covers weighted coverage functions. |

**Cosmetic only:** source lines 5 and 38 of `manuscript.tex` are 134 characters long. This has no effect on the PDF.

---

## 4. Lean verification

**The new lemma.** Its statement is:

`affineCapUpper rank a d (hp : 2 ≤ p) (hr : 1 ≤ r) hb hx : b ≤ min (6/(p+4)) ((1+r)/p)`

- The proof is a two-line `le_min` that combines `orderBound` with `sequentialUpper … |>.trans (min_le_right _ _)`.
- The hypotheses are only the standard parameter ranges, a budget-balance hypothesis and a cap hypothesis. All three are satisfiable, as the witness `affineFrontier` shows, so the lemma is not vacuous.
- `rank` is arbitrary, and `a` and `d` may take either sign.

**Forbidden tokens.** I searched `CostSharingHierarchy.lean` and `CostSharingHierarchy/*.lean` for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by` and `partial`. There were no hits.

**Build.** `source env.sh && nice -n 15 lake build --offline` exited with code 0 and printed `Build completed successfully (1008 jobs)`. The output had 0 warnings and 0 errors. I also re-elaborated `Frontier.lean` from source with `lake env lean`, which exited with code 0.

**Axiom audit.** The library has 65 `theorem` declarations, and the entry point has 65 `#print axioms` lines. The two name sets are identical.
- 57 declarations use `[propext, Classical.choice, Quot.sound]`.
- 8 use `[propext]` only.
- No other axioms appear.

The axiom lines in `lean_check.log` match my fresh build line for line. The log contains no warnings, errors or `sorry`.

---

## 5. Independent checks

I reran both checkers with `source env.sh && nice -n 15 python3 …`:
- `verify_primary.py` exited with code 0 and printed `PASS 943472 checks`.
- `verify_independent.py` exited with code 0 and printed `PASS 518834 checks`.

Neither run reported a failure, and both outputs are byte-identical to the shipped `primary.log` and `independent.log`. The totals match the figures quoted in the manuscript and the README.

---

## 6. PDF and leak hygiene

**PDF.** `pdftotext Manuscript.pdf -` contains:
- 0 occurrences of `??`
- 0 undefined references or citations, and 0 `[?]` markers

`tex.log` contains no LaTeX warnings and no overfull or underfull boxes. The PDF has 8 pages.

**Leaks.** I searched for internal ticket codes (four-digit D- and C- codes), the internal lane identifier, home-directory paths, host nicknames and private addresses in the 100.x range. I searched both the `pdftotext` output and every release file except the build directory. There were no hits.

**Checksums.** `sha256sum -c SHA256SUMS.txt` reports OK for all 27 listed files.

---

## 7. Sign-off

P1-1 and P2-1 are resolved, all nine notes are addressed, and I found no new mathematical, formal, reproducibility or hygiene regressions. The artifact is approved for release.

Verdict: APPROVE
Blockers: 0
