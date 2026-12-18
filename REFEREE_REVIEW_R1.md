# Referee Review R1: Independent Mathematical and Lean 4 Audit

**Manuscript:** *Exact Dual Obstructions, k-Coalition Interpolation, and Strict Budget-Balance Hierarchies in Group-Strategyproof Cost-Sharing Games*
**Artifacts reviewed:** `manuscript.tex`, `Manuscript.pdf` (8 pages), `CostSharingHierarchy.lean` plus the 11 modules in `CostSharingHierarchy/`, `README.md`, `zenodo-metadata.json`, `lakefile.toml`, `tex.log`
**Referee role:** independent cross-family referee (R1)

---

## 1. Summary of findings

| Severity | Count | Items |
|---|---|---|
| P0 (mathematical or formal error) | 0 | none |
| P1 (significant gap, fidelity or overclaim) | 1 | P1-1: the title advertises "k-Coalition Interpolation" |
| P2 (fix before release) | 1 | P2-1: internal identifier in the Lake package name |
| Minor/Note | 9 | N1–N9 |

I found no mathematical errors. Every numbered result (Theorems 1, 2, 4, 6, 7 and 10, Propositions 3, 8, 9 and 11, and Corollary 5) is correct. Each one is formalized with matching hypotheses, or with strictly weaker ones in Lean. I also confirmed each optimum independently with an exact rational LP that comes with dual certificates. Two problems block release. The title promises a result the paper does not contain, and a release file contains an internal identifier.

---

## 2. Lean 4 build and trust base

- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`, with `autoImplicit = false`.
- **Build:** `source env.sh && nice -n 15 lake build --offline` exited with code 0 (`Build completed successfully (1008 jobs)`). The log has **0 errors and 0 warnings**. I also re-elaborated `Frontier.lean`, `Results.lean`, `Moulin.lean` and `Order.lean` from source with `lake env lean`, and all four exited with code 0. That rules out a stale-olean replay.
- **Forbidden-token scan** over `CostSharingHierarchy.lean` and `CostSharingHierarchy/*.lean` for `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by` and `partial`: **no hits**. The only `set_option` lines are `maxHeartbeats` and `maxRecDepth`, in `Cycle.lean` and `Checks.lean`. Those are harmless. The finite facts there use kernel `decide`, not `native_decide`.
- **Axiom audit:** there are 64 `#print axioms` lines, which equals the set of all 64 `theorem` declarations in the library (8 of them are `@[simp] theorem` helpers). Every declaration reported a subset of `[propext, Classical.choice, Quot.sound]`: 56 used all three and 8 used `[propext]` only. Every declaration named in the manuscript's formalization table exists and is audited. `pay` and `Run` are definitions, not theorems.
- **Signature review (vacuity and hidden assumptions):**
  - `strongGSP`: assumes weak gains for every member of an arbitrary `C` and concludes that no member of `C` gains strictly. That is exactly SGSP. The deviation is evaluated at true values, and only `CM x` is assumed (nonnegativity is not needed). There is no edge-case weakening: `C` is arbitrary, reports outside `C` are fixed, and ties accept (`≤`).
  - `weakGSP`: for any two `Run` outcomes and nonempty `C ⊆ U`, some member of `C` does not strictly gain. That is exactly WGSP for arbitrary sequential offers `x`, with no sign or affinity assumption.
  - `sequentialUpper` takes an arbitrary `rank : P → ℕ`, so ties are allowed. That covers all 6 orders and more. `orderBound` and `affineUpper` take arbitrary `a` and `d` of either sign, and `affineUpper` needs only a 2-additive revenue representation. Both are strictly more general than the paper's statements.
  - The upper bounds `spikeUpper`, `squareUpper`, `rampUpper`, `radialUpper` and `noFiniteRepair` do not assume `NN x`, so they are stronger than stated. `chainDual` and `coordinateDual` assume `NN x`, and so does the manuscript ("every feasible table", with `x ≥ 0` in the model).
  - The existential hypotheses are not vacuous. `affineUpper`'s `pairwise` hypothesis is instantiated by `postedPairwise`, `chainDual`'s `bal` is discharged in `coordinateDual`, and the attaining witnesses `spikeLower`, `sequentialFrontier`, `affineFrontier`, `squareLower`, `rampLower`, `radialLower` and `zeroAttained` all exist.
  - I found no hypothesis left undisclosed by the manuscript.

---

## 3. Statement-to-prose fidelity, result by result

| Result | Verdict | Notes |
|---|---|---|
| Thm 1 (Moulin rule) | Correct, formalized | Termination (well-founded on card), greatest affordable coalition (`greatest`), IR, NPT with nonnegative shares, budget inheritance (`outcome`), SGSP (`strongGSP`). The proof sketch matches the Lean argument (the deviating outcome is affordable at truth, hence ⊆ the truthful outcome). |
| Thm 2 (Sequential exactness) | Correct, formalized (except N4) | `runExists`, `weakGSP`, `unrestricted`, `marginalBB`. The claim that distinct fixed times satisfy the acyclic conditions of the MRS paper is not formalized (see N4). |
| Prop 3 (Submodular, paths) | Correct, formalized | `treeExact` covers every weighted coverage function `Σ_e w_e[S∩D_e≠∅]`, which is more general than trees. The path-incidence starting point is disclosed in the Scope section. |
| Thm 4 (Three frontiers) | Correct, formalized (except N1) | The table, sequential and affine frontiers, the seven-row identity, strictness for `p>2` and three-player minimality (`smallExact`) are all formalized. The capped affine upper bound `(1+r)/p` is not stated as one Lean theorem (N1). |
| Cor 5 (Thresholds) | Correct, formalized | `spikeThreshold` (ε = p/2−1) and `sequentialThreshold` (ε = p−2). The general-order converse comes from `sequentialUpper` (N2). |
| Thm 6 (Inclusion certificate) | Correct, formalized | `coordinateDual` evaluates `I_{Si} − r O_{Si}` on unit coordinates, as the manuscript says. Lean also allows `lo = hi` arcs, which is harmless. The 2r/p certificate checks out. |
| Thm 7 (Symmetric tables) | Correct, formalized | `averageBound`/`radialUpper` (necessity) and `radialLower` (sufficiency via `u_t = min{f(t), r·m_t}`). The binomial certificate in the proof is valid (verified independently). |
| Prop 8 (Size cutoff) | Correct, formalized | `rampLower`/`rampUpper` give exactly `B_k(r) = 1` (k<h) and `min{1,r/2}` (k≥h). `twoPlayerGap` and `submodularSmall` give the "smallest" claim. It is a step function in k, with no incentive content (see P1-1). |
| Prop 9 (Zero cost) | Correct, formalized | `noFiniteRepair` and `zeroAttained`. |
| Thm 10 (Cycle edge cover) | Correct, formalized | `edgeMinimum` checks every edge subset by `decide`. `squareLower`/`squareUpper` give `B(r) = min{1,3r/4}` and `squareThreshold` gives r = 4/3 (ε* = 1/3). The 8β ≤ 6r flow certificate is valid (endpoint 1, centre ½, each adjacent coordinate supplies 3/2). |
| Prop 11 (Rooted connectivity) | Correct, formalized (except N5) | `rootedMinimum` (the explicit path encoding of depot reachability on C4 is complete), `rootedExact`, `rootedNotDR` (marginal of 0 is 0 at {1} and 1 at {1,2}), `rootLift`/`squareRootFour`. The MST remark is not formalized (N5) but I confirmed it independently. |

**Affine sequential class (specific audit request).** Offers have the form `q_i(A) = a_i + Σ_{j∈A} d_ij`, with adjustments of either sign and every offer nonnegative.
- **Non-vacuous:** it contains the explicit frontier witness.
- **WGSP:** it is a subclass of sequential rules, and `weakGSP` holds for every `x`.
- **Natural:** the restriction is defensible as "additive in the acceptance history" (2-additive aggregate revenue). The paper is candid that it is a chosen subclass (Scope section, lines 463–465) and that general acyclic and WGSP rules reach 1.
- **Seven-row identity:** `X(01)+X(02)+X(12) = X(012)+X(0)+X(1)+X(2)` holds monomial by monomial for all 6 orders, which I checked by brute force.

**Unrestricted acyclic sequential offers attain β = 1** (Theorem 2 via telescoping marginals). This is formalized in `unrestricted`/`marginalBB` and confirmed by LP for all p.

---

## 4. Independent from-scratch verification

`verify_independent.py` uses only the standard library, with `fractions.Fraction` throughout, and shares no code with `verify_primary.py`. It implements an exact rational simplex (Bland's rule). For **every** LP solved, it extracts the optimal dual vector and independently checks primal feasibility, dual nonnegativity, dual feasibility (`Aᵀy ≥ c`) and zero duality gap. Every optimum below is therefore certified, not just computed.

Command: `source env.sh && nice -n 15 python3 verify_independent.py > independent.log`
Result: **`PASS 518834 checks`**, 0 failures, exit code 0. The run took about 11 seconds.

Coverage:
1. **Frontiers:** B(r), B_seq(r) (max over all 6 orders) and B_aff(r) (max over all 6 orders, free-sign d) for 6 values of p ∈ [2,3] and 9 values of r. That is 54 points × 3 classes, all equal to the stated closed forms. The uncapped affine optimum is 6/(p+4), uncapped sequential is 1, the core is 1, and the strict chain holds for p>2. At p = 3 the values are exactly (2/3, 6/7, 1).
2. **Thresholds:** at ε = p/2−1 and ε = p−2, recovery is exactly 1, and it is strictly below 1 just under each threshold. Affine recovery stays below 1 at r = 1000.
3. **Explicit witnesses** from the proof of Theorem 4 (sequential and affine): budgets, nonnegativity, caps, the affine functional form and the attained values, over a (p,r) grid.
4. **Certificates:** the 2r/p spike certificate, the seven-row identity (162 monomial checks), the unit-square 8β ≤ 6r certificate (each adjacent coordinate supplies exactly 3/2) and the symmetric binomial certificate.
5. **Unit square:** both cost functions are brute-forced over all 16 edge sets (edge cover, and BFS depot reachability). B(r) = min{1,3r/4} on 6 values of r. The rooted game is CM-exact, including with a depot player, and is not DR. The MST-metric remark holds.
6. **Prop 8:** `B_k(r)` matches the stated step function for n ∈ {2,3,4}, every h and every k (56 LP checks). The two-player gap is 1/2.
7. **Prop 9 and Thm 7:** the zero game gives 0 for r ∈ {1, 2, 100}. The symmetric criterion matches the LP optimum on 40 random f-profiles × 3 values of r.
8. **Three-player minimality:** 60 random monotone 1- and 2-player games are all affine-exact.
9. **Mechanisms (463,929 deviations scanned):**
   - The descending Moulin rule is SGSP on a 6-point bid grid (spike CM table, 3 players) and on a 3-point grid (unit-square CM table, 4 players).
   - The "greatest affordable coalition" property holds on 300 random bid profiles.
   - Affine and unrestricted sequential rules are WGSP on the grid, and the realized outcomes match the table.
10. **Negative controls (all detected as intended):**
    - Removing a flow or shrinking an upper weight invalidates the certificates.
    - Using a non-CM table (r = 3/2) in the descending rule produces an SGSP violation.
    - The sequential marginal rule fails SGSP (an indifferent accomplice).
    - Swapping the sequential formula in for the affine one, or perturbing an objective, is detected.
    - A non-monotone game is flagged.

---

## 5. Prior art, bibliography, PDF and leak hygiene

- **Citations.** I checked all eight entries for venue, volume and pages: Moulin (SCW 16(2) 1999), Moulin and Shenker (Econ. Theory 18(3) 2001), Jain and Vazirani (STOC 2001, 364–372), Immorlica, Mahdian and Mirrokni (TALG 4(2) 2008, DOI 10.1145/1361192.1361201), Mehta, Roughgarden and Sundararajan (GEB 67(1) 2009, 125–155), Brenner and Schäfer (SAGT 2008, LNCS 4997, 315–326), Sprumont (GEB 2(4) 1990, 378–394), and Grabisch and Miranda (RIMS Kôkyûroku 1585, 135–146, 2008, which I confirmed exists). The attribution is honest: the paper explicitly disclaims priority for duality, averaging, Moulin and ordered-marginal arguments.
- **PDF.** `pdftotext` shows no `??` and no undefined references or citations. `tex.log` contains only host fontconfig noise and no overfull or underfull boxes. The 8-page letter-size PDF renders cleanly, and its metadata title matches `\title`.
- **Leaks.** The manuscript, PDF, README, Zenodo metadata and Lean sources contain no `D-NNNN`/`C-NNNN` codes, no home-directory paths, no host nicknames and no private IP addresses. The one exception is P2-1.

---

## 6. Findings

### P1-1 — The title overclaims or mislabels the "k-Coalition Interpolation" result (blocker)

- **Where:** `manuscript.tex` line 5 (`pdftitle`) and line 19 (`\title`). The same title appears in `README.md` line 1 and in `zenodo-metadata.json` `"title"`.
- **Problem:**
  - In mechanism design, "k-coalition" reads as k-group-strategyproofness, a bound on the number of deviators. The only related result, Proposition 8 (lines 315–341), restricts the **cap inequality** to receiving coalitions with |T| ≤ k. The paper itself says (line 469) that "the size cutoff concerns share comparisons and does not limit the number of deviators."
  - The result is one threshold-game proposition whose value is a two-step function of k. It is not a coalition-size interpolation of incentive guarantees, and it does not justify headline billing.
  - "Hierarchies" is plural, but the paper establishes one three-tier comparison on one family. Its top tier is the core benchmark, which is not a mechanism.
  - The title therefore misrepresents what is proved.
- **Fix:** retitle in all four places so the title matches the proved content. For example: *"Exact Recovery Frontiers for Cross-Monotonic, Affine Sequential and Core Cost Sharing, with Dual Certificates and Lean Verification"*. Another option is *"Exact Dual Obstructions and a Strict Budget-Balance Hierarchy for Affine Sequential Cost Sharing"*. If any reference to Proposition 8 stays in the title, call it a "coalition-size cap cutoff", never "k-coalition". Keep the abstract wording "coalition-size interpolation" (line 35) only if it adds "of the cross-monotonicity cap".

### P2-1 — Internal operational identifier in a release file

- **Where:** `lakefile.toml` line 1. The Lake package `name` embeds an internal date and lane identifier, and it also propagates into the build tree.
- **Fix:** rename the package to a neutral name such as `cost_sharing_hierarchy`. Then rebuild (`lake build --offline`) and confirm the 64-line axiom audit is unchanged. The release archive should also not ship under the internal directory name.

### Minor / Notes (no edit required for approval)

- **N1 (Lean completeness, Thm 4):** the capped affine upper bound `B_aff(r) ≤ min{6/(p+4),(1+r)/p}` is not stated as a single Lean theorem. It follows definitionally from `orderBound` plus `sequentialUpper rank (fun A i => a i + ∑ j ∈ A, d i j)`. Suggest adding a short `affineCapUpper` lemma and listing it in the Theorem 4 row of the mapping table (line 433).
- **N2 (Lean, Cor 5):** `sequentialThreshold` fixes the natural order 0<1<2. The all-orders statement follows from `sequentialUpper`, which takes an arbitrary rank. Consider noting this in the mapping text.
- **N3 (wording, lines 77–78):** "This is the singleton setting studied by Brenner and Schäfer." Fixed distinct offer times are a *special case* of singleton acyclic mechanisms, where offer times may depend on S. Suggest "a special case of the singleton acyclic mechanisms of …".
- **N4 (unformalized claim, lines 162–164):** the claim that fixed distinct offer times satisfy MRS Definition 3.4 is argued in prose only. Please confirm the definition number against the published GEB version, and add this claim to the list of unformalized items in the Scope section.
- **N5 (unformalized remark, lines 406–408):** the MST-metric remark is not in Lean. I confirmed it independently. Either label it as an unformalized remark or add a `decide` lemma.
- **N6 (clarity, lines 351–354):** "A universal harmonic ceiling would fail here" is opaque. State what ceiling (for example, a 1/H_n bound) and why constant cost refutes it, or delete the sentence. Line 352 is also an overlong source line.
- **N7 (citation suggestion):** for the dual description of PMAS-games, consider also citing Norde and Reijnierse, "A dual description of the class of games with a population monotonic allocation scheme," *GEB* 41(2), 322–343, 2002, next to Sprumont (lines 66–67). For the core benchmark, Bondareva (1963) and Shapley (1967) are the standard references, though citing them is optional.
- **N8 (prior art context):** the abstract and Section 5 could say in one clause that the 3/4 unit-square bound is a finite-instance value consistent with the asymptotic edge-cover limitation of Immorlica, Mahdian and Mirrokni.
- **N9 (Lean generality, disclosure):** several Lean statements are strictly stronger than the prose (no `NN` in the upper bounds, ties allowed in `rank`, `treeExact` holds for arbitrary coverage functions). The paper could note this in a sentence. It is not required.

---

## 7. Exact fix checklist for re-review

1. Retitle `manuscript.tex` (line 5 `pdftitle` and line 19 `\title`), `README.md` line 1 and `zenodo-metadata.json` `"title"` consistently (P1-1). Rebuild `Manuscript.pdf` and confirm the `pdfinfo` Title matches.
2. Rename the Lake package in `lakefile.toml` line 1 to a neutral name (P2-1), rerun `lake build --offline`, and confirm exit 0, 0 warnings, and 64 audited declarations using only standard axioms.
3. Optionally address N1–N9.

---

Verdict: REQUEST_CHANGES
Blockers: 1
