# Paper A · Integrated evidence

This is a scientific candidate for independent review. The date-window result uses the logical random oracle. The date-comparison separation uses independent public parameters. **The two signed implementations establish no instance of the separation.**

## Source revisions

| Role | Revision | Result root |
| --- | --- | --- |
| Scientific parent | `9c20b1475a1837d05e8c7ae41acc3bfb7e997624` | Four original imports of [CredProofs](../CredProofs.lean) |
| P1 | `038c1fa5eb67f8e0b6e8776387160c14e6eac26b` | [ReplayExtension](../CredProofs/Results/ReplayExtension.lean) |
| P2 | `c7606230cde870ec31d2b744e617008276f415bc` | [DateDomain](../CredProofs/Results/DateDomain.lean) |
| Manuscript used for the migration | `30f33404888e2a0e7955e7ac02edb19fcbc63f82` | [22 active source hashes](DraftInputs.tsv) |

[Baseline.md](Baseline.md) preserves the historical scope and earlier counts. In historical inventories the label P1 means the original ten-module overlapping application. The new [module inventory](Modules.tsv) calls the two approved studies Study1 and Study2, and the extra inclusion module Inclusion.

### How to cite

Use [the clickable guide](Guide.md) or look up a key in [ClaimMap.tsv](ClaimMap.tsv), then follow the listed IDs in [EntryPoints.tsv](EntryPoints.tsv). These separate theorem status from hypotheses and from editorial placement. A theorem can be both direct and conditional. The 51 claim rows cover 27 baseline claims, R1–R10, the derived R9-O, D1–D11 and two external obligations. The 422 locations include 162 baseline IDs with their statements and aliases, and the 24 study IDs with supporting definitions and proofs. These are navigation counts.

The parent retains 106 registered statements, 30 S/Q/T/L entries, [20 edit cases](AdditionMatrix.tsv) and the finite perfect separation S12. In independent setup, S9 takes earlier recovery of openings and S11 uses an actual projected wallet, the earlier admitted reader and private log. They remain distinct from the shared-oracle theorem. The baseline's three-core predicate argument, BBS-to-PS held-credential privacy transfer, scope exclusions and counterexamples retain their earlier interpretations.

[Migration.tsv](Migration.tsv) maps 314 occurrences at 192 distinct targets in the input manuscript, including 14 audit references and two docstring anchors. The same file maps 51 P1 and 41 P2 study citations, including repeated uses. P2.1 had included a trailing blank line. The precise span of the unchanged original example is 28–34. [StudySources.tsv](StudySources.tsv) maps all study modules. All old manuscript paths and lines still exist. The input draft has 18 numbered results, with 15 direct and three derived. Recount after the rewrite. The R and D rows are proposed placements. Earlier tables [Correspondence](Correspondence.tsv), [PaperLinks](PaperLinks.tsv), [LinkReview](LinkReview.tsv) and [Headlines](Headlines.tsv) preserve the older draft audit. Do not copy their locations or outstanding citation notes into the new draft.

After a build, `python3 Audit/links.py .lake/review /path/to/draft` independently checks the exact input draft. Normal verification needs neither paper sources nor any previous first-party checkout. A revised manuscript requires its own occurrence and wording review.

## P1 · What is carried through replay?

| Step | Evidence | Conditions and remaining cost |
| --- | --- | --- |
| R1–R3 | [Client and retention](../CredProofs/Theory/Oracle/Extension/Profile.lean#L92), [searches](../CredProofs/Theory/Oracle/Extension/Search.lean), [joint law](../CredProofs/Theory/Oracle/Extension/Law.lean#L66) | Common pre-nonce issuer, successful log, wallet state and prior table law. Keep the nonce, coins and all q prover positions, including new and repeated reads. Append one verifier slot. Retain the session, earlier keys, local tests and reply compatibility. The new mandatory check implies the earlier one. |
| R4–R5 | [Exact-cost transfer](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L84) | The actual earlier evidence and a compatible new partner explain the same row or trigger the specified link event. Require the projected client at its actual budget when substituting a class bound. |
| R6 | [Price and expected executions](../CredProofs/Theory/Oracle/Extension/Resources.lean#L50) | Finite nonce and word spaces, enlarged replay layout and random order. The structural comparison alone does not require disjoint addresses. |
| R7 | [Finite example](../CredProofs/Theory/Oracle/Extension/Example.lean#L94), [layouts](../CredProofs/Theory/Oracle/Extension/Checks.lean#L40), [costs](../CredProofs/Theory/Oracle/Extension/Separation.lean#L117) | The earlier retained test accepts both Boolean replies. The extended retained test accepts only false. Forward acceptance holds. The other retention conditions, two valid layouts and order law are checked. |

The specified reader uses one original submission and independent first-match searches over complete packet replies. For each accepted extended original, the retained optional partners and trial counts have the earlier joint distribution after projection. Earlier-only acceptances can increase the earlier bad-event probability. The proof integrates over the original draw without conditioning the two games separately on acceptance. An extra read may change the final cache. No full-table identity or permission to change retained digests follows.

For either score separately, extended miss is at most projected miss plus the probabilities of accepted absence of the added partner and accepted link failure. R4 tests membership in the private successful log. R5 removes membership from both scores. For budget parameters Q, ν, d, ℓ and m earlier verifier reads, R6 bounds the added partner term by **Qν/|N| + d(q+m+1)ℓ/|W|** and the mean complete post-nonce executions, including the original, by **1 + d(q+m+1)**. In R7 the earlier miss and both additional costs vanish for the indicated reader, yet its extended miss is 1/2 for both scoring conventions. This refutes the exact-cost rule with only forward preservation of the retained test. It gives no universal reader lower bound or violation of the coarse numerical estimate.

### Principal signed corollary (R9, R9-O, R10)

[PS and randomized BBS](../CredProofs/Applied/Extension/TwoDates.lean#L100) retain six signed attributes, disclosure 0 and commitments to positions 1 and 2. Both DATE checks read the same commitment to m₁. The commitment to m₂ remains in the packet. For 0 < l ≤ 40176, the intervals [0,40176] and [l,l+40176] intersect in [l,40176]. Their public interval arguments distinguish their logical addresses. The unchanged external admission policy, signing plan, cap and prior reads go through the actual signed interaction. There are no polynomial coefficient restrictions here. PS requires a nonzero signing base. BBS uses the randomized signer and decidable group equality.

[Attachment](../CredProofs/Applied/Extension/Window.lean#L69) either agrees on the opening, including its randomness, or exposes the tested exceptional relation. The new conflict term includes disagreement and a native exceptional output. [Window, inRange and strict](../CredProofs/Applied/Extension/Window.lean#L101) give the implication for an explanation, honest acceptance of the additional interval on the intersection and the strict, nonempty encoded restriction. A calendar or age mapping needs an external specification.

For u prior reads, q post-nonce prover positions and κ = ℓ/|W|, the signed results give

| Quantity | Upper bound |
| --- | --- |
| Extended logged miss | Actual earlier projected DATE logged miss + u/∣N∣ + (q+3)κ + Pr₊[link] |
| Earlier signed DATE miss | 2u/∣N∣ + (q+2)κ + Prᴅ[issuer] + Prᴅ[local] |
| Mean complete post-nonce executions | q+4 |

Issuer, local and link probabilities remain explicit. [psOpening and bbsOpening](../CredProofs/Applied/Extension/Opening.lean#L68) use the same signed trials and reader. Dropping membership enlarges success, so opening miss is bounded by logged miss. This mechanized corollary keeps the issuer term. **R5 is the separate opening-to-opening implication.**

The [interval-plus-linear application R8](../CredProofs/Applied/Extension/Applications.lean#L149) uses the same generic argument with ordered pseudonym coefficients (2,1) and nonzero tests for both. It keeps its own link event. Its signed numerical opening bound also follows by inclusion. [The historical proof](RouteB.md) is retained separately.

## P2 · What a date difference establishes

| Step | Evidence | Conditions and remaining cost |
| --- | --- | --- |
| D1–D2 | [Arithmetic](../CredProofs/Lemmas/DateDomain.lean), [native DATE](../CredProofs/Security/Predicates/DateDomain.lean) | In a prime field take canonical representatives. On [0,A] × [0,B] with A,B < r, checking (b−a) mod r ≤ D equals ordinary order throughout iff B ≤ D and (A = 0 or A+D < r). On [0,D]² with D < r this is 2D < r. For one opening, a+D < r suffices for soundness. For an ordered honest pair, b ≤ D suffices for completeness. |
| D3–D4 | [Lower bound](../CredProofs/Applied/DateDomain/Lower.lean), [classes](../CredProofs/Applied/DateDomain/Separation.lean) | The contract demands openings of both submitted commitments. For each reader the wraparound writer gives 1 ≤ miss + advantage of its induced binding client. The enlarged projection must be admitted and retained-block closure is needed to force the smaller suite. With eligible binding clients and ε+β < 1, neither suite can meet that error target. |
| D5–D7 | [Knowledge](../CredProofs/Applied/DateDomain/Knowledge.lean), [deadline](../CredProofs/Applied/DateDomain/Deadline.lean), [S9 application](../CredProofs/Applied/DateDomain/Extension.lean#L33) | Every authentic record under the registered key must satisfy the first-coordinate margin. The opening game has no signing oracle or log. Pay for the core reader, compatible-response miss and binding. S9 adds the deadline's response miss, its exception allowance and the final link charge under the displayed closure conditions. |
| D8 | [Strictness](../CredProofs/Applied/DateDomain/Strict.lean) | 0 < H < D. Eligibility uses authentic (0,0) and (0,D) at registration. Actual verification uses suitable accepting core outputs, with a nonzero message generator for the late rejection. |
| D9–D10 | [Policy](../CredProofs/Applied/DateDomain/Policy.lean), [S11 application](../CredProofs/Applied/DateDomain/Logged.lean#L33) | The registered-key and permitted-request policy ensure the margin on successful records. Keep publicVectors for unsupported inclusion, the actual marginal, the permitted earlier reader and forwarded client at the same signing cap. Pay the projected wallet's forgery term once. S11 retains that earlier logged miss, adding deadline and binding costs. |
| D11 | [One-wallet refinement](../CredProofs/Applied/DateDomain/Support.lean) | Add mismatch to unsupported acceptance and guarded miss unless the returned first coordinate agrees with a successful explanation. This suffices for that wallet's opening score. It does not recover an entire logged vector. |

At a = r−1 and b = 0 the difference is 1 and the later value meets the deadline. The actual standalone projections verify for every draw. Even a compatible response exists for this retained writer. A complete presentation may reject the core proof. S9 uses the earlier opening guarantee on accepted presentations, without invoking positive Route A composition. This **conditional separation** keeps the original perfect finite example intact. It instantiates neither a particular core with small bounds nor a shared random oracle. It makes no claim about all predicate interfaces, PAC or universal necessity.

The typed verifier receives a single submitted response per role. Compatible responses are explicit routine hypotheses at the allowed reader interface. The retained exceptional or inconsistent case is controlled by a binding client. The deadline requires one routine with both missing-response and exceptional-output bounds. There is no implicit second submitted transcript, oracle programming or extra replay access. Knowledge and logged recovery have different premises. A restriction on what gets issued alone cannot yield D5.

## Verification and coverage

| Combined measurement | Modules | Distinct names | Theorem kind | Other | Emissions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Default library including import-only root | 454 | 8,007 | 3,153 | 4,854 | 8,096 |
| Audit modules, additional names only | 33 | 281 | 122 | 159 | — |
| Whole first-party environment | 487 | 8,288 | 3,275 | 5,013 | — |

The [library scan](../Audit/Scan.lean) deduplicates compiler emissions. The theorem count includes generated theorems. [Release](../Audit/Release.lean) scans all imports, and an independent import checks the driver has no declarations. There are 53,480 reachable declarations including external dependencies. The [per-name axiom report](AxiomSets.tsv) permits only propext, Classical.choice and Quot.sound. [Full verification](../verify.sh) runs 453 library submodule and 33 audit module replays individually, then checks the exact library and audit roots with fresh environments. These jobs can run concurrently. [Diagnostics](Diagnostics.md) records the unresolved extra non-fresh prefix failure on the baseline toolchain.

* [Scope](../Audit/scope.py) checks imports, [module hashes](Modules.tsv), [declarations](ScopeDeclarations.tsv) and [855 dependency closures](Roots.tsv), of which 465 have theorem kind. The closure inventory contains 486 baseline and 369 additional source-located roots. The latter include data. The [layer audit](../Audit/layers.py) checks the source boundaries and 13 pinned external packages.
* [Preservation](../Audit/provenance.py) reconstructs the baseline inventories including the exact 7,385 prior declaration rows and 486 closure digests. All 421 original submodules are byte-identical. The root adds two imports. One generated equation, `CredProofs.Model.Installation.coreInput.eq_1`, previously counted under audit, is now emitted in the library too. The prior axiom set is unchanged.
* The same check reverses the source moves for all 31 study modules and compares the published hashes. Imports use the layered paths. The arithmetic module reaches its library imports via Lemmas.Primality. The P1 umbrella includes the additional opening module. To retain the strict source scanner, the identifier `admit` became `admitted` in five files, including the public field `DateDomain.Provider.Classes.admitted`. Clients using the old field or those named binders must update the spelling. The 19 additional library declarations belong to Opening, including four explicit theorems.
* [Studies](../Audit/studies.py) matches all 609 incoming declaration dependency records after relocation. Six generated equations already existed in the library. The [194 theorem type comparisons](Studies/TypeComparison.tsv) include generated signatures. 83 raw representations match directly. 106 differ only by generated module hygiene names, one by identifier alone and four by both. Reversing the listed name changes recovers every prior fingerprint. This is a type and reference check, not a byte-for-byte proof-term claim.
* [Study paths](Studies/Paths.tsv) follow proof bodies. [Exclusions](Studies/Exclusions.tsv) inspect types and bodies. For each of the four signed endpoints the audit requires the corresponding signed DATE proof directly, then deletes that edge in a graph copy. All five monitored prior reduction paths disappear and the incremental argument stays reachable. Generic transfer excludes concrete authentication. R9 excludes polynomial extraction and its admission rule. The two P2 positive paths separate knowledge from issuance and use S9 and S11 respectively. These checks do not prove semantic information flow.
* The 38 [study roots](Studies/Roots.tsv) overlap the 855 closures. The [61 study controls](Studies/Controls.tsv) comprise the same 57 rejected graph mutations as the two studies and four controls on the new inclusion paths. With the 25 distinct baseline controls that makes 86. Repeated runs of the same control count once. The historical [sanity suite](../Audit/Sanity/Cases.tsv) and finite cases are separate.

[Integrity.tsv](Integrity.tsv) lists all release files and executable modes except itself, excluding Git and Lake working data. The commit and external review receipt bind the manifest. Each verification command recomputes the inventories locally. This candidate leaves the manuscript citation and earlier pins intact.
