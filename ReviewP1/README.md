# P1 · Reuse of replay-based recovery

**Decision for review.** Proposition 18 can be derived for PS and randomized BBS from one structural theorem and the corresponding earlier signed DATE proof. Another application adds a second DATE at the very same commitment. A finite counterexample reaches C3 for the exact incremental costs. These statements concern a fresh submission and the proof of its recovery guarantee.

## What has to survive

Let an earlier verifier read m words. The extension adds one last verifier read. The oracle address and word types, pre-nonce interaction, private successful log, wallet state, prior table, nonce law, post-nonce tape and all q prover positions are shared. The projection runs exactly the extended client, including reads introduced by the new role. It maps only the submitted packet. Fresh words are sampled as in the pinned replay experiment. An address may have been read earlier or several times.

* [Protocol and Retains](../P1/Profile.lean) allow different packet and evidence types. The earlier keys and session agree after projection, the mandatory check is implied, and the retained local tests and reply compatibility agree. Any retained context and commitment requirements have to follow from this interface and the concrete attachment. A matching issuer prefix is supplied by the common phase law. The structural bound never infers identical issuer policies merely from equal verifier acceptance.
* [Run](../P1/Run.lean) commutes projection with the tape prefix and keeps the answer at every retained key. A repeat at the added read leaves those answers intact. Full final-table equality is unnecessary. [Search](../P1/Search.lean) preserves first positions and each search on a common candidate list, including a failed search. [Law](../P1/Law.lean) proves the joint law of optional projected partners and their trial counts for **each accepted extended original**. The independent searches use the same order law.
* [Comparison](../P1/Compare.lean) integrates this identity over the unchanged original draw. Earlier-only acceptances can increase the earlier bad-event probability. The two experiments are never separately conditioned on acceptance.
* [Attachment and transfer](../P1/Transfer.lean) require an earlier explanation on the projected evidence and one compatible new pair to give an explanation for the **same row**, or the explicit link event. The scorer sees the log. The extraction algorithm receives the original packet and compatible peers. The generic `atBudget` applies a supplied quantified bound only to an admitted projection at the actual q.

This is a sufficient rule for a particular replay design. The theorem uses full-packet local evidence, a common reply alphabet, an appended verifier slot, the original finite first-match search and an independent search draw per role. One might preserve the observed law another way. In particular disjointness of all addresses is unnecessary for the structural identity. The quantitative bound still needs the applicable layout. Arbitrary changes of the digest, nonce, role order, signer policy or budget are outside this result.

## Direct guarantees and derived numerical bounds

For either logged recovery or recovery with the membership test removed, the accepted-original miss is at most the earlier miss of the actual projection plus the probability of extended acceptance without a new compatible partner plus the accepted link-event probability. The public theorem `openingTransfer` is separate from `loggedTransfer`. Both use the same row-gated transfer. The earlier error can already include issuer security.

With budget (Q, ν, d, ℓ) and random replay order, [priced](../P1/Resources.lean#L50-L62) replaces the partner charge by Qν/|N| + d(q+m+1)ℓ/|W|. The expected number of complete post-nonce executions, including the original, is at most 1 + d(q+m+1). This says nothing about wall-clock time or a smaller numerical estimate than direct composition.

[ReplayApplications.ps and bbs](../P1/Applications.lean#L149-L167) retain all six signed attributes, disclosure 0, committed positions (1,2), DATE at 1 and PM on (2,1). The common admission rule includes nonzero tests for both PM coefficients. PS needs a nonzero signing base. BBS is the randomized signer with decidable group equality. The client and signing plan are fixed before the key draw. The same cap on signing attempts applies. With u prior reads and q post-nonce prover reads, write κ = ℓ/|W|.

| Quantity | Upper bound |
|---|---|
| Logged miss of the extension | Projected DATE logged miss + u/\|N\| + (q+3)κ + Pr₊[BadLink] |
| Projected DATE logged miss | 2u/\|N\| + (q+2)κ + Prᴅ[Issuer] + Prᴅ[Local] |
| Expected executions | q+4 |

The first line uses [sharp](../P1/Applications.lean#L119-L123) with the signed result. [Opening](../P1/Applications.lean#L52-L58) is the independent direct opening-to-opening implication. **The numerical opening guarantees of the signed endpoints are obtained by inclusion from logged recovery** inside [viaGeneric](../P1/Applications.lean#L102-L117). The issuer, registered exceptions, earlier DATE and new conflict events still need bounds. BadLink includes a tested mismatch of opening randomness. No new proof of any primitive is claimed.

## Why forward acceptance is insufficient

[Example.changed](../P1/Example.lean#L94-L105) keeps all other structural clauses and replaces equivalence of the retained local tests by a forward implication. The earlier check accepts both Boolean replies. The retained check in the extension accepts only false. The additional role accepts either. There are two independent fair words, the same recorded unit, empty prior table, identical zero-query client and ordinary alternative-word shuffle. Both [layouts](../P1/Checks.lean#L40-L43) satisfy the search conditions.

An accepted original has false at the retained slot. Replaying with true supplies an earlier partner and never an extended one. [C2](../P1/Separation.lean#L14-L20) gives conditional absence 0 versus 1 on that common centre. [C3](../P1/Separation.lean#L117-L150) gives **unconditional** miss 1/2 versus an earlier miss of 0, a new-role miss of 0 and a link charge of 0 for both scoring conventions. This is a failure of exact-cost transfer for this reader under the weakened rule. A different reader might succeed. The coarse finite-space price need not be violated.

## A second DATE at the same slot

The [native adapter](../P1/Window.lean) keeps the original interval [0,40176] and adds [l,l+40176], with 0 < l ≤ 40176. The intersection is exactly [l,40176]. Padding the added interval above the first cutoff keeps both proof widths at 16 digits. The existing DATE query includes both endpoints. Its lower endpoint distinguishes the two roles in the layout. No PM policy is needed. The public cutoffs and header convention stay fixed.

[TwoDates](../P1/TwoDates.lean#L100-L118) reuses the actual PS and BBS DATE theorems with the external policy on both sides. A successful explanation forces the single authenticated date into this intersection, with the same blinding. The same quantitative logged bound applies with the additional DATE conflict in place of BadLink. The honest additional DATE works throughout the interval. Nonemptiness and strictness concern the encoded domain. A service must supply the calendar mapping, including inclusivity and epoch, before interpreting the result as ages 18 through 25. This gives no new whole-wallet success rate, privacy theorem or wire format.

## Proof provenance and checks

The proof generalizes the parent RouteRun, RouteSearch, RouteLaw, RouteTransfer and RouteEvents arguments over the existing Model.Replay. The concrete instance reuses RoutePacket, RouteJoin, SignedDate and the tagged budget machinery. The interval instance adapts DateOnly and uses Digits.read and Interval.verify. The finite example uses the existing fair coin law. The proof paths exclude direct three-role recovery, the old quantitative transfer and the other credential's issuer theorem. Removing the direct SignedDate edge for each of the four applications retains the generic increment and removes the counted prior issuer-reduction path. The original audit's two reserved after-shows and multi-user names are absent from this environment and are labelled as such.

15 study modules, 19 audited roots, 34 rejected mutations and 3,656 distinct first-party declarations across 169 loaded modules. [Initial replay](Evidence/P1.Verified.replay.txt) covers the original twelve modules and fresh primary root. [Additional replay](Evidence/P1.Study.replay.txt) covers the three added modules and fresh combined root.

The result concerns reuse of an earlier replay-based recovery proof. No comparison of generality with simulation-extractable composition, empirical novelty claim, deployment hash model or adaptive multi-wallet result is asserted.

## How to verify

This is a local research branch with two additive directories, `P1/` and `ReviewP1/`. The paper and the signed-off 529-file parent tree at [9c20b147](https://github.com/sirosfoundation/mcp/tree/9c20b1475a1837d05e8c7ae41acc3bfb7e997624) are unchanged. The parent's root verification script deliberately rejects extra files. Use the study command here. Use the parent script only on the unmodified parent.

From the branch root with the pinned Lean and Lake dependencies available, run

```sh
bash ReviewP1/verify.sh full
```

This checks parent source bytes and modes, the study inventory, the normal Lake library and all study sources. It regenerates the seven evidence tables, compares every entry, replays the individual modules and replays `P1.Study` with `leanchecker --fresh`. The `compiled` option inspects existing compiled modules and compares the evidence tables without building or replaying. It is for a trusted existing build only.

The recorded checks used the verified parent cache, strict targeted compilation with four threads and warnings as errors, and separate replay jobs under Lean 4.36.0 on Linux. Compilation used a 12 GiB cap. Replay used a 20 GiB cap, one checker thread and a 64 MiB stack. No clean-machine claim is made. The source hashes from the proof host are in [CompiledSources.sha256](Evidence/CompiledSources.sha256). The source of this branch and the type hashes are pinned for review. Study integration, manuscript adoption and publication remain separate decisions.

| Evidence | What it establishes |
|---|---|
| [Proof links](ProofLinks.md) · [crosswalk](Correspondence.tsv) | Paper revision `30f33404`. Additional results are proposals for review. The classification of each claim is separate from its assumptions. |
| [Statements](Evidence/Statements.tsv) | Exported theorem types with kernel expression hashes, rendered types and collected axioms. The list includes generated facts. A generated declaration can lack a source range. |
| [Roots](Evidence/Roots.tsv) · [paths](Evidence/Paths.tsv) | The first-party closures and actual proof-body paths, including opaque proofs. A direct call is checked at the root itself. |
| [Exclusions](Evidence/Exclusions.tsv) · [controls](Evidence/Controls.tsv) | Forbidden dependencies are checked through both types and bodies. The controls inject or remove graph edges in memory and require the specific rejection. |
| [Dependencies](Evidence/Dependencies.tsv) · [environment](Evidence/Environment.tsv) | Direct study edges use t for type and v for value. A dash means no first-party edges. Module hashes cover first-party declarations in the imported environment. |
| [Scanner](Scan.lean) · [audit](audit.py) · [manifest](Manifest.sha256) | The checker inspects all loaded first-party declarations for unsafe declarations, admissions, new axioms or reliance on axioms outside propext, Classical.choice and Quot.sound. The manifest covers every study file except itself and pins the original inventory. |
