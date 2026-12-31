# Credential proofs · paper-first development

**Shared-oracle recovery supplement.** [PS and BBS with overlapping DATE and pseudonym](Evidence/RouteB.md) reuse the actual earlier DATE guarantee. Use `bash Audit/route.sh` and `bash Audit/replay-route.sh` for this additional target. The registration counts below describe the unchanged CR-10 parent.

**Attribution supplement · [L1–L4](Evidence/AttributionReview.md).** For one wallet, an explaining issuance and a valid opening can still refer to different vectors. [Four statements](CredProofs/Paper/Generic/LoggedRecovery.lean) separate the events, give a sufficient uniqueness condition and apply it to S11. [Registered results](CredProofs/Results/LoggedRecovery.lean) · [CR-10 manuscript links](Evidence/CR10Links.tsv) · [Checks](Evidence/RequestProgress.md).

**Request-scoped companions · [Review guide](Evidence/RequestReview.md).** For the honest claims in §§IV.A, IV.D and IV.E, use the [seven projected-input statements](CredProofs/Paper/Generic/RequestScope.lean) and [proof map](Evidence/Requests.tsv). [Seven regression checks](Evidence/RequestTests.tsv) cover input support, S11 and S12. The original registrations and tests remain unchanged.

**Published parent · [CR-10](Evidence/CR10.md)** applies to predicate addition in §§IV.E and VI of draft `fbc4af8`. [Twelve reviewed statements](CredProofs/Paper/Generic/Addition.lean) cover the same installation, two recovery routes and a finite example separating their applicability. [Proof map](Evidence/Addition.tsv) · [20 cases](Evidence/AdditionMatrix.tsv) · [Checks](Evidence/AdditionProgress.md). Reuse concerns the security argument. Each invocation generates its own presentation.

**Baseline · [CR-9](Evidence/CR9.md) · `release-7389141`.** The [source map](Evidence/Sources.tsv) follows paper `7389141eefb5542734408deb66890bb81534f6a2`. The [new §VI.D proof](CredProofs/Theory/Reuse/Separation.lean#L190) exhibits a pair of one-slot installations with exact honest coverage. A single writer produces an accepted submission without a witness at every public setup. Every reader misses with probability one. The example uses a deliberately defective predicate verifier. [CR-8](Evidence/CR8.md) records the existing provider results. Earlier pins and paper citations stay unchanged.

Checked proofs cover [IV and Appendix B](CredProofs/Results/IV.lean), [V and Appendix D](CredProofs/Results/V.lean), [VI and Appendix E](CredProofs/Results/VI.lean) and [VII and Appendix C](CredProofs/Results/VII.lean). The [case theorem](CredProofs/Theory/Reuse/Matrix.lean) treats all 20 cells. The [progress table](Evidence/Progress.md) records 111 results, including the three registration proofs and the new separation. The [proof index](Evidence/Proofs.tsv) identifies each implementation and its exact statement.

### Read in paper order

| Paper | Begin here | Review question |
|---|---|---|
| II–III | [Vocabulary](CredProofs/Paper/Generic/Model.lean) · [Walkthrough](Guide/Walkthrough.md) | Which signed value and opening does a member get? |
| IV | [Composition](CredProofs/Paper/Generic/Composition.lean) · [Bridge](CredProofs/Paper/Generic/Bridge.lean) · [Individual members](CredProofs/Paper/Generic/Members.lean) | Does one actual submission and one allowed comparison client suffice? |
| IV.E and VI | [Addition](CredProofs/Paper/Generic/Addition.lean) · [Implementation](CredProofs/Theory/Append/All.lean) · [Audit](Evidence/AdditionDependencies.tsv) | When can earlier recovery of openings or an issued vector replace separate qualification of the retained predicates? |
| V | [Four experiments](CredProofs/Paper/Generic/SharedOracle.lean) · [Additional obligations](CredProofs/Paper/Generic/Recovery.lean) · [Access](Guide/Experiments.md) | Who sees prior answers, successful records, and earlier refusals? |
| VI | [20 cases](CredProofs/Paper/Generic/Reuse.lean) · [Edits](CredProofs/Paper/Generic/Edits.lean) · [Transfer](CredProofs/Paper/Generic/Transfer.lean) · [Limits](CredProofs/Paper/Generic/Limits.lean) · [Privacy](CredProofs/Paper/Generic/Privacy.lean) | Which family arguments remain eligible and when can an old whole bound carry over? |
| VII and C–E | [Explicit layouts](CredProofs/Paper/Concrete/Cores.lean) · [Attribution](CredProofs/Paper/Concrete/Attribution.lean) · [Realizations](CredProofs/Results/Concrete.lean) · [Profile boundary](Guide/Concrete.md) | Which application claims need more than the equations printed in the paper? |

### Scope

* [Source index](Evidence/Labels.tsv) records 100 labels on 99 lines, including both IV.B labels on one line. There are 78 in scope, including the optional Appendix B.C conversion. [Source changes](Evidence/LabelDelta-7389141.tsv) compare the current paper against the preceding revision. The [earlier comparison](Evidence/LabelDelta.tsv) stays available.
* [Statement map](Evidence/Statements.tsv) lists 17 named and 94 supporting propositions plus 21 interfaces. The [declaration index](Evidence/declarations.tsv) includes all 825 source declarations. [Reuse](Evidence/Matrix.tsv) selects 20 cases of one indexed definition. The 37 earlier concrete statements and three registration results are flagged for comparison against the [proposed appendix](Evidence/PaperProposals/concrete-algorithms.tex) as well as the paper.
* [Revision at 20a2cb0](Evidence/Repin.md) identifies the changed propositions. [CR-7](Evidence/Freeze.md) records the three alternatives in the public BBS score. [CR-1](Evidence/PaperGaps.tsv) distinguishes the Appendix B member tape from the Section IV family challenge. [Concrete interpretations](Evidence/GapDecisions.tsv) separate the text at this pin from the readings proposed for review. [Origins](Evidence/Provenance.tsv) record operations reconstructed from earlier definitions or citations. No earlier proof library is imported.
* [Conditional attribution](CredProofs/Paper/Concrete/Attribution.lean) describes the recovery bound. [Registered applications](CredProofs/Results/Concrete.lean) instantiate it for four services. See the [row bounds and qualifications](Evidence/R5/Realizations.md) and [theorem locations](Evidence/R5/Realizations.tsv) for U18–U33. The [original inventory](Evidence/Obligations.tsv) retains its status as of the statement review.

### Reading the evidence

[Release checks](Evidence/Release.md) cover the application split, appendix proofs and the audit. [Active paper links](Evidence/ProofLinks.tsv) give one row per occurrence. [Artifact notes](Evidence/ArtifactNotes.tsv) identify the older edition's measurements and checks. The new proofs of [growing suites](CredProofs/Theory/Growing/Final.lean) and [entitlement history](CredProofs/Theory/Oracle/Origins.lean) use the frozen games.

The [statement closure](Evidence/Statements-CR9-release.sha256) stays independent of the proofs. See the [dependency table](Evidence/Dependencies.tsv) and the [CR-8 record](Evidence/CR8.md) for the public programs and closed scoring experiments. [Proof provenance](Evidence/ProofPorts.tsv) describes the source arguments adapted to these definitions. Read [the paper index](Evidence/Statements.tsv) by kind. A named or supporting entry is a closed proposition. An interface is a data type, operation or indexed family used to state a result. Passing an example checks that instance only. The pinned development source and the cited paper snapshot stay separate.

### Checks

From the repository root with the pinned toolchain and dependencies, run

```sh
export PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
lake build CredProofs CredProofs.Results.Concrete CredProofs.Theory.Append.All CredProofs.Results.Requests CredProofs.Results.LoggedRecovery audit
lake exe audit
bash Audit/addition.sh
bash Audit/requests.sh
bash Audit/logged.sh
bash Audit/Sanity/run.sh
bash Audit/replay.sh
```

[Mathematical clarification check](Evidence/R3/Math/Response.md) covers the preceding statement candidate. [G1–G8 recheck](Evidence/R3/Recheck/Response.md) describes its parent, [statement changes](Evidence/R3/Recheck/DeclarationDelta.tsv) and remaining work. The [first R3 response](Evidence/R3/Response.md) records the preceding candidate. [Checkpoint A](Evidence/Checkpoint-A.md) describes the earlier revision. [Review protocol](Guide/Review.md) describes the next decision. [Earlier statement freeze](Evidence/Freeze.md) records the CR-7 source and its integrity checks. The review registers preserve their pre-decision status verbatim.
