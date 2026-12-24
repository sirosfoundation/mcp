# Credential proofs · paper-first development

**Local CR-8 review · `release-e7bf661`.** The [source map](Evidence/Sources.tsv) follows paper revision `e7bf6611886bc1edf741c93a504858180bcf208f`. [CR-8](Evidence/CR8.md) records the local statement tag `freeze-e7bf661-cr8`, the generic decomposition premise, its three unconditional proofs and the program dependency checks. The four installed attribution rows are unchanged. The [new label comparison](Evidence/LabelDelta-e7bf661.tsv) records six changed prose spans and one new notation table. This is a separate development tree. Earlier proof editions and paper citations are unchanged. Checked proofs cover [IV and Appendix B](CredProofs/Results/IV.lean), [V and Appendix D](CredProofs/Results/V.lean), [VI and Appendix E](CredProofs/Results/VI.lean) and [VII and Appendix C](CredProofs/Results/VII.lean). The [case theorem](CredProofs/Theory/Reuse/Matrix.lean) treats all 20 cells. The [progress table](Evidence/Progress.md) distinguishes the 107 previous results and three new support results from the scheme-specific realizations. The [proof index](Evidence/Proofs.tsv) identifies each implementation and its exact statement.

### Read in paper order

| Paper | Begin here | Review question |
|---|---|---|
| II–III | [Vocabulary](CredProofs/Paper/Generic/Model.lean) · [Walkthrough](Guide/Walkthrough.md) | Which signed value and opening does a member get? |
| IV | [Composition](CredProofs/Paper/Generic/Composition.lean) · [Bridge](CredProofs/Paper/Generic/Bridge.lean) · [Individual members](CredProofs/Paper/Generic/Members.lean) | Does one actual submission and one allowed comparison client suffice? |
| V | [Four experiments](CredProofs/Paper/Generic/SharedOracle.lean) · [Additional obligations](CredProofs/Paper/Generic/Recovery.lean) · [Access](Guide/Experiments.md) | Who sees prior answers, successful records, and earlier refusals? |
| VI | [20 cases](CredProofs/Paper/Generic/Reuse.lean) · [Edits](CredProofs/Paper/Generic/Edits.lean) · [Transfer](CredProofs/Paper/Generic/Transfer.lean) · [Limits](CredProofs/Paper/Generic/Limits.lean) · [Privacy](CredProofs/Paper/Generic/Privacy.lean) | Which family arguments remain eligible and when can an old whole bound carry over? |
| VII and C–E | [Explicit layouts](CredProofs/Paper/Concrete/Cores.lean) · [Attribution](CredProofs/Paper/Concrete/Attribution.lean) · [Realizations](CredProofs/Results/Concrete.lean) · [Profile boundary](Guide/Concrete.md) | Which application claims need more than the equations printed in the paper? |

### Scope

* [Source index](Evidence/Labels.tsv) records 100 labels on 99 lines, including both IV.B labels on one line. There are 78 in scope, including the optional Appendix B.C conversion. [Source changes](Evidence/LabelDelta-e7bf661.tsv) compare the current paper against the preceding revision. The [earlier comparison](Evidence/LabelDelta.tsv) stays available.
* [Statement map](Evidence/Statements.tsv) lists 17 named and 93 supporting propositions plus 21 interfaces. The [declaration index](Evidence/declarations.tsv) includes all 809 source declarations. [Reuse](Evidence/Matrix.tsv) selects 20 cases of one indexed definition. The 37 earlier concrete statements and three registration results are flagged for comparison against the [proposed appendix](Evidence/PaperProposals/concrete-algorithms.tex) as well as the paper.
* [Revision at 20a2cb0](Evidence/Repin.md) identifies the changed propositions. [CR-7](Evidence/Freeze.md) records the three alternatives in the public BBS score. [CR-1](Evidence/PaperGaps.tsv) distinguishes the Appendix B member tape from the Section IV family challenge. [Concrete interpretations](Evidence/GapDecisions.tsv) separate the text at this pin from the readings proposed for review. [Origins](Evidence/Provenance.tsv) record operations reconstructed from earlier definitions or citations. No earlier proof library is imported.
* [Conditional attribution](CredProofs/Paper/Concrete/Attribution.lean) describes the recovery bound. [Registered applications](CredProofs/Results/Concrete.lean) instantiate it for four services. See the [row bounds and qualifications](Evidence/R5/Realizations.md) and [theorem locations](Evidence/R5/Realizations.tsv) for U18–U33. The [original inventory](Evidence/Obligations.tsv) retains its status as of the statement review.

### Reading the evidence

[Release checks](Evidence/Release.md) cover the application split, appendix proofs and the audit. [Active paper links](Evidence/ProofLinks.tsv) give one row per occurrence. [Artifact notes](Evidence/ArtifactNotes.tsv) identify the older edition's measurements and checks. The new proofs of [growing suites](CredProofs/Theory/Growing/Final.lean) and [entitlement history](CredProofs/Theory/Oracle/Origins.lean) use the frozen games.

The [statement closure](Evidence/Statements-CR8.sha256) stays independent of the proofs. See the [dependency table](Evidence/Dependencies.tsv) and the [CR-8 record](Evidence/CR8.md) for the public programs and closed scoring experiments. [Proof provenance](Evidence/ProofPorts.tsv) describes the source arguments adapted to these definitions. Read [the paper index](Evidence/Statements.tsv) by kind. A named or supporting entry is a closed proposition. An interface is a data type, operation or indexed family used to state a result. Passing an example checks that instance only. The pinned development source and the cited paper snapshot stay separate.

### Checks

From the repository root with the pinned toolchain and dependencies, run

```sh
lake build CredProofs CredProofs.Results.Concrete audit
lake exe audit
bash Audit/Sanity/run.sh
bash Audit/replay.sh
```

[Mathematical clarification check](Evidence/R3/Math/Response.md) covers the preceding statement candidate. [G1–G8 recheck](Evidence/R3/Recheck/Response.md) describes its parent, [statement changes](Evidence/R3/Recheck/DeclarationDelta.tsv) and remaining work. The [first R3 response](Evidence/R3/Response.md) records the preceding candidate. [Checkpoint A](Evidence/Checkpoint-A.md) describes the earlier revision. [Review protocol](Guide/Review.md) describes the next decision. [Earlier statement freeze](Evidence/Freeze.md) records the CR-7 source and its integrity checks. The review registers preserve their pre-decision status verbatim.
