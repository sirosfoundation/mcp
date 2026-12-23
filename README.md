# Credential proofs · reviewed statements

**R3 statement freeze · `freeze-7b11d992-cr1`.** Mathematical source is paper revision `7b11d99243130e4bed22da44c339080318241b19`. This is a separate development tree. Earlier proof editions and paper citations are unchanged. No security property has been proved in this tree.

### Read in paper order

| Paper | Begin here | Review question |
|---|---|---|
| II–III | [Vocabulary](CredProofs/Paper/Generic/Model.lean) · [Walkthrough](Guide/Walkthrough.md) | Which signed value and opening does a member get? |
| IV | [Composition](CredProofs/Paper/Generic/Composition.lean) · [A](CredProofs/Paper/Generic/AppendixA.lean) · [Individual members](CredProofs/Paper/Generic/Members.lean) | Does one actual submission and one allowed comparison client suffice? |
| V | [Four experiments](CredProofs/Paper/Generic/SharedOracle.lean) · [Additional obligations](CredProofs/Paper/Generic/AppendixC.lean) · [Access](Guide/Experiments.md) | Who sees prior answers, successful records, and earlier refusals? |
| VI | [20 cases](CredProofs/Paper/Generic/Reuse.lean) · [Edits](CredProofs/Paper/Generic/Edits.lean) · [Transfer](CredProofs/Paper/Generic/Transfer.lean) · [Limits](CredProofs/Paper/Generic/Limits.lean) · [D](CredProofs/Paper/Generic/AppendixD.lean) | Which family arguments remain eligible and when can an old whole bound carry over? |
| VII and B–D | [Explicit layouts](CredProofs/Paper/Concrete/AppendixB.lean) · [Attribution](CredProofs/Paper/Concrete/Attribution.lean) · [Profile boundary](Guide/Concrete.md) | Which application claims need more than the equations printed in the paper? |

### Scope

* [Source index](Evidence/Labels.tsv) records 97 labels on 96 lines, including both IV.B labels on one line. There are 79 in scope, including the optional Appendix A.C conversion. [Source changes](Evidence/LabelDelta.tsv) include the three removed nonmathematical labels and retain the earlier scope classifications for comparison.
* [Statement map](Evidence/Statements.tsv) lists 17 named and 90 supporting propositions plus 21 interfaces. The [declaration index](Evidence/declarations.tsv) includes all 807 source declarations. [Reuse](Evidence/Matrix.tsv) selects 20 cases of one indexed definition. The 37 concrete statements are flagged for comparison against the [proposed appendix](Evidence/PaperProposals/concrete-algorithms.tex) as well as the paper.
* [Member challenger decision M2](Evidence/PaperGaps.tsv) records the difference with Appendix A. [Concrete interpretations](Evidence/GapDecisions.tsv) separate the text at this pin from the readings proposed for review. [Origins](Evidence/Provenance.tsv) record operations reconstructed from earlier definitions or citations. No earlier proof library is imported.
* [Conditional attribution](CredProofs/Paper/Concrete/Attribution.lean) describes the recovery bound. [Remaining obligations](Evidence/Obligations.tsv) include concrete provider identities and the one-time sampler. A stated implication or a checked example does not establish those obligations.

### Reading the evidence

The subject of review is the statement closure. Read [the paper index](Evidence/Statements.tsv) by kind. A named or supporting entry is a closed proposition. An interface is a data type, operation or indexed family used to state a result. Passing an example checks that instance only. The pinned development source and the cited paper snapshot stay separate.

### Checks

From the repository root with the pinned toolchain and dependencies, run

```sh
lake build CredProofs audit
lake env .lake/build/bin/audit
bash Audit/Sanity/run.sh
bash Audit/replay.sh
```

[Mathematical clarification check](Evidence/R3/Math/Response.md) covers the current statement candidate. [G1–G8 recheck](Evidence/R3/Recheck/Response.md) describes its parent, [statement changes](Evidence/R3/Recheck/DeclarationDelta.tsv) and remaining work. The [first R3 response](Evidence/R3/Response.md) records the preceding candidate. [Checkpoint A](Evidence/Checkpoint-A.md) describes the earlier revision. [Review protocol](Guide/Review.md) describes the next decision. [Statement freeze](Evidence/Freeze.md) identifies the approved source and its integrity checks. The review registers preserve their pre-decision status verbatim.
