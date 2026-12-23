# Credential proofs · statement review draft

**R2, local and unreviewed.** Mathematical source is paper revision `3951da401b877e8fd95005a17729a37723a71acd`. This is a separate development tree. Earlier proof editions and paper citations are unchanged. No security property has been proved in this tree.

### Read in paper order

| Paper | Begin here | Review question |
|---|---|---|
| II–III | [Vocabulary](CredProofs/Paper/Generic/Model.lean) · [Walkthrough](Guide/Walkthrough.md) | Which signed value and opening does a member get? |
| IV | [Composition](CredProofs/Paper/Generic/Composition.lean) · [A](CredProofs/Paper/Generic/AppendixA.lean) · [Individual members](CredProofs/Paper/Generic/Members.lean) | Does one actual submission and one allowed comparison client suffice? |
| V | [Four experiments](CredProofs/Paper/Generic/SharedOracle.lean) · [Additional obligations](CredProofs/Paper/Generic/AppendixC.lean) · [Access](Guide/Experiments.md) | Who sees prior answers, successful records, and earlier refusals? |
| VI | [20 cases](CredProofs/Paper/Generic/Reuse.lean) · [Edits](CredProofs/Paper/Generic/Edits.lean) · [Transfer](CredProofs/Paper/Generic/Transfer.lean) · [Limits](CredProofs/Paper/Generic/Limits.lean) · [D](CredProofs/Paper/Generic/AppendixD.lean) | Which family arguments remain eligible and when can an old whole bound carry over? |
| VII and B–D | [Explicit layouts](CredProofs/Paper/Concrete/AppendixB.lean) · [Profile boundary](Guide/Concrete.md) | Which application claims need more than the equations printed in the paper? |

### Status and scope

* [Labels](Evidence/Labels.tsv) preserves the 100 source anchors. The reserved proof names are plans. The proof column is empty. [Statements](Evidence/Statements.tsv) lists 63 closed propositions, 16 named and 47 supporting, separately from [the indexed matrix](Evidence/Matrix.tsv). An elaborated proposition is a question for the next reviewer.
* [Targets](Evidence/Targets.tsv) distinguishes 47 drafted reading items from 23 profile-dependent items and six boundary, historical, deferred or illustrative items. A reading item may refer to several statements or to a definition. These counts do not measure theorem coverage.
* The concrete seventh-section claim `prop:after-shows` and every application of the [four cost rows](Evidence/Bounds.tsv) are on hold under [G02](Evidence/PaperGaps.tsv). No signer, DATE, pseudonym or transcript choices were imported from an earlier proof tree. The arithmetic expressions in `Schemes` are data.
* [Assumptions](Evidence/Assumptions.tsv) and [obligations](Evidence/Obligations.tsv) describe the conditional programme. In particular there is no universal admissibility rule, no automatic subset qualification and no total runtime conclusion.

### Local checks

With the pinned toolchain and external dependencies, run these from the project root.

```sh
lake build CredProofs.Statements audit
lake exe audit
python3 Audit/Sanity/finite.py
```

The audit checks layer imports, compiled first-party constant references, axiom dependencies, name and module destinations, and the reductions of all 20 matrix cases. The finite arithmetic checks are independent of Lean. [Positive and dropped-premise tests](Audit/Sanity/README.md) requiring proofs must wait for the review and statement freeze.

Read [the review guide](Guide/Review.md) before proposing edits. The next decision is independent statement review. No statement hash has been accepted or frozen in this development tree.
