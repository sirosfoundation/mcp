# Generic composition · proposed module ownership

[Targets](../../../Evidence/R4/IV/Targets.tsv) gives one destination for each statement. [Modules](../../../Evidence/R4/IV/Modules.tsv) lists imports in dependency order. The planned P2 modules may depend on the probability lemmas, foundational types, primitives, the model and generic statements. They cannot import schemes, scheme security, concrete statements, the registry or the complete statement umbrella.

| Paper | Planned module | Question it owns |
|---|---|---|
| III.C, A.A | `Openings` | Which value does each selected slot open? Distinguish a message conflict from unequal coins. |
| IV.A | `Completeness` | What is the first failing stage? What follows when each independent member has its own bound? |
| IV.B | `Projection` | Do the local readers see the right tape, submission and setup in the same execution? |
| IV.B | `Knowledge` | How does joint family qualification combine with the credential and one admitted comparison client? |
| IV.C | `Issuance` | Which successful row explains the submission? Which public signing client carries the remaining risk? |
| IV.D | `Privacy` | Does the same admissible simulator preserve honest setup and cover all eligible inputs? |
| IV.E | `Reconstruction` | What does one common randomized continuation cost on the two retained laws? |
| IV.E | `Attachment` | What is recovered at an existing slot? Which new failure and simulator conditions need checking? |
| IV.E | `Extension` | Which programs must qualify at the final budget in presentation and issuance? |
| A.B | `Members` | How can independent occurrences qualify a family? |
| A.B | `Corollaries` | Which joint premises can be supplied by the member results? |
| A.C | `Bridge` | When can an earlier opening reader be used with an accepted conversion? |

`Knowledge` and `Issuance` have no dependency on `Bridge` or `Corollaries`. Neither requires a security result for an earlier credential system. The five paper-facing aliases remain reserved under `CredProofs.Proved`. The implementation names describe the individual results and sit in the owning modules.
