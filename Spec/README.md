# Reading the specification

Use [`import Spec`](../Spec.lean) for the provider interfaces and the conditions an installation must meet. The [presentation view](Presentation/Algorithms.lean) describes honest execution. [`Spec.Composition`](Presentation/Composition.lean) takes the resulting system as data. For knowledge, the [installation](../Bridges/Composition/Clients.lean) identifies the game of the actual submitted packet and proves that the generic comparison measures its failure. The [20-cell guide](../Guide/Reuse.md) locates those proofs.

## Why there is no default `Policy`

[`Spec.Policy`](Credential/Core.lean#L61) takes two predicates. `client` selects eligible provers for each tape type. `reader` selects the permitted readers for each such prover. Providers must choose these classes for the computational model they claim. The types alone impose no time bound, uniformity requirement or oracle budget.

In [`Game.Knowledge`](Foundations/Games.lean#L25), for every eligible prover there must be a permitted reader chosen **before** drawing setup and tape. In [`Method.game`](Credential/Core.lean#L90) the prover chooses its input and proof using setup and its tape. The [reader trial](Credential/Core.lean#L78) uses that same setup and tape. Failure means the verifier accepts and the reader fails to return a valid witness for that input.

Two choices illustrate why a default would be misleading.

* Excluding every prover makes the knowledge condition vacuous.
* With unrestricted readers, a reader can reconstruct the input from the prover, setup and tape, then use classical choice to select a witness whenever one exists. On an accepted input with no witness every reader fails. Thus for this local game the best unrestricted error is exactly the probability of accepting an input with no witness. Such a bound alone gives no efficient extraction algorithm.

## What to document for an installation

1. **Clients.** State the permitted programs, inputs, auxiliary information and tape distribution. Include the projections actually used by the installation. Identify any resource bounds and where they are enforced.
2. **Readers.** Explain how each reader operates with the permitted information. A tape can contain more than the public transcript. Account for any extra information needed to implement the reader.
3. **Composition.** Check [public and issued clients separately](../Bridges/Composition/Clients.lean#L36). Check the assembled reader and the actual binding reporter where required. For issuance, state which wallet state and nonce are visible and verify the [signing budget](../Bridges/ExistingDefinitions/Issuance.lean#L38). In the typed issuer game, the issuer secret and successful log stay with the challenger.

[`localLaws_iff`](../Bridges/Composition/ProviderLaws.lean#L34) translates the stated policy along an input map with a right inverse. The [provider guide](../ARCHITECTURE.md) shows where that translation is used. Whether a given implementation meets the chosen policy remains a separate obligation.
