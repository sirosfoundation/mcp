# Concrete applications

The paper defines some operations through a scheme citation and others through their mathematical formalization. The [candidate appendix](../Evidence/PaperProposals/concrete-algorithms.tex) makes the proposed interpretation explicit. It is separate from the manuscript. The [decision register](../Evidence/GapDecisions.tsv) gives relevant paper lines, alternatives, costs, and the links affected by narrowing the scope.

| Part | Statement | Application |
|---|---|---|
| Issuer | [Issuers](../CredProofs/Paper/Concrete/Issuers.lean) | [Registrations](../CredProofs/Security/Concrete/Registration.lean) and [private BBS supplier](../CredProofs/Security/Concrete/Supplier.lean) at the BLS scalar order. The PS draw already uses seven nonzero coordinates. |
| Predicate views | [Native](../CredProofs/Paper/Concrete/Native.lean) | [Overlap](../CredProofs/Security/Concrete/NativeRead.lean) and [disjoint positions](../CredProofs/Security/Concrete/DisjointFamily.lean) use their own signed offsets and digest. [DATE alone](../CredProofs/Security/Concrete/DateOnly.lean) has a separate reader. |
| Privacy | [Privacy](../CredProofs/Paper/Concrete/Privacy.lean) | [Held PS](../CredProofs/Applied/HeldReuse.lean) uses an auxiliary BBS comparison. [Keyed observations](../CredProofs/Applied/FullKeyed.lean) distinguish two real wallets from a public simulator. |
| After shows | [Attribution](../CredProofs/Paper/Concrete/Attribution.lean) | [Four applications](../CredProofs/Applied/RegisteredRows.lean) instantiate the conditional theorem under their own registration and strategy assumptions. |

### How to read the main implication

1. [Accounting](../CredProofs/Schemes/Accounting.lean) defines the real prehistory, public provider, switched execution and residual event. The provider plays a delayed program, with successful rows, refusal handling and actual calls retained.
2. [Installation](../CredProofs/Schemes/Installation.lean) requires an eager-prefix identity in law, admitted rows, a private auxiliary law, reached-display bounds, refusal splitting, growth, replay layout, preservation of a tested report and literal equality of the provider program with the delayed program. The interpreter charges signing and verification as it runs. The resulting caps are conclusions of the statement. The replay premises additionally name the actual trace, random partner order and local resolution.
3. [After shows](../CredProofs/Paper/Concrete/Attribution.lean) puts the terminal recovery bound, exposure ceiling, provider budgets and expected executions in the conclusion. [The comparison](../CredProofs/Applied/AfterShows.lean) charges earlier contacts and signing effects. Equality with the provider program identifies the delayed law only.
4. U18–U28 in the [obligation list](../Evidence/Obligations.tsv) separate the sampler, each realization by unfolding, controllers, readers, honest tapes and privacy. U29–U33 identify the typed installations and supported draws. The [concrete index](../Evidence/R5/Realizations.tsv) points to the checked applications. The [finite tests](../Audit/Sanity/README.md) have a separate purpose of checking consistency of the premises.

The locked D.A surface records the four interval comparisons in `Layout.intervals`. The [eligibility example](../CredProofs/Security/Concrete/RangeExample.lean) and [joint bound](../CredProofs/Applied/RangeJoint.lean) now establish the fresh presentations, exclusion of the other record and acceptance bound separately. The [additional cases](../Evidence/Release.md) include operationally bounded DATE search and the two-request keyed privacy experiment. No byte format, physical hash or implementation validation follows.

### What the concrete definitions buy

The [honest executions](../CredProofs/Schemes/HonestCores.lean) include signing, fresh masks and distinct tagged challenges. They score one empty-table attempt and address reconstruction. They preserve the success event only. A transcript, an observation at an occupied address or a history comparison requires separate reasoning. The auxiliary guard statements have different premises.

In the [multi-holder interpreter](../CredProofs/Schemes/Multiple.lean) registration returns the point before the vector choice. One holder can have several credentials. A first release must fit in the remaining budget as a unit. A verified rejection still spends one authorization and performs all four reads. The [finite tests](../Audit/Sanity/MultipleTest.lean) distinguish those actions, a cached release and an unlogged holder–vector pair.

[Provider](../CredProofs/Schemes/Provider.lean) selects both the signature and the auxiliary input type. A registration uses one scalar field for key generation, signing, scoring and the order in the bound. Fix the public strategy before drawing the key. A point mass gives the fixed-key case. Uniform issuer laws give the sampled cases. Signing coins retain their specified law in either case.

The service obtains credentials only via `Installation.issue`. PS signs six values with seven nonzero secret-key coordinates. BBS signs and scores with the same public domain and message base. Its one-time [supplier](../CredProofs/Schemes/Supply.lean) draws the auxiliary vector and signs it privately. Only the derived pair reaches the simulator. The vector goes to the provider ledger. The keyed profiles sign and score the same parsed holder point and vector. The public readiness coin and the true signer use separate draws. The [keyed service](../CredProofs/Security/Concrete/ReadyService.lean) and [public services](../CredProofs/Security/Concrete/PublicService.lean) establish the corresponding signature laws. The [row guide](../Evidence/R5/Realizations.md) lists the residual assumptions.
