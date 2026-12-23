# Concrete applications under review

The paper defines some operations through a scheme citation and others through their mathematical formalization. The [candidate appendix](../Evidence/PaperProposals/concrete-algorithms.tex) makes the proposed interpretation explicit. It is separate from the manuscript. The [decision register](../Evidence/GapDecisions.tsv) gives relevant paper lines, alternatives, costs, and the links affected by narrowing the scope.

| Part | Read first | What remains to demonstrate |
|---|---|---|
| Issuer | [Issuers](../CredProofs/Paper/Concrete/Issuers.lean) | Instantiate the key laws and the BBS private supplier at the BLS order. Only changes between issuer laws incur the seven-coordinate term. |
| Predicate views | [Native](../CredProofs/Paper/Concrete/Native.lean) | Connect the native reader, eligible preparations and guard conditions to each wallet. Preserve the selected order and the actual sharing of commitments. |
| Privacy | [Privacy](../CredProofs/Paper/Concrete/Privacy.lean) | Supply the common public rule, the exposure comparison and the distribution of each profile. Include verifier output, stops and the specified cache observations. |
| After shows | [Attribution](../CredProofs/Paper/Concrete/Attribution.lean) | Prove the conditional implication and separately realize the four installations. |

### How to read the main implication

1. [Accounting](../CredProofs/Schemes/Accounting.lean) defines the real prehistory, public provider, switched execution and residual event. The provider plays a delayed program, with successful rows, refusal handling and actual calls retained.
2. [Installation](../CredProofs/Schemes/Installation.lean) requires an eager-prefix identity in law, admitted rows, a private auxiliary law, reached-display bounds, refusal splitting, growth, replay layout, preservation of a tested report and literal equality of the provider program with the delayed program. The interpreter charges signing and verification as it runs. The resulting caps are conclusions of the statement. The replay premises additionally name the actual trace, random partner order and local resolution.
3. [After shows](../CredProofs/Paper/Concrete/Attribution.lean) puts the terminal recovery bound, exposure ceiling, provider budgets and expected executions in the conclusion. The comparison between eager and delayed runs still needs proof. No provider equality is an equality between those two runs.
4. U18–U28 in the [obligation list](../Evidence/Obligations.tsv) separate the sampler, each realization by unfolding, controllers, readers, honest tapes and privacy. U29–U33 identify the real BLS installations and supported draws for later review. The [four small examples](../Audit/Sanity/README.md) check the antecedents of the implication jointly at finite parameters.

Appendix C.A stops at the four interval comparisons in `Layout.intervals`. The two presentations, the exclusion of incompatible records and the quantitative bound require their own realization. S08, S12, S13 and S22 retain only the claims listed in the register. No byte format, physical hash or implementation validation follows from this surface.

### What the concrete definitions buy

The [honest executions](../CredProofs/Schemes/HonestCores.lean) include signing, fresh masks and distinct tagged challenges. They score one empty-table attempt and address reconstruction. They preserve the success event only. A transcript, an observation at an occupied address or a history comparison requires separate reasoning. The auxiliary guard statements have different premises.

In the [multi-holder interpreter](../CredProofs/Schemes/Multiple.lean) registration returns the point before the vector choice. One holder can have several credentials. A first release must fit in the remaining budget as a unit. A verified rejection still spends one authorization and performs all four reads. The [finite tests](../Audit/Sanity/MultipleTest.lean) distinguish those actions, a cached release and an unlogged holder–vector pair.

[Provider](../CredProofs/Schemes/Provider.lean) selects both the signature and the auxiliary input type. A registration uses one scalar field for key generation, signing, scoring and the order in the bound. Fix the public strategy before drawing the key. A point mass gives the fixed-key case. Uniform issuer laws give the sampled cases. Signing coins retain their specified law in either case.

The service obtains credentials only via `Installation.issue`. PS signs at seven nonzero coordinates. BBS signs and scores with the same public domain and message base. Its one-time [supplier](../CredProofs/Schemes/Supply.lean) draws the auxiliary vector and signs it privately. Only the derived pair reaches the simulator. The vector goes to the provider ledger. The keyed profiles sign and score the same parsed holder point and vector. The public readiness coin and the true signer use separate draws. The general conditional signature law and the real enrollment policy still require proof.
