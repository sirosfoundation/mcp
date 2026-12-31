# Credential and predicate evidence

The security layer proves facts about the installed algorithms using
the foundational types, primitives, models, schemes and supporting lemmas.
[The import check](../../Audit/layers.py) keeps paper statements, generic
composition proofs and final application proofs outside this layer.

| Question | Entry points |
| --- | --- |
| What does the signer do on exceptional inputs? | [BBS](Issuer/BbsRegistration.lean), [PS](Issuer/PsRegistration.lean), [keyed](Issuer/KeyedRegistration.lean) |
| What is the shared predicate result? | [Interval](Predicates/Interval.lean), [polynomial](Predicates/Polynomial.lean) and [family](Predicates/Family.lean) |
| Which signed positions are selected? | [Disjoint](Concrete/DisjointFamily.lean) and [overlap](Concrete/NativeRead.lean) |
| Where are application and generic proofs joined? | [Concrete results](../Results/Concrete.lean) and the [dependency audit](../../Audit/Reuse.lean) |

The single-wallet evidence retains issuer-specific exceptions and admission
rules. The interleaved multi-user controller is outside this edition.
