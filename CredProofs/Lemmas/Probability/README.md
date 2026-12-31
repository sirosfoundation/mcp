# Probability lemmas

[Variation](Variation.lean) imports the probability results from VCVio. The modules below use them without importing concrete credentials.

| Module | Responsibility |
|---|---|
| `Bind` | A bound on a continuation at a supported good prefix, with a separate charge for the bad prefix. |
| `Distance` | Equality at a supported public parameter, distance under common postprocessing and a comparison with differing continuations. |
| `Independent` | Coordinate support, failure and distance for finite heterogeneous products. Include the empty product. |

See [the declaration inventory](../../../Evidence/ScopeDeclarations.tsv) for the other probability lemmas. Registration, a specific slot, a security game or a family witness belongs above this layer.
