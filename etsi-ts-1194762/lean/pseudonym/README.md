# Pseudonym plugin proofs for Annex A.7.4

These proofs cover the one-round `pseudonym/1` plugin, its use with a single BBS credential, and two games about its public output. The socket instance uses the CFRG `-05` polynomial derivation and a pair extractor over individual openings. Other plugins in that extraction or unforgeability theorem must also supply compatible pair contracts. The profile admits 1 to 64 seed scalars.

| Result | Main declarations | Scope |
| --- | --- | --- |
| PM-1 through PM-7 and PM-TOP | [ACL2 pseudonym books](../../acl2/a7/pseudonym), including [`pm-top`](../../acl2/a7/pseudonym/top.lisp) | Strict encoding, both directions of verifier acceptance (`pm-2-verify-accepts-iff`), canonical output (`pm-2-verify-output`), honest proofs that return, per-coordinate extraction, fixed-challenge simulation on accepted masks, and challenge binding. On the signature branch the extracted coefficient vector equals the selected signed messages, or distinct Pedersen openings give a discrete logarithm. The checked pseudonym encodes the scope point multiplied by the polynomial evaluated by Horner’s rule. |
| PM-SOCK completeness | [`pmS1`](Pseudonym/SocketInstantiation.lean) | On an admitted statement and a valid witness, the nonidentity mask check contributes an abort probability of at most `1 / card F` for one attempt with uniform masks. The decoded statement requires a nonidentity scope point and excludes both the identity and the ciphersuite base point as public pseudonyms. The socket retains the other components’ abort bounds and the assembly premise. |
| PM-SOCK joint knowledge soundness | [`pmS2Pair`, `pmS2SignedNym`, `pmHashMultOne`](Pseudonym/SocketInstantiation.lean) | Extracts from a common accepted presentation. The stronger conclusion gives the encoding of `OP · f(z)` on the signature branch, with each signed coefficient selected by its designated index and the public parameters determining `OP` and `z`. The scalar `z` may be zero. The profile must match the modeled public fields, ordered commitments, index wiring and challenge encoding. Multiplicity one requires separation across possible outputs for the fixed layout. |
| PM-SOCK unforgeability | [`pmUnforge`](Pseudonym/SocketInstantiation.lean) | Issuance precedes the fresh nonce. Under issuance, domain, and binding premises, the bound includes nonce guessing, extraction loss and the named reductions. This slot has no separate plugin break term. |
| PM-SOCK privacy | [`pmS3`, `pmS3Prime`](Pseudonym/SocketInstantiation.lean) | Witness privacy requires equal joint public-data distributions. Honest-issuer zero knowledge requires a simulator of the joint public data including the pseudonym. The local simulator has zero distance under uniform masks, and a fixed first message has probability at most `1 / card F` for a nonempty seed and nonidentity blinding generator. |
| PM-PQ | [PolynomialThreshold.lean](Pseudonym/PolynomialThreshold.lean) | For normalized discrete logs from a common seed, distinct scalar points give rank `min(t,k)`. Fewer than `k` points leave a full-field fiber of size `r^(k−t)`; `k` distinct points determine the seed. A further point checks consistency. For a fixed wrong candidate and an independent uniform scalar point the false-match bound is `(k−1)/r`. On a nonempty accepted support, the denominator is its size. Distinct scopes can hash to the same scalar, and zero is a valid point. |
| PM-DDH | [`Polynomial.pm_ddh_accepted`, `Polynomial.pm_ddh_users_accepted`, `Polynomial.pm_ddh_users_bound`](Pseudonym/UnlinkabilityDDH.lean) | Classical static DDH for public pseudonym outputs at a finite fixed set of scope inputs. Scopes have independent uniform scalar points and uniform nonidentity group bases. Seeds are hidden, independent and coordinatewise nonzero. The comparison exposes rejection of identity and BP1, preserves repeated-scope equality, and shares the scope table across users. The user hybrid has one reduction per user. |

[PolynomialAgreement.lean](Pseudonym/PolynomialAgreement.lean) connects the Lean games. On a valid witness and nonidentity scope point, the unique normalized discrete log of the socket pseudonym equals the evaluation used by PM-PQ. The real PM-DDH game produces that same polynomial times its public scope point.

The ACL2 model uses `context_id = encode_pseudonym_params(config_id, verifier_input)` for both scope hashes. It takes the scope point DST from [CFRG draft `-05` §7](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bbs-per-verifier-linkability-05#section-7) (`ciphersuite_id || "H2G_HM2S_PSEUDONYM_"`) and appends `"VECT_NYM_SECRETS"` for the evaluation scalar in §8.3. The ETSI socket keeps its own challenge domain, envelope, individual commitments and issuer-known seeds. The decoded pseudonym must differ from the identity and `BP1`, the ciphersuite G1 base point. The mask commitment must differ from the identity.

The one-round socket prover charges one challenge query per attempt, including a rejected mask. An identity mask returns `none` in both the prover and the simulator. The ACL2 and Lean statements use separate models. The proof of the Lean results takes byte-to-point and index correspondence as premises. Concrete hash-to-curve, sampler bias, presentation-wide public-data simulation, and implementation correctness require separate evidence. An issuer that knows a user's seed can compute that user's pseudonym at any verifier scope.

## Verification

The package reuses [`socket`](../socket) and its pinned dependencies. From this directory, build with the repository toolchain and run the declaration audit.

```sh
lake build
lake env lean -DwarningAsError=true scripts/AxiomAuditPseudonym.lean
```

The clean polynomial package build and audit checked 574 declarations in ten modules, including 83 required theorems. The upstream socket audit covers 1,911 declarations and all 32 socket top theorems. ACL2 certified all 82 Annex A books from source and loaded them in one session.

The audit checks every declaration in the imported pseudonym modules, including private declarations. It also checks that the named results are theorems in their expected modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

From the repository root, certify all Annex A ACL2 books from source and load them together with ACL2 8.7.

```sh
JOBS=1 bash etsi-ts-1194762/check.sh
```
