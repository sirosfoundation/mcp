# Pseudonym plugin proofs for Annex A.7.4

These proofs cover the one-round `pseudonym/1` plugin, its use with a single BBS credential, and two games about its public output. The socket instance uses the CFRG `-05` polynomial derivation and a pair extractor over individual openings. Other plugins in that extraction or unforgeability theorem must also supply compatible pair contracts. The profile admits 1 to 64 seed scalars.

| Result | Main declarations | Scope |
| --- | --- | --- |
| PM-1 through PM-7 and PM-TOP | [ACL2 pseudonym books](../../acl2/a7/pseudonym), including [`pm-top`](../../acl2/a7/pseudonym/top.lisp) | Strict encoding, verification, honest proofs that return, per-coordinate extraction, fixed-challenge simulation on accepted masks, and challenge binding. On the signature branch the extracted coefficient vector equals the selected signed messages, or distinct Pedersen openings give a discrete logarithm. The checked pseudonym encodes the scope point multiplied by the polynomial evaluated by Horner’s rule. |
| PM-SOCK completeness | [`pmS1`](Pseudonym/SocketInstantiation.lean) | On an admitted statement and a valid witness, the nonidentity mask check contributes an abort probability of at most `1 / card F` for one attempt with uniform masks. The decoded statement requires a nonidentity scope point and excludes both the identity and the ciphersuite base point as public pseudonyms. The socket retains the other components’ abort bounds and the assembly premise. |
| PM-SOCK joint knowledge soundness | [`pmS2Pair`, `pmS2SignedNym`, `pmHashMultOne`](Pseudonym/SocketInstantiation.lean) | Extracts from a common accepted presentation. The stronger conclusion gives the encoding of `OP · f(z)` on the signature branch, with each signed coefficient selected by its designated index and the public parameters determining `OP` and `z`. The scalar `z` may be zero. The profile must match the modeled public fields, ordered commitments, index wiring and challenge encoding. Multiplicity one requires separation across possible outputs for the fixed layout. |
| PM-SOCK unforgeability | [`pmUnforge`](Pseudonym/SocketInstantiation.lean) | Issuance precedes the fresh nonce. Under issuance, domain, and binding premises, the bound includes nonce guessing, extraction loss and the named reductions. This slot has no separate plugin break term. |
| PM-SOCK privacy | [`pmS3`, `pmS3Prime`](Pseudonym/SocketInstantiation.lean) | Witness privacy requires equal joint public-data distributions. Honest-issuer zero knowledge requires a simulator of the joint public data including the pseudonym. The local simulator has zero distance under uniform masks, and a fixed first message has probability at most `1 / card F` for a nonempty seed and nonidentity blinding generator. |
| PM-PQ (indexed-base baseline) | [`ideal_full_row_rank_probability`, `seedFiber_card`, `existsUnique_seed_of_square_full_rank`, `false_grouping_probability`, `accepted_false_grouping_profile_distance`](Pseudonym/ThresholdPQ.lean) | Once discrete logs are available, the rank of the observations determines the dimension of the full-field solution space. The exact false-match probability `1 / card F` assumes a fixed wrong candidate and a fresh independent full-field row. Conditioning on the profile’s acceptance checks can change that probability. [ThresholdBounds.lean](Pseudonym/ThresholdBounds.lean) gives rank failure at most `t / card F` and nonzero-seed prior distance at most `k / card F`. |
| PM-DDH (indexed-base baseline) | [`pm_ddh_accepted`, `pm_ddh_users_accepted`, `pm_ddh_users_bound`](Pseudonym/UnlinkabilityDDH.lean) | Static DDH for public pseudonym outputs at a finite fixed set of scopes with ideal random bases and hidden, independently sampled nonzero seeds. The same seed and scope inputs give the same public pseudonym, which observers can link by equality even with fresh proof masks. The multi-user reduction shares the public bases and incurs a factor in users, with no factor in scopes. |

The ACL2 model uses `context_id = encode_pseudonym_params(config_id, verifier_input)` for both scope hashes. It takes the scope point DST from CFRG draft `-05` §7 (`ciphersuite_id || "H2G_HM2S_PSEUDONYM_"`) and appends `"VECT_NYM_SECRETS"` for the evaluation scalar in §8.3. The ETSI socket keeps its own challenge domain, envelope, individual commitments and issuer-known seeds. The decoded pseudonym must differ from the identity and `BP1`, the ciphersuite G1 base point. The mask commitment must differ from the identity.

The one-round socket prover charges one challenge query per attempt, including a rejected mask. An identity mask returns `none` in both the prover and the simulator. The ACL2 and Lean statements use separate models. The proof of the Lean results takes byte-to-point and index correspondence as premises. Concrete hash-to-curve, sampler bias, presentation-wide public-data simulation, and implementation correctness require separate evidence. An issuer that knows a user's seed can compute that user's pseudonym at any verifier scope.

## Verification

The package reuses [`socket`](../socket) and its pinned dependencies. From this directory, build with the repository toolchain and run the declaration audit.

```sh
lake build
lake env lean -DwarningAsError=true scripts/AxiomAuditPseudonym.lean
```

Run the audit to obtain the declaration and required-theorem counts for this revision. The upstream socket audit covers 1,911 declarations and all 32 socket top theorems. ACL2 certified all 82 Annex A books from source and loaded them in one session.

The audit checks every declaration in the imported pseudonym modules, including private declarations. It also checks that the named results are theorems in their expected modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

From the repository root, certify all Annex A ACL2 books from source and load them together with ACL2 8.7.

```sh
JOBS=1 bash etsi-ts-1194762/check.sh
```
