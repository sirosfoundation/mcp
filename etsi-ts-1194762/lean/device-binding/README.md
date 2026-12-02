# Device authentication for a BBS presentation

The verifier accepts one credential with date-range, pseudonym and device-binding
proofs. The event bounded below is acceptance when the enrolled device did not
sign the exact presentation-bound message during the original pass. The model
uses one honest, randomly keyed P-256 device with randomized ECDSA. A fixed BBS
issuer records successful issuances for that enrollment before the request
nonce is sampled. Device signing remains available on the original pass and
on every replay. The device verifier checks the individual sub-proof equations
in mode 1, for either challenge profile.

## What Lean proves

[`randomKeyPreNonceNativeAuthentication`](DeviceBinding/PreNonceKeyAverage.lean)
bounds the event in the native ideal model. A device query returns the binding
digest and all sub-challenges together. For at most `q` public challenge
queries and `s` device signing calls per pass, and a cap of `T > 0` additional
passes, the bound is the sum of the following terms.

| Term | Meaning |
|---|---|
| `(q + 8) ℓ/N` | Joint extraction loss. Each of the four slots accounts for one recorded challenge and one verifier lookup. |
| Credential or commitment break probability | The extracted pairs yield a break event in the credential or commitment model. |
| Strong ECDSA forgery probability | The reduction makes at most `(T + 1)s` signing calls. Freshness is tested against its full log, identifying `(r,sigS)` with `(r,−sigS)`. |
| `2Ts/(n − 9)` | A fresh replay signature has the original nonce point or its negative. Here `n` is the P-256 group order. |
| `(q + 9)/T` | Probability charged for stopping at the replay cap. |

Here `ℓ` bounds the number of incompatible answers for each fixed answer and
`N` is the common answer-space size. For the recommended 64-, 96- and 128-bit
limbs, `ℓ/N < (a · 2^90 + 1)/2^218` with `a = 9, 7, 1`, respectively.
This rate applies to the extraction term. [Rate theorem](DeviceBinding/MixedRates.lean)

## What a concrete verifier must supply

| Premise | Where it enters |
|---|---|
| `hwired` | Each plugin uses its designated core commitments. [`socket_wired`](DeviceBinding/CanonicalFourSocket.lean) reduces this to agreement of the decoded core commitments and wiring for the two scalar plugins. |
| `hpositions` | The accepted request maps each device limb to its issued signed-message index. This is the EV-3 correspondence at the verifier boundary. |
| `hNonce` | The request checked by the verifier carries the injective encoding of the freshly sampled nonce. [Original-pass nonce check](DeviceBinding/PreNonceAuthentication.lean) |

The [hash-only bridge](DeviceBinding/ChallengeBridge.lean) compares the device
tuple with separate ideal root and derivation oracles. At proof commit
`5089b01` the authentication theorem uses the native tuple. Applying it to
the Annex A bytes also requires matching the actual hash inputs, projections
and verifier checks. The [ACL2 device books](../../acl2/a7/device-binding)
model the procedures. Matching statements between ACL2 and Lean is a manual
review step. Device privacy, deterministic signing and end-to-end running time
are outside this authentication result.

## Reproduce the Lean audit

Run these commands from this package directory with the pinned Lean toolchain.

```sh
lake build
lake env lean scripts/AxiomAuditDevice.lean
```

At `5089b01`, the Mac source rebuild and independent circuit build audited
3,007 declarations in 93 modules using only `propext`, `Classical.choice` and
`Quot.sound`. Human review of the final authentication statement is pending.
