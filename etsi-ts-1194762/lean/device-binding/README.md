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

[`randomKeySeparateDeviceAuthentication`](DeviceBinding/DerivedAuthentication.lean)
proves the same authentication guarantee with separate ideal device-root,
derivation and scalar oracles and a live randomized signer. Here `q = qH + qS`,
where `qH` counts prover root queries and `qS` counts scalar queries. The
theorem adds `(qH + 1)(qH + 1 + qG)/2^256` for the original pass, with one
verifier root lookup and at most `qG` prover derivation queries. The signing
budget and pre-nonce issuance log carry through the change of oracles.

## What a concrete verifier must supply

| Premise | Where it enters |
|---|---|
| `hwired` | Each plugin uses its designated core commitments. [`socket_wired`](DeviceBinding/CanonicalFourSocket.lean) reduces this to agreement of the decoded core commitments and wiring for the two scalar plugins. |
| `hpositions` | The accepted request maps each device limb to its issued signed-message index. This is the EV-3 correspondence at the verifier boundary. |
| `hNonce` | The request checked by the verifier carries the injective encoding of the freshly sampled nonce. [Original-pass nonce check](DeviceBinding/PreNonceAuthentication.lean) |

The retained and wire authentication wrappers take the device attribute's limb
bit width from the registered schema. Acceptance checks that this width agrees
with the transfer configuration and that the registered parameters encode that
configuration. The reader uses the credential's separate message count `L` to
bound signed indices. It checks the nonce in the retained device message against
the verifier's sampled nonce, reads the committed index and point vectors from
the selected credential, and checks the index vector against the registered
layout. The core and device ports share these decoded commitments. The wire
wrapper reads the first messages and responses from the same EPH proof.
The caller supplies the registered request and the connection between the
outer presentation and the retained message and proof. Concrete G1 and Tom
decoding, BBS extraction soundness, and scalar-plugin wiring remain premises.
[Wire authentication](DeviceBinding/AcceptedWireLiveAuthentication.lean)

`WirePorts.verifierReadsCredential` recovers the outer `ctx` and the selected
credential's `issuer_pk`, serialized `header` and serialized `disclosed` values
from the same retained environment as the core commitments. `frameEnvelope`
and `frameCredential` produce the A.7.1.8 field framing with readback proofs
for values that fit their wire lengths.
`scopedWireLiveCredentialAuthentication` applies the live credential bound
to a verifier that also checks the retained context and issuer-key bytes. The
caller supplies the expected request context and encoding of the typed BBS
issuer key. `WirePorts.verifierReadsBbsInputs` starts from the retained
canonical Annex envelope and its credential frame in request order. Its
producer premise relates the external Annex verifier's bytes to the Lean
retained statement. The theorem reads back the A.7.1.5 header formed from the
independently encoded issuer schema and decodes the ascending A.7.1.8
disclosures to the actual typed BBS port's list. The frame bounds cover
lengths and the signed indices, and the scalar reader checks the original
32-octet integers against the BLS group order. The interpretation of the
encoded schema and the BBS domain calculation still enter through the
caller's BBS port and the concrete verifier correspondence.
`retainAnnexEPH` builds the device message from the verifier environment,
registered request, nonce and fields of the original EPH proof. It uses the
same retention code as the byte-input reader. When this producer supplies
the wire port statement, `WirePorts.producedEnvelope` derives its
canonical-envelope premise. `frameRequestContext` also constructs the outer
context from the audience and encoded body of the public verifier request.
`WirePorts.verifierReadsReframedCredential` derives exact envelope and
selected-credential framing from any successful use of the existing wire
reader. The Tom-256 wire decoder uses the concrete affine curve over its
certified prime field. Successful decoding returns a point whose canonical
compression reproduces the original bytes, including the identity case.
`tom_order_annihilates` certifies the scalar modulus for the entire concrete
curve, so every retained Tom point has the genuine `TomScalar` action.
Both registered verifier Pedersen generators have that full prime order.
The E1 and E2 readers use the concrete BLS12-381 curves over the certified
base field and its quadratic extension. They check `[r]P = 0` and exact
re-encoding before returning a subgroup element. The E1 caller chooses its
identity policy, and the E2 issuer-key reader always excludes the identity.
E2 compression is injective, so an accepted comparison with the native
BBS port's compressed issuer key identifies the same subgroup point.
`retainConcreteAnnexEPH` produces a `CheckedEPH` for the verifier wire port
and decodes the selected credential's E2 key. For any successful retained
output, `ConcreteRetainedEPH.blsInputs_exact` recovers the original selected
issuer-key bytes and the complete ordered `D` bytes by re-encoding the
points from that same credential frame. The pinned fixture also checks that
this path keeps the original signing input and EPH proof and rejects an
identity issuer key in the selected credential. `retainConcreteAnnexEnvelope`
reads the serialized verifier envelope and preserves its exact bytes and
EPH proof. `WirePorts.verifierReadsConcreteEnvelope` ties those inputs to
the actual commitment projection when the wire port uses the produced
statement and proof. `concreteScopedWireLiveCredentialAuthentication`
instantiates the live bound with both concrete point readers and the
registered Tom-256 generators. `checkConcreteEPH` runs the existing native
verifier equations on those retained inputs with supplied hash and challenge
replies, and `checkConcreteEPH_iff` identifies that result with the typed
verifier's check. `retainPresentationEPH` reads the original BCDP
presentation in request order and checks the selected credential and plugin
before retaining the EPH proof. It checks every raw BBS proof word at the
selected credential's expected dimensions and uses the original ordered
commitment bytes. It compares the selected frame with the independently
supplied request context, issuer key, schema, signed positions, and mapping
of disclosed raw values to BLS scalars. `readBbsVerifierInput` supplies the
original raw proof's typed first points and scalar responses, the disclosed
values, and the original signed indices to `Agm.Bbs`. It constructs the
domain and challenge payloads using the retained credential and the native
`T1`, `T2` and commitment recomputations. `checkRetainedBbs_iff` identifies
acceptance with the typed BBS checks at the selected issuer and the challenge
hash at that exact payload. Hash-to-scalar and the concrete bilinear pairing
enter through explicit primitive interfaces. `checkBbsAndEph_extracts`
derives both native checks, the common typed G1 commitments and the
registered signed indices from one successful wire verification. Given a
second checked BBS transcript at the same first message and a different
challenge, `extractBbsCore_sound` proves the socket's CD-10 result at an
honest issuer key with nondegeneracy at `BP2`. The specialization uses the
existing BBS linear equations and proof of signature meaning.
`bbsScalarVerifierPort` and `bbsScalarCorePort` instantiate the concrete
BBS slot. The port limits the statement to the fixed issuer and request and
uses equal, typed commitment counts. `bbsPortPayload_inj` proves that its
canonical Annex payload identifies the full statement and first message on
that domain. `readBbsVerifierInput_portAccepts` bridges the checked original
wire proof to that exact address and native slot acceptance.
`bbsEphPreNonceVerifier` assembles these concrete slots in the existing
four-slot verifier. The EPH signing preimage comes from the original output,
which carries its own proof bytes independently of the BBS statement.
`readBbsEphOutput_of_combined` constructs this native output at the decoded
configured issuer. The native verifier reads the same BBS challenge and EPH
logical addresses and shares the same typed commitments and registered
positions. Its acceptance equivalence leaves the two other scalar checks
and the exterior verifier checks at their existing interfaces. The other
plugins also supply their native wiring.

The separate-oracle theorem addresses the root by a logical device key.
Relating it to the wire input containing the inner message digest requires a
further composition. The [ACL2 device books](../../acl2/a7/device-binding)
establish the encoding and byte order, including intentional digest reuse
and cases where XMD calls share a SHA-256 input. The [Lean projection
theorem](DeviceBinding/ConcreteChallengeProjection.lean) checks how those word
widths and field projections fit the typed challenge. The ACL2–Lean statement
match is manual. Relating separate ideal interfaces to a shared SHA-256
primitive also requires a probability argument for repeated and previously
queried inputs. Device privacy, deterministic signing and end-to-end running
time are outside this authentication result.

## Credential issuance after the request nonce

`liveIssuerNativeAuthentication` opens a BBS credential port to the original
presentation client and its replays. Every successful request binds the same
enrolled device key at the designated signed positions. The fixed-key native
theorem retains the usual challenge, replay and randomized P-256 signing
terms. Its break event checks a named socket break or a valid core signature
at an ineligible domain or limb vector. The latter remains fresh against
every successful credential call, including calls made only on a replay.
The finite eligibility enumeration occurs only inside the proof. Other device
enrollments are outside this game. The input correspondence and the concrete
work costs remain separate obligations.

## Multiple enrollments under one issuer

The [logged-device theorem](DeviceBinding/PresentationLoggedDevice.lean)
also applies when the verifier requests no account disclosure. Given a
compatible replay and a BBS vector found in the successful issuance log,
it recovers a signature on the original message and nonce point under the
P-256 key in that record, or yields a named extraction break. Two matching
logged vectors identify the same device point. Identifying that point with
a particular relying-party account requires an account policy.

In the account authentication experiment, the relying party selects Alice's
registered account before the presentation.
Its policy checks a disclosure at a designated signed position in the same
credential as the device-key limbs. One BBS issuer can issue many credentials
to Alice and to holders of different P-256 keys. The issuer writes the
account value into the signed vector and checks the requested key limbs at
issuance. Other holders can choose their key and propose their messages.
Only Alice's enrollment is assigned Alice's signed account value. The
[issuance procedure](DeviceBinding/MultiEnrollmentPreNonce.lean) logs every
successful request to the BBS signer. The
[two-account example](DeviceBinding/RegisteredAccountIssuanceExample.lean)
checks that a request with Bob's limbs and Alice's proposed account value
is admitted under Bob's own signed value.

The win event is acceptance for Alice on an exact message that her device
did not sign during the original pass. An ordinary presentation by Bob for
his own account is allowed. The caller can even request a credential containing Alice's public
limbs. Possessing that credential alone does not provide her device
signature. The credential oracle accepts pre-nonce requests. The caller at
that stage has randomness and BBS issuance access. During presentation the
adversary has the public hash interfaces and Alice's signing oracle, and
can make local signatures with its own keys. The experiment samples one honest randomized P-256
signing key for the target. Replays retain the issuance and signing history
required by each reduction. The bound is for one previously selected target.
The number of other registrations contributes no target-selection factor.

The [original byte reader](bridge/MultiEnrollmentRegisteredOctetsRead.lean)
checks both the literal registered octets in the selected credential and the
corresponding signed scalar at the configured position. The
[selected-reader and full-source bounds](bridge/MultiEnrollmentRegisteredOctetsAuthentication.lean)
start from the original account-checked message. The full-source variant
uses the existing interpretation of the source verifier and its accepted
projections. Independently reviewing the ACL2/Lean correspondence remains
part of applying the source theorem. The
[registered account setup](DeviceBinding/RegisteredAccountSetup.lean) computes
the OCTETS-to-scalar map and the issuer domain using the public SHA-256
table used in verification and replay. SHAKE is a separate public oracle.
The [public-schema theorem](DeviceBinding/RegisteredOctetsPublicAuthentication.lean)
bounds the square of the original acceptance probability with six named games,
explicit extraction and public-hash losses, and the original replay budgets.
Three games charge a strong device-signature forgery, a Tom generator relation,
or a BLS device commitment relation. The others charge a BBS forgery, issuer
key recovery, or a BBS generator relation. The
[strong ECDSA experiment](DeviceBinding/RegisteredOctetsPublicStrong.lean)
gives its adversary the target public key and at most `2 * s` signing queries
when each pass uses at most `s`. This is the bound for this public-hash
reduction. The native bound above uses a different replay schedule.
Registration must distinguish other enrollment values from the target.
Checking an account holder's identity at registration is an application
responsibility. A revealed account value may link repeat presentations.
A hidden pseudonym or an application that accepts any valid device requires
its own way of identifying the account.

## Anonymous multi-enrollment game and approved recovery target

The [original game](DeviceBinding/AnonymousEnrollmentGame.lean) fixes one
issuer and one schema and verifies one credential in mode 1 under either
challenge profile. It samples a finite family of independent P-256 secrets.
The wallet may then propose any valid nonidentity controlled points, including
points related to the honest keys. The challenger aborts on any repeated
public point, including a controlled copy of an honest point. The game
keeps aborts in the unconditioned distribution. The same handle supports renewals with
one signing history per honest point. The [issuance policy](DeviceBinding/AnonymousEnrollmentRegistry.lean)
checks only the ordered signed device limbs and signs the supplied vector
unchanged. After registration and issuance the challenger samples the nonce
and offers only the indexed signer and public hash interfaces to the wallet. The verifier receives public inputs and
the single presentation, with no account selector or registry handle.
Direct SHA-256, XMD and ECDSA use the same public SHA-256 table. SHAKE uses a
separate public table.

The independent original-run event is the mode-1 reader accepting. The
retained projection carries the exact signed message, announced point K,
issuer domain, signed indexes and designated commitments. It also retains
the original presentation bytes and the original signing history for each
honest key. The reader is a port for the selected-byte and full-source
adapters. Its acceptance and projection still need to be tied to the
concrete verifier.

Peter approved the [extraction and accountability target](DeviceBinding/AnonymousEnrollmentAccountability.lean).
It scores the witness returned by an actual compatible-replay recovery on
that retained original. An explanation must match the full BBS vector with a
successful issuance under the original domain, supply openings of the
original EV-3 commitments at the fixed signed indexes, and validate the
recovered signature at the exact message and K under that issuance's key.
The issued limbs encode the canonical P-256 coordinates. When two explanations
assign different points, their derived limb coefficients differ at some
ordered EV-3 position. A finite scan of the returned openings identifies
the original core commitment and its signed index, along with both openings
under the same Pedersen generators and proofs that both open that commitment
to distinct messages. The canonical readback requires the accepted view to
use the original core's committed-index vector and decoded commitments.
An existential opening of a hiding commitment cannot identify the original
credential independently of recovery.

The probability proof remains on hold. A later reduction would bound the
probability that an accepting original has no explanation by checked break
events and explicit failure terms. It
must account for failures to find a compatible pair, replay exhaustion,
and inconsistent or missing joint recovery. A recovered unissued vector
with a valid BBS equation is a named BBS forgery. For an explanation at an
honest key, original freshness uses only that key's original message history.
Strong signature novelty uses that key's full history, including forwarded
replay calls. Replay signatures on the same message that hit K or its
reflection must be charged in this comparison. These are coupled recovery
claims. The approval covers the extraction and accountability target.
It gives no independent original-run probability bound for Alice and no
unlinkability claim.

The [three predicate traces](DeviceBinding/AnonymousEnrollmentExample.lean)
check Bob's valid self-presentation, Bob's signature failing to explain
Alice's credential while leaving her freshness unchanged, and Alice's own
signing response clearing her freshness. They use the same message and K
with concrete P-256 signatures and synthetic retained views.

## Reproduce the Lean audit

Run these commands from this package directory with the pinned Lean toolchain.

```sh
lake build
lake env lean scripts/AxiomAuditDevice.lean
```

`lake env lean --run scripts/CheckVerifierReadback.lean FIXTURE_BINARY_DIRECTORY`
checks the device message, nonce, EPH proof and BBS commitments of Annex fixture
001 and compares the four readback fields to its independent fixture values.
It also reconstructs the complete device message from independent fixture
inputs, including the original encoded schema and public request, and runs
the two-credential selector, wrong-scope, malformed framing and canonical
disclosure controls. The script names the required binary files.

At proof commit `8ec86a0`, the Mac source rebuild and independent circuit
build audited 3,293 declarations in 102 modules for the separate-oracle
theorem and the concrete word projections. The audit found only `propext`,
`Classical.choice` and `Quot.sound`. Human review of the authentication
theorems and their correspondence to the profile is pending.

`randomKeyLiveIssuerNativeAuthentication` samples the honest device key and the request nonce in the game. The client can request eligible credentials before and after the nonce. The ECDSA reduction forwards at most `(T+1)*per` signing queries. The verifier still has explicit wiring and signed-index premises, and issuance is restricted to the enrolled public key under a fixed BBS issuer.

`randomKeyLiveSeparateDeviceAuthentication` gives the same enrolled client separate ideal root, derivation and scalar ports together with a physical randomized signer. The bound adds `(qH+1)(qH+1+qG)/2^256` for the verifier and client on their original run. The inner message hash is a fixed function in this theorem.

`enrolledPresentationBreak_forge` charges a valid out-of-enrollment BBS signature under its issuer’s own domain to the ordinary BBS forgery experiment. Pre-issuance, the independently sampled nonce, and every native presentation replay share the real filtered signing port. The challenger samples the credential key. A fixed device key, fixed signature generators, one enrollment, and the explicit residual event for other domains and core or binding breaks delimit this comparison.
