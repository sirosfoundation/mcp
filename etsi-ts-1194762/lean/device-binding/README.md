# Device authentication for a BBS presentation

The verifier accepts one credential with date-range, pseudonym and device-binding
proofs. The event bounded below is acceptance when the enrolled device did not
sign the exact presentation-bound message during the original pass. The model
uses one honest, randomly keyed P-256 device with randomized ECDSA. A fixed BBS
issuer records successful issuances for that enrollment before the request
nonce is sampled. Device signing remains available on the original pass and
on every replay. The device verifier checks the individual sub-proof equations
in mode 1, for either challenge profile.

## G9 · Four-entry presentation unforgeability

The original-run verifier reads one BBS credential and three entries from one
registered presentation. The win event is acceptance under the issuing key
and the sampled request nonce when **no single successful issuance** in the
pre-nonce log satisfies the raw disclosures, the packed date interval, the
polynomial pseudonym relation and the device signature relation together.
The device signature verifies on the retained message under the key encoded
by that record’s designated signed limbs. A separate authentication game
tracks who actually signed and when.

| Statement | File |
|---|---|
| Original-output probability bound, `realLayoutRomUnforgeability` | [G9OriginalUnforge.lean](DeviceBinding/G9OriginalUnforge.lean) |
| The four native verification calls and original win predicate | [CanonicalFourOriginalUnforge.lean](DeviceBinding/CanonicalFourOriginalUnforge.lean) |
| Executable one-credential, three-plugin request and presentation reader | [G9WireOutput.lean](DeviceBinding/G9WireOutput.lean) |
| Original signed device message and issued key, `realLayoutIssuedDevice` | [G9OriginalUnforge.lean](DeviceBinding/G9OriginalUnforge.lean) |
| Issued packed date and ordered polynomial coefficients | [G9ScalarSatisfaction.lean](DeviceBinding/G9ScalarSatisfaction.lean) |

Let `q₁` and `q₂` bound the wallet’s logical oracle calls before and after the
nonce. The two explicit loss terms are `4q₁ / |Nonce|` and
`(q₂ + 8)·fourEll / |Answer|`. Four verifier reads explain the change of
budget from `q₂` to `q₂ + 4` in the socket reduction. Its extraction charge
includes a further four positions. The other terms are the named BBS forgery,
issuer-key recovery, generator relation, raw encoding collision and plugin
break experiments. The polynomial pseudonym’s break event has probability
zero. At a shared registered attribute kind, a scalar word is canonical and
injective. A collision between two distinct admissible words of that kind
requires two distinct OCTETS inputs with the same encoded scalar.

### Application premises

- One registered issuer, schema and credential layout supply the signed
  positions, ordered generators, domain and disclosure decoder. The pairing
  satisfies the stated nondegeneracy condition. Only issued vectors admitted
  by the attribute handlers and successfully signed enter the log. The
  selected seed scalars are nonzero and the device limbs encode a valid key.
- The verifier uses the configured DATE parameters, polynomial scope, EPH
  parameters, and an injective nonce encoding. Request registration checks
  the shape, context, nonce length, issuer and schema. The port verifies the
  range of the packed scalar. Interpreting it as a particular civil date
  also uses the schema's issuance-time `DatePackedEncode`. The polynomial
  interpretation uses the ordered seed vector emitted by `NymSeedEncode`.
- The bound uses the classical logical mixed-challenge random oracle for both
  device profiles. Direct SHA-256, XMD, SHAKE, scope hash functions and the
  device-message digest require their registered primitive interpretations
  when relating this result to a physical implementation. The ACL2 date,
  pseudonym and device procedures have individual correspondence results.
  Equivalence of one combined ACL2 dispatch with this four-entry verifier
  remains a separate statement.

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
