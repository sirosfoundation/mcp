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

The strengthened theorem applies to every original acceptance under the issuing
key and sampled nonce, including presentations with a satisfying logged issuance.
The named extractor returns the BBS signature and full encoded vector, a raw
issuance from the original log, and the openings and witnesses returned by
each plugin. Their openings agree with the BBS openings at the registered
signed positions. The returned ECDSA signature verifies on the retained exact
message under that record's key and reconstructs the original point K.

On one execution, the probability of acceptance without a valid certificate
for that original is at most the sum above. The compatible-sibling extractor
uses at most `1 + (q₂ + 8)·fourEll` complete phase-2 prover runs in expectation.
Signing-log freshness belongs to the separate authentication theorem.
[Joint recovery theorem](DeviceBinding/G9JointRecovery.lean) ·
[Certificate fields and validity](DeviceBinding/G9ReturnedCertificate.lean)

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

## G2 · Honest completeness of the registered four-entry presentation

An honest wallet uses one BBS signature and the openings of its designated
commitments for packed date range, polynomial pseudonym and shared-bit device
binding. The device signs with randomized P-256 ECDSA in individual mode 1.
The four prover stages use one mixed challenge cache. BBS and the two scalar
plugins address their registered domains, and the device uses the original
presentation-bound message and EPH first message.

The paper endpoint, `registeredFourEntryCompleteness`, combines verification
of every returned transcript with the fresh-cache probability bound below.
Each raw disclosure must fit the registered verifier limit of 4,096 octets.
Once the registration matches, its configured dimensions give the remaining
wire-size bounds for every generated proof.
[Combined theorem](DeviceBinding/G2RegisteredCompleteness.lean)

**Successful outputs.** Given the public registration and framing bounds,
`registeredFourEntryWallet_success_reverifies` starts with the envelope
and presentation octets emitted by a successful run. The original G9
reader and all four individual verifier calls accept those bytes, using
the answers present in the returned cache. The verifier returns that
same cache. The theorem holds for any initial cache. Serialization adds
zero abort probability. [Byte verifier](DeviceBinding/G2FourAccept.lean)

**Failure probability.** For an admitted witness and an initially empty
challenge cache, `fourEntryHolder_abort_le` bounds the probability that the
typed wallet returns no presentation. Write `U` for the hidden BBS attribute
count, `N` for the number of core commitments, `r` for the BLS group order,
and `γ = ceil(2^384 / r) / 2^384`. The bound for uniform-field BBS masks is

```text
2/r + γ + (3+U+N)/r + γ + signerTail
    + (limbs · reps · 2 · lower/upper)^sets.
```

The first three terms cover two BBS randomizers, a zero BBS challenge and
zero responses. The second `γ` covers the pseudonym's identity mask before
its oracle lookup, with independent 48-octet masks. DATE succeeds for every
supplied range-proof tape when the signed value satisfies the interval.
The final two terms cover exhausted signer and transfer attempts in the
device state actually reached. Extra BBS attempts can only reduce the
first-attempt failure probability.

At each reached device state, the signer contribution takes the capped
retry bound
`(α + 8/(n−5) · (1−α))^cap`, where `n` is the P-256 order and `α`
is the probability over the salt that the configured message digest has a
zero signature representative. A fixed digest policy can give a large
`α`. The compositional theorem takes an upper bound valid at the reached
states. Admission includes a valid BBS signature, registered positions and
openings, a signed date in the requested interval, an admissible polynomial
pseudonym, and the enrolled device witness. Assuming a nonidentity
commitment base and independent uniform opening blindings, preparation adds
at most `N/r` for an identity core commitment. The registered device witness
takes each limb and its private blinding at the designated BBS commitment
position, including any positions shared with the scalar plugins.
[Device witness](DeviceBinding/G2RegisteredOpenings.lean)
[Holder and failure bounds](DeviceBinding/G2FourHolder.lean) ·
[Transfer bound](DeviceBinding/TransferHonestFailure.lean)

With 48-octet BBS draws reduced modulo the scalar order,
`fourEntryWideVerification_failure_le` adds `(U+N+5)·2^−128`
to the bound on a missing or rejected presentation. This charges one
sampler comparison for the first attempt at every retry cap. Both the
wide and uniform-field executions use the same original byte verifier.
The starting cache for this quantitative bound is empty.
[Sampler comparison](DeviceBinding/G2BbsWideSampler.lean) ·
[End-to-end bounds](DeviceBinding/G2VerificationProbability.lean)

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
## Public nonce-point distribution

[`signedNoncePoint_tv`](DeviceBinding/NoncePointPrivacy.lean) bounds the distance
between the public point reconstructed from an honest ECDSA response and a
key-independent uniform point among eligible P-256 generator multiples. The
bound is `4/(n − 5)`. The signer samples a fresh uniform usable nonce and
returns the original `s` representative, so the exact reconstructed point is
`kG`. Every nonzero signing secret and fixed message representative has usable
nonces.

[`deviceSignaturePointAttempt_tv`](DeviceBinding/NoncePointPrivacy.lean) models
one `DeviceSignature` attempt. It keeps the exact zero-representative retry
and accounts for the extra retry when `x(H_pt) = x(Q)`. For every fixed
representative and nonzero secret, the point-or-retry output has total
variation at most `8/(n − 5)` from the public sampler with the same
zero-representative retry. A successful real output supplies the mode-1
verifier's finite-point, nonzero-representative and nonzero reduced x checks.
The result covers the signature stage shared by the two challenge profiles.
[`cappedDeviceSignaturePoint_tv`](DeviceBinding/SignatureSaltPrivacy.lean)
includes the public 32-octet salt `nh`, its big-endian digest reduced modulo
`n`, and retry exhaustion after a cap of `N` attempts. For every fixed
public message construction and digest function, the distance is at most
`8N/(n − 5)`. The ideal cap exhaustion probability is `α^N`, where `α`
is the fraction of salts giving representative zero for that fixed digest
function. The real cap exhaustion probability is at most `α^N + 8N/(n − 5)`.
The signing policy here uses raw randomized ECDSA without low-S
normalization. A successful capped result supplies the exact public
signature-stage checks on its returned salt and representative.
[`cappedDeviceSignatureWithScale_projection`](DeviceBinding/SignatureSaltPrivacy.lean)
retains the actual signature's private `s/r` for later proofs. Removing that
scalar gives exactly the capped public law above.
[`SignatureRetry`](DeviceBinding/SignatureRetry.lean) gives the uncapped
first-success measure for fresh independent attempts under a fixed attempt
law. If its per-attempt failure mass is `p < 1`, almost surely a call
returns, and its output is exactly `p^N` in total variation from an
`N`-attempt cutoff that reports exhaustion. The measure can run through the
original randomized continuation with the average tail over the sampled
prefix. For the honest raw signer, a call can succeed exactly when some
salt gives a nonzero representative under the fixed digest. If `α` is its
fraction of zero representatives, the cutoff tail is bounded by
`(α + (1 − α)·8/(n − 5))^N`. An always-zero representative function has
no successful attempt.
The [local](DeviceBinding/SharedBitLocalPrivacy.lean) and
[native](DeviceBinding/SharedBitFSPrivacy.lean) uncapped real laws use the
same initially prepared Tom commitments and transfer and on-curve first
messages, and carry the selected signature's exact `s/r` into the link
proof. They add one cutoff-tail term to the respective simulator bounds.
The native theorem keeps the original entered addresses and final cache.
[`cappedSignaturePriorRoot_hit_le`](DeviceBinding/DevicePrivacyPrequery.lean)
bounds the chance that any candidate root key already appears in a fixed list
of `q` prior canonical queries by `(q + 8N)/(n − 5)`. Candidate sets share the
same `K`, so the prior-query term is charged once.
[`prepareTransferTomFirsts_collision_le`](DeviceBinding/TransferPrivacy.lean)
bounds any repeated selected Tom announcement among `a` independently
prepared sets by `a(a−1)/(2p)`, where `p` is the Tom scalar order. This
uses a nonzero Tom blinding generator and applies before response-based
selection. Downstream digest reuse and oracle-state composition still
require separate arguments.

[`transferLocalReal_sim`](DeviceBinding/TransferPrivacy.lean) gives an exact
simulator for one transfer entry at a fixed challenge, given its public
commitments. It includes the abort symbol with probability `2^(bx+bc) /
2^(bx+bc+bf)`. Successful simulated entries pass the parsed verifier's
transfer equations. [`sharedBitTransferSelection_eq`](DeviceBinding/TransferPrivacy.lean)
also keeps the first messages from every entered set, including failed sets,
while releasing only the responses of the first successful set. It gives
exact equality for the shared-bit profile and any fixed tape of typed
challenge words. Both commitment groups have cyclic generator relations in
this comparison. A further argument must derive the tape from the actual
announcements and handle oracle state. [`OnCurve.localReal_sim`](DeviceBinding/OnCurvePrivacy.lean) likewise gives an
exact simulator for the on-curve transcript at a fixed challenge, under the
cyclic Tom-group generator relation. Every simulated transcript satisfies the
parsed on-curve checks. [`PointAdditionPrivacy.real_sim`](DeviceBinding/PointAdditionPrivacy.lean)
also gives exact fixed-challenge simulation of a point-addition transcript
for a finite non-exceptional chord with the given commitment openings. The
simulator samples a fresh slope commitment and nonidentity `U1` and passes
the parsed point-addition checks. [`smResponseScalar_tv`](DeviceBinding/NoncePointPrivacy.lean)
bounds the shared-bit scalar response marginal by `2/(n − 1)` from a
uniform nonzero scalar, using the three exact `SMCommit` exclusions. The
real marginal gives the canonical nonzero scalar and finite opened point
checked by `SMRoundVerify`. [`SMPrivacy.real_sim_tv`](DeviceBinding/SMPrivacy.lean)
lifts that same distance to the complete fixed-challenge round, including both
point commitments, the selected opening and the PA transcript. Every simulated
round satisfies the exact parsed shared-bit checks. For the 128 rounds at a
fixed shared-bit challenge vector, the distance is at most `256/(n − 1)`.
[`LinkSMPrivacy.real_sim_tv`](DeviceBinding/LinkSMPrivacy.lean) keeps the same
freshly blinded `C_W` in the link and in every round and gives the same bound
for their combined view. The public simulator derives its `H_pt` commitment
from the exact `h` and `K`. `signing_implies_link` proves that an honest valid
signature gives a nonzero `zeta = s/r` and the link equation `Q + H_pt =
zeta · K`. Simulated link and round transcripts satisfy the parsed verifier
predicates. The prepared-state laws for transfer, on-curve, point addition
and shared-bit scalar multiplication separate sampling a common first
message from releasing responses at the selected challenge.
[`sharedBitSimulatedBody_verifies`](DeviceBinding/SharedBitVerifierPrivacy.lean)
assembles the locally sampled body from its successful transfer entries,
on-curve transcript and joint link/round transcript. With the valid public
configuration and signature-stage checks, the assembled body satisfies the
exact mode-1 `ParsedDeviceVerify` predicate at the given shared-bit words.

[`sharedBitSignatureTransfer_tv`](DeviceBinding/SharedBitPrivacyPrefix.lean)
combines fresh Tom commitment blinding, the capped signature stage and
transfer selection. Given the public BBS commitment list, its simulator
jointly produces `T`, the public `(nh, K)` and every entered transfer set's
announcements, together with the released response vector or the applicable
failure. The distance is at most `8N/(n − 5)`. The tape may depend on the
public `T`, `nh` and `K`.

[`SharedBitLocalPrivacy.real_sim_tv`](DeviceBinding/SharedBitLocalPrivacy.lean)
combines the entire local view at the same fixed tape. The real branch
prepares shared first messages before choosing any challenge. It retains
signature-cap exhaustion and all-transfer failure, including the first
messages that could already be exposed to the root oracle. The joint
simulator has distance at most `8N/(n − 5) + 256/(n − 1)`. It uses the
public BBS commitments and the exact message and challenge inputs.
`admitted_of_enrollment` reads the limb coordinates from the canonical
enrollment at the wired BBS commitments.
[`RootProgramming.drive_programmed_tv`](DeviceBinding/DeviceRootProgramming.lean)
proves the local cache switch for any prepared list, retaining the exact
prior and new cache entries away from a prior hit or a duplicate address.
[`SharedBitFSPrivacy.real_sim_tv`](DeviceBinding/SharedBitFSPrivacy.lean)
uses that switch for the native shared-bit root oracle, which returns an
independent raw root and derivation table at every fresh logical address.
The real device reads the lazy cache. The simulator samples raw tuples,
simulates the public view with those challenge projections, and installs
each entered reply at its proof address. The two distributions include the
final raw cache and the ordered lookups, including those from failed sets.
For `q` prior addresses and `a` prepared transfer sets, the bound is
`(q + 16N)/(n − 5) + 256/(n − 1) + a(a−1)/(2p)`, where the encoder must
read back `K` and the first Tom transfer announcement. The result also
applies to a probabilistic continuation with access to that output. It
uses the bounded raw-signature policy stated above and ideal native raw
tuples. [`SharedBitFSPrivacy.sim_success_verifies`](DeviceBinding/SharedBitFSPrivacy.lean)
shows that a simulator success supplies the exact mode-1 proof at its own
programmed address. The last root query contains the selected raw reply,
and the verifier reads this same reply from the final cache.
[`SharedBitWirePrivacy`](DeviceBinding/SharedBitWirePrivacy.lean) packs the
A.7.2.9 proof bytes and the five logical binding-tail fields. With the point
codec's readback laws it gives the same native bound for proof bytes or
failure and exactly reconstructs the canonical logical address at the
parser boundary. The registry must still supply correspondence between its
concrete point codecs and the ACL2 parser. The shared primitive requires
its own oracle composition.

[`SharedBitFSPrivacy.separate_real_sim_tv`](DeviceBinding/SharedBitFSPrivacy.lean)
also treats separate ideal logical binding-root and derivation oracles with
an adaptive observer after the entry. Every entered candidate reads its own
transfer words, and only the successful candidate reads the three body
words. With `e` transfer entries per set, the device adds at most `a` root
queries and `ae + 3` derivation queries. If `R` and `D` are the resulting
root and derivation budgets including the observer, the bridge adds
`R(R + D)/2^256` to the native bound at an initially empty cache. The
signature message digest remains fixed independently of those logical
oracle interfaces.

The separate-oracle comparison also allows adaptive calls before the
entry. The prelude's root-query budget bounds the prior addresses in the
native programming term, and its root and derivation budgets enter the
same bridge term. The presentation-byte version exposes the canonical
proof or failure and retains the oracle effects of failed candidates.
The width laws give 121,980 fixed bytes, 33 bytes per Tom commitment and
`145 + z_bytes` bytes per transfer entry. The concrete codec readback and
the fixed digest interface remain explicit.
[Prequery theorem](DeviceBinding/SharedBitFSPrivacy.lean)
[Proof-byte theorem](DeviceBinding/SharedBitWirePrivacy.lean)

The full committed-message vector has an exact public-first uniform
sampling law, including the identity-rejection branch. The envelope,
date commitment and EV-3 limb vector read this same draw. The device
witness proof checks the selected signed indices and original openings
against the canonical enrollment. At the presentation level, the device
hybrid retains earlier proof outputs and caches and runs only after the
preceding stages succeed. The two-holder bound also needs the law of that
complete preceding state. The established single-commit BBS-date core has
one commitment mask and its own short-circuit schedule. Concrete request
prechecks and serialization, and any optional preceding plugin, require
correspondence with the specified state laws. An observer-readable fixed
field that differs across two worlds gives statistical distance one.
[Joint public-data theorems](DeviceBinding/SharedCorePresentationPrivacy.lean)

The full-vector BBS core also has an exact two-holder law at the
uniform-scalar boundary. One hidden-message response vector is used in the
main BBS relation and every selected commitment equation. The law keeps
prehash randomizer failures, posthash response failures, all entered
addresses, the success or exhaustion result and the final cache over the
four attempts. A separate local law reconstructs the first-message vector
from uniform responses at a fixed challenge using the issuer exponent.
[Full-vector core theorem](DeviceBinding/BbsVectorPrivacy.lean)

The uniform-scalar BBS-plus-device holder comparison combines that exact
core law with the shared commitment vector and the device stage. For two
valid holders at the same public core statement and device-context builder,
its bound is twice the one-holder device loss. The BBS-plus-date-plus-device
variant inserts the exact date law on the shared selected commitment after
core success. The model requires that law for the supplied date procedures,
including their aborts and cache effects. The main core retries and response
checks are already discharged. The independent 48-octet BBS holder sampler contributes at most
`(N + 4(U + N + 5))·2⁻¹²⁸` per holder, where `U` counts hidden messages
and `N` counts commitments. This includes the openings, both raw
randomizers and every response mask in the four-attempt tape. The
full-vector BBS-plus-device bound adds that sampling term on both sides.
The device's ideal field and signer draws, the concrete challenge
interfaces, and any observable pseudonym or issuer channels retain their
stated scope. The 48-octet term applies to the holder draws listed above.
The whole-holder experiments follow the sequential A.7.1.11 reference
pseudocode in the chosen plugin order. They assume valid fresh one-time
slots and matching request and commitments. A.7.1.11 permits reordered or
parallel generation after inputs are fixed. Speculative signer calls on
failed paths and observable timing require additional correspondence.
[Holder comparison theorems](DeviceBinding/BbsDevicePresentationPrivacy.lean)
[48-octet theorem](DeviceBinding/BbsDeviceWordPrivacy.lean)

The uncapped full-vector holder comparison adds one signature cutoff tail
per holder to that 48-octet bound. Each retry premise is used only after
the earlier stages succeed. In the BBS-date-device comparison an earlier
BBS or date failure skips the signer as in the original sequential model.
The reference digest is fixed, and each reached Tom state must permit a
successful attempt under the raw signing policy. The laws cover the
returned or failed proof and modeled oracle state, with no retry count or
elapsed time in the observation.
[Uncapped 48-octet comparison](DeviceBinding/BbsDeviceWordPrivacy.lean)
[Sequential holder laws](DeviceBinding/SharedCorePresentationPrivacy.lean)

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

## G1 · Simulation of the four-entry presentation

For one admitted credential, `registeredFourEntryPrivacy` bounds the total
variation distance between the honest wallet and a simulator. Each returns
the envelope and presentation octets on success, or an abort, together with
the complete final mixed challenge table. The four entries are the BBS core,
packed date range, polynomial pseudonym and individual mode-1 device binding
with shared-bit challenges and randomized P-256 signing.
[Theorem and both experiments](DeviceBinding/G1RegisteredPrivacy.lean)

Both experiments start with an empty mixed table and the same public request,
issuer, schema, disclosed bytes and scalars, signed positions, public domain
value, range parameters, pseudonym scope and value, and retry policy.
The simulator uses the honest issuer exponent. It samples one commitment
vector for all four entries and generates the device nonce point K. Admission
requires a valid signature and the plugin witnesses on the corresponding
signed attributes for every nonidentity preparation. The conditional claim
allows intentional links from a reused public pseudonym.
[Public inputs and private credential](DeviceBinding/G1RegisteredPreparation.lean)

The bound adds the wide-blinding sampling loss to the BBS, DATE, pseudonym
and device simulation losses. DATE uses independent wallet randomness. Lean
checks that the real four-stage run equals drawing that tape once and running
the G2 wide-BBS wallet, including its aborts and final table. BBS response
aborts retain their oracle writes. The device loss includes candidate-address
collisions and the randomized signature and scalar-multiplication simulation.
[Sampling](DeviceBinding/G1PreparationSampler.lean) ·
[DATE tape equality](DeviceBinding/G1RegisteredDateTape.lean) ·
[Stage bounds](DeviceBinding/G1RegisteredStages.lean)

This is a statistical statement in the ideal mixed-oracle model. The device
message digest is a fixed public function. G2 separately handles successful
verification under its registration and width premises. Adaptive prior queries,
the separate-PA profile, retry timing and simulator running time are outside
the G1 theorem's scope.
