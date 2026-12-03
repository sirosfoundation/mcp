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

At proof commit `8ec86a0`, the Mac source rebuild and independent circuit
build audited 3,293 declarations in 102 modules for the separate-oracle
theorem and the concrete word projections. The audit found only `propext`,
`Classical.choice` and `Quot.sound`. Human review of the authentication
theorems and their correspondence to the profile is pending.
