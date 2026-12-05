# Configured raw authentication bridge

The overlay pins auth package `06260f86` and uses the configured circuit
adapter from `41c4e53`. It includes the registered read-only verifier,
the selected source bridge, and the numeric bounds for public schema naming
and issuer provisioning with sampled-device enrollment. Earlier endpoints remain
usable on the same pair of package histories.

Build the DeviceBinding package in each exact input checkout with its own
Lean toolchain and Lake dependencies. From the circuit device-binding
directory, run

```sh
bash bridge/check-configured-raw.sh /absolute/path/to/auth-checkout /absolute/path/to/output
```

The checker builds the modules named in `check-configured-raw.sh` and
writes their dependency path to `lean-path`. Set `LEAN_PATH` from that
file when invoking Lean on an importing source. For isolated builds,
`AUTH_LEAN_PATH` and `CIRCUIT_LEAN_PATH` can name the version-matched
compiled package paths. The checker verifies the exact auth pin and
circuit adapter ancestry. Run it under the usual build cap.

The family takes the original registration, an admitted encoding of
each sampled nonce, one genuine successful raw read, the configured
pairing, and the issuer's actual key law and signing operation. The
raw score runs the same registered reader, rejects a failed read, and
scores the successful retained proof with the original physical pass
replies and log. The same family supplies the parsed binding tail and
reader premises to `enrolled_public_full_bound` and `kept_recovery_bound`.
The physical registration equalities preserve the original pass and its log.
Enrollment and the pinned games keep their original definitions.

## ACL2 and the full event

ACL2 supplies `ep-verify-socket-presentation-of-full-acceptance`, which
projects full verification to the selected socket entry on the same bytes.
The Lean selected-pair transfer
`readRegisteredBbsEphOutput_acceptsSelectedPair_of_source` uses explicit
canonical field, primitive interpretation, and verifier-equation agreements.
Matching the ACL2-extracted records to those premises remains a separate
cross-prover step. This includes the BLS and Tom point interpretations,
pairing, and the same challenge and device hash replies at their original
byte preimages.

The later source bounds use the selected socket projection. Each full
source verifier may run its original exterior and other-plugin checks
using its same public tables. Its accepted run must provide the selected
checks for the original nonce, issuer, and exact target. Freshness uses the
original physical signing log.


## Ordinary lazy public SHA

`LazyConfiguredAuthentication` supplies `lazyFullProgram_eq` and
`lazy_enrolled_full_bound` for the newly pinned one-pass lazy client.
The client uses the same pre-nonce issuance, ordinary public SHA queries,
original physical pass and signing log. Its full original score evaluates
the actual read-or-reject verifier.

## Selected checks on the identical physical pass

`SelectedPhysicalAcceptance` is a separate, one-way lower-layer interface.
`source_acceptance_le_selected_physical` lifts an implication on supported
source-accepted traces to the selected score on the same law. It consumes
the actual registered read, registration and issuer guard, freshness for
the exact original target, both selected verifier checks, and equality of
the BBS scalar in that read with the observed slot-zero reply.
`fixedObservation_selected_scalar` identifies that reply as XMD at the
actual BBS challenge preimage. `selectedPhysical_of_original_pass` uses the
original physical signer log.

The existing ACL2 projection supplies a source-selected output from
ACL2 full acceptance. The human match is a one-way implication from each
such source-accepted trace to `SelectedPhysicalPremises`. The match uses the
canonical selected proof and envelope bytes, the configured issuer and
sampled nonce, the original inner digest and device binding and derivation
replies, and the original physical signer log. It uses the two native
verifier checks supplied through the explicit source primitive and
equation interpretations.

`fullScore_requires_other_checks` identifies the extra outside gate and
both scalar checks in the unchanged six-game score. In particular every
remaining compact proof must carry the actual challenge observed at its
own address. `readerOnlyFull_of_selected_and_scalar` supplies the outside
gate from the actual read in a separate verifier instance, with the two
scalar checks as its remaining premise. The unchanged full-score bound uses that stronger event.


## Selected authentication with two explicit reply reads

`PaddedSelectedVerifier` supplies the separate selected-event bound
`selected_lazy_bound`. The two auxiliary proof ports carry the actual
answers to two fixed XMD addresses, with one unit statement and first
message per port. Their extraction meanings have empty commitment
views. The BBS address, device signing message, binding tail, and
selected replies stay the same. `paddedFixedScore_eq` gives the exact
fixed-table score with either the original outside gate or the reader
gate. `paddedFixedScore_readerOnly` uses the reader gate for the selected
event. The pinned padded wallet equality specializes the selected bound
to the original issuing, nonce, wallet, and physical signing run.
The named reductions make two extra scalar reads, charged as six SHA
operations, with the original signing and SHAKE budgets.

## Matched source event

`MatchedSelectedAuthentication` supplies `matched_source_lazy_bound`. The
caller interprets source acceptance as a Boolean event of the original
registered key, sampled nonce, and observed raw trace. For every fixed
SHA and SHAKE table, an accepted source event must give
`SelectedPhysicalPremises` for the actual observation and the original
physical signing log. The statement combines this pointwise implication
with the selected bound and has the source event probability on both
sides of the quadratic inequality. This route uses only the selected
socket checks and the evidence listed in the matching premise.

`ConfiguredRawFamily.source_selected_lazy_bound` specializes the
statement to `SourceSelectedPairMatch`. It calls the native selected-pair
transfer using source component equations, the canonical frames and the
source primitive interpretations. The device equations use the observed
inner digest and device reply. The slot-zero scalar comes from the fixed
observer at the actual BBS preimage. The configured reader domain, the
configured callback at the accepted proof's BBS preimage, and the sampled
public challenge at that preimage are distinct agreements. The callback
premise is specific to a matched input. The source event is a pure Boolean
of the registered observation, raw bytes, key, nonce, and physical log.

`selectedPhysicalScore_of_observed_source` checks the same source
component equations with the BBS proof hash drawn from the actual
sampled table. It needs the configured domain value and a source hash
agreement at the observed BBS challenge preimage. Freshness applies
to the retained device signing message in the original log.

## Read-only source verifier

`ConfiguredRawFamily.read_only_source_lazy_bound` specializes the pinned
read-only verifier to the configured dynamic selected checks. The source
receives the original issuer public key, sampled nonce, and wallet
envelope and presentation bytes. It may read both public tables after
the wallet, including reads for exterior or other-plugin vetoes. On
accepted bytes it must return the actual retained device signing message.
The game checks that message against the original physical signer log;
the implication to the selected score uses this exact equality.

The external instance must connect accepted source executions to
`SourceSelectedPairMatch` at the same bytes and sampled table replies.
This includes the primitive and verifier-equation interpretations,
configured domain, and source target equality. The BBS proof hash uses
the sampled SHA table; the fixed registered reader uses the provisioned
domain. The accepted full source event is bounded using just the
selected score, with the original named games and the selected reduction
cost of six additional SHA operations.

## Concrete selected verifier

`concreteSelectedReadVerifier` reads the registered raw envelope and
presentation and rejects parse failures. It observes the actual selected
BBS challenge and EPH replies through the registered SHA and SHAKE observer,
checks the configured issuer, nonce, registration and both proof slots, and
returns the retained device signing message. `concreteSelectedReadVerifier_spec`
gives the exact returned message on every fixed public world.
`concreteSelectedReadVerifier_sound` connects it to the selected score
after the game checks freshness on the original physical signing log.
`concrete_selected_read_lazy_bound` specializes the six-game inequality to
the resulting actual Lean verifier execution. The reduction budget still
accounts for six extra SHA operations.

ACL2's full-to-selected projection supplies the source direction for
accepted ACL2 records. Connecting those records, verifier primitives and
targets to the concrete Lean world is an external instantiation. The
concrete Lean theorem determines the target and checks for that comparison.

## Sampled enrollment and source certificates

`random_concrete_selected_read_authentication` runs the concrete selected
verifier after an actual uniform nonzero P-256 enrollment draw. Its six
games are averaged over that same draw. The theorem applies to each of
the registered profiles with the profile's actual configured parameters.
`random_matched_source_read_authentication` transfers this bound to a
same-world read-only source when its accepted trace supplies the matched
selected component record and exact retained target.

`configuredDomain_of_public_setup_replay` connects the provisioned
registered issuer address and the actual three raw SHA reads to the
domain used by a successful reader through all registered forks. The
original setup must provision its domain from the public table and exact
issuer payload in this theorem.

The ACL2 books `socket-read-only` and `socket-device-read-only` certify
the original full-accepted verifier's selected record and signing target.
Their replay theorems use a finite SHA/SHAKE interpretation: agreement at
the original selected addresses gives the carried BBS challenge, inner
representative, binding root, and complete device challenge tuple. This
is the concrete address-specific premise for comparing certificate
fields across provers. The existing ACL2 verifier calls concrete hashes,
and extension plugin semantics occupy abstract registry ports. Applying
the sampled-table Lean source bound requires a separate interpretation
of the source verifier in that oracle model and of the source groups and
pairing. The certified record and replay are available to discharge its
source-direction facts.

## Interpreted retained source recheck

`RetainedSourceReadAuthentication` separates source equation evaluation
from field alignment. A read-only preparation returns the retained
operands using the same public tables. `retainedSourceRead` itself
checks the source public guards, BBS pairing and scalar equality, and
the link, transfer, on-curve and scalar multiplication equations.
`retainedSourceRead_sound` derives the selected Lean score, including
freshness for its actual retained message, by applying the registered
byte-reader equality to the source message. The input alignment is
checked on preparation outputs before the equations run. It includes
canonical frame and disclosure shape, setup, primitive and reply
meanings, with no verifier acceptance or returned-message equality
hypothesis. `random_retained_source_read_authentication` uses that
inclusion at the same sampled key and original signing log.

The ACL2 source theorem certifies full acceptance into the selected
recheck in its named finite reply model. To instantiate the Lean
preparation, a cross-language check must match the ACL2 parse, selected
request and setup, and the result of its public reads to the compared
operands. The native source checks are evaluated by the resulting proof.

## Same-table issuer provisioning

`ProvisionedRetainedSourceRead` supplies
`provisioned_retained_source_read_authentication`. The program samples
the nonzero P-256 device secret, obtains the issuer domain from the
three public SHA reads at the configured issuer key, header, and
generator payload, and runs issuance, the original wallet, and the
interpreted source verifier on that same table. The configured reader
uses the resulting domain at precisely this registered address.
`provisionedOutput_domain` identifies that domain in every successful
reader output of the corresponding configured family. The six-game
bound accounts for the domain setup and the selected reduction costs.

The bridge takes the configured issuer/registration family and a
read-only source operand preparation. The alignment hypothesis applies
to a prepared result on the actual world selected by the domain read.
It supplies canonical bytes, registered layout and guards, group and
encoding interpretations, and actual public reply agreements. The
source equations, retained target equality, and score inclusion follow
from the checker. Applying the theorem to the ACL2 source requires
identifying the ACL2 preparation with this operand preparation. The
certified ACL2 `ep-provisioned-socket-target-of-full-acceptance` supplies
the source-side implication using the real domain and disclosed OCTETS
reads. The typed Lean configured family takes its disclosure word map
as part of its request. General same-table OCTETS disclosures require
per-output mapping replies in that preparation and alignment together
with the concrete group and generator interpretation.

## Per-output disclosed OCTETS

`disclosureOctetsPlan` extracts all disclosed OCTETS from the original
presentation, at the registered credential counts and order.
`disclosureOctetsPlan_count` bounds its length by the sum of those
counts. `readDecoratedRegisteredBbsEphOutput` takes the original raw
bytes with the decorator's scalar rows. It checks every credential
envelope disclosure field at the configured positions, and uses the
actual selected row to supply the selected reader's disclosure map.
The successful selected BBS statement uses exactly that row, in its
original signed positions. The ordinary device and BBS parser receives
the original envelope, presentation, request nonce and issuer setup.

`DecoratedDisclosurePort` projects these per-output reads into the
existing native selected BBS and EPH ports. The same configured issuer,
domain, generator set and extraction meanings apply. The verified port
lemmas identify the selected commitments and signed limb positions and
the framed message from this actual read. Failed reads reject and use
the original seed only for total fallback projections.

## Raw presentation and verifier-side disclosure publication

`DecoratedSelectedRead` uses the full envelope built from the original
presentation, the ordered credential configuration and the public mapped
OCTETS rows. The checked selected read returns its exact retained signing
message. The sampling game checks freshness against the original physical
signing log. Two explicit padded reads preserve the concrete selected
score on each public SHA and SHAKE table.

`provisioned_decorated_wire_authentication` in
`DecoratedProvisionedAuthentication` bounds this read in the actual mixed
lazy SHA and SHAKE game. The wallet emits only original presentation bytes.
The verifier publishes disclosure scalars, builds the full envelope, and
runs the selected registered BBS and EPH checks. The enrolled device is
sampled and the issuer is provisioned at the actual public domain address.
The SHA cost is the wallet budget plus three per registered disclosed
OCTETS field, six for the two padding reads, and the registered verifier
charge. The wallet's SHAKE and physical signing budgets stay the same.

The ACL2 full-acceptance projection and this Lean numeric theorem have
separate roles. Applying the latter to an ACL2 verifier requires the
actual accepted source operands and signing target to match the Lean
reader on the same public tables. The reduced event uses the selected
credential and device checks and accepts arbitrary additional source
vetoes.

`provisioned_decorated_source_authentication` takes the interpreted
full read on the same raw presentation and published OCTETS rows. It
allows further read-only SHA and SHAKE calls and vetoes. On each accepted
trace at the provisioned domain, the accepted full message must be the
message returned by the selected read evaluated on those same tables,
issuer key, nonce and raw output. Only that message enters the physical
freshness test. The mixed-game theorem bounds the full-read rate
directly with the same six recovery games and reduction budgets.

`disclosureMapFromOutput_of_row` proves that the installed selected
callback returns the scalar from its exact original signed index and
OCTETS word when the registered indices are distinct. The callback
and request update are public so a caller can reuse them when matching
the source read's retained operands.

`DecoratedRegisteredSources` transports an accepted decorated record
to the ordinary registered byte reader with the exact selected
callback. It preserves the registration, nonce, raw bytes and output.
The source-direction row and byte witnesses also prove success of the
decorated reader itself.

`decoratedWireObservation_scalar` identifies the observed selected BBS
reply at the actual CD7 challenge payload of the accepted typed record.
`concreteDecoratedWireRead_of_native` uses that reply, the observed EPH
answer and the independent issuer and registration guards to return
the retained signing message on the same public tables. These are
the executable selected-reader facts needed by the full-source
bound's exact-target implication.

`DecoratedBbsEphRead.fullEnvelope_selected` obtains the selected
canonical readback from a successfully built full envelope. It uses
the original credential bytes and mapped rows. The built credential
proves strict disclosed index order, which identifies the per-output
callback results for each original OCTETS word.

`checkBbsVerifierInput_of_observedWireChecks` reuses the configured
issuer domain and reads the proof challenge at the reconstructed CD7
address on the public table. `concreteDecoratedWireRead_of_preparedSource`
combines that BBS verdict with the accepted prepared EPH clauses and
their corresponding registered byte read. It proves that the selected
verifier returns the same message carried by the accepted source
execution at the same issuer, nonce, original presentation and table.

`provisioned_prepared_source_authentication` specializes the mixed
numerical bound to a read-only full verifier that supplies its accepted
`PreparedSelectedSource` operands. The witness records the original
presentation, issuer, nonce, selected proof fields and actual public
replies. It also records the returned source message, whose equality
to the selected verifier's result is proved by the bridge. The
six-game bound applies directly to the full execution with its
original physical signing log.

`checkDecoratedDisclosures_of_buildFullEnvelope` proves the disclosure
guard for every credential carried by the built envelope.
`readDecoratedBbsEphOutput_of_fullEnvelopeFrames` uses that guard and
the canonical selected source frames to construct the successful
decorated read with the source signing message.

## Original raw full verifier and reachable disclosure rows

`provisioned_raw_prepared_source_authentication` takes the interpreted
full verifier on the raw presentation itself. Its source witness is
needed at the actual public disclosure replies on each provisioned
world. The publication guard recognizes exactly those replies.
`publishedRowsAt_eq_disclosedScalarsAt` identifies them with the
ordered Annex OCTETS map from the shared SHA table.
`mixedRandomProvisionedRead_guarded_publication` proves that using
the guard after genuine publication preserves the original raw
verifier's result distribution. The wallet, issuer, nonce, physical
signing log, exact target and full acceptance rate stay the same.

The registered request, issuer parameters, schema digests and context
are fixed for this game. The issuer domain uses the actual public
setup XMD reply and the request uses the actual sampled nonce. A full
source schema digest comparison remains an ordinary public verifier
check in that game. The bound includes the source rejections it
causes. The public schema theorem below covers the setup that first queries the
public table and uses the reply as the registered request's schema digest.

## Building the source witness from accepted operands

`AcceptedFullSourceRows.selected_forRaw` builds the full envelope and
the canonical selected readback before the native verifier runs.
The input records the full source presentation's framing and the
source credential rows. `CanonicalEnvelopeCredential.of_sourceWords`
produces a canonical credential row from the actual CD5 words and
their admitted source codecs.

`PreparedSelectedSource.of_fullSourceFrames` constructs the witness
for the raw numerical bound. It runs the native decorated reader on
the canonical source frame and original publication rows, interprets
the source EPH comparisons at its exact observed message and tail,
and transports the source BBS pairing and numerical challenge checks
to that reader. The source codec, grouping and pairing meanings are
fixed across runs. For each accepted source trace the constructor
uses the actual byte origins, comparison outcomes, public words and
returned target. This identifies the executable selected event for
the original full accepted run.

## Original accepted source execution

`provisioned_original_source_authentication` is the composed raw
authentication bound for the fixed source interpretation. The caller
supplies `OriginalAcceptedSource` projections of each original
accepted verifier read at the reachable public disclosures. These
projections contain the original parse and source comparison results.

The proof reconstructs the native selected wire and credential width,
identifies the issuer by its exact registered bytes, and derives the
BBS domain and generators from the fixed registered suite. The device
limb commitments follow from the original CD5 words at the original
signed positions. The prepared EPH and BBS checks yield the selected
reader's result for the full source read's exact returned message.

The remaining cross-language correspondence identifies the actual
ACL2 reader and fixed source operations with these original source
projections. The registered request and schema digests are fixed and
the source schema check retains its ordinary rejection behavior in
the empty-cache public game.


## Public schema naming before issuance

`provisioned_public_schema_original_source_authentication` starts from
an empty public SHA cache and executes the original tagged schema hash
query before issuer provisioning and issuance. `SchemaSeedRegistration.read`
applies the registered request parser to the resulting one-credential
request. `SchemaSeedRegistration.request_of_table` identifies the digest in
that request with the saved reply at the same registered schema address.
The inherited width, positions, nonce encoding and issuer payload are
preserved. The actual original verifier then consumes raw presentation
bytes, and freshness tests its exact returned message on the original
physical signing log.

The theorem specializes the fixed-reply
`provisioned_schema_named_original_source_authentication` for each
reachable schema word. The six games use the resulting common finite
footprints and average over that initial SHA draw, the ordinary public
SHAKE table and the sampled nonzero P-256 enrollment key. The SHA bound
uses the wallet budget, genuine disclosure reads, six selected padding
reads, and the registered observer charge. The named collision term
retains the single prefetched schema cell.

`PublicSchemaSourceDeployment` fixes the issuer key law and secrets
across replies, requires the registered wire for every configured key
index, and uses one supplied issuer signing routine parameterized by
the actual BBS domain. `PublicSchemaSourceDeployment.ofFixedKey` builds
the fixed-key application from the registered scalar, a singleton key
index, and that supplied signing routine.

The remaining author correspondence identifies `readFull` with the
original callable ACL2 full verifier under its public-oracle
interpretation, including its selected exact returned message. At each
accepted execution the certified source projections at that original
request, key, nonce, wire, and public trace instantiate
`OriginalAcceptedSource`. They are used at the configured issuer's
key projection, the real provisioned domain, and the reachable
original OCTETS disclosure replies. The fixed primitive interpretations
explain the source codecs, groups and arithmetic comparisons. The
Lean construction derives the native selected read and verdict from
these fields.

`OriginalAcceptedSource.reads_original_wire` exposes the one-way
verifier comparison directly. At the same raw input and public tables,
the reader `originalWireSelectedRead` obtains its own OCTETS disclosure
rows and runs the concrete selected BBS and EPH reader. The original
source operands imply that it returns the exact retained message. The
full source reader can impose any additional vetoes before supplying
those operands. ACL2 `ep-public-full-reader` returns the selected target
only after the full public-table verifier accepts.

`provisioned_public_schema_source_le_original_wire_selected` compares
the two actual lazy SHA/SHAKE acceptance probabilities. Each starts
with the same registered schema query, issuer-domain provisioning,
issuance, and original wallet. It uses the complete reader on one side
and the concrete selected reader on the other. The proof couples each
fixed SHA and SHAKE world, preserving the original nonce, output, exact
returned message on full success, and original physical signing log.
It needs source projections only at the retained schema reply, actual
public issuer domain and genuine disclosure publication rows. Extra
verifier vetoes need no comparison. The numerical estimates and wallet
and signer budgets in the separate six-game bound are unchanged.

`provisioned_public_schema_original_wire_selected_authentication`
applies the same six-game bound directly to
`originalWireSelectedRead`. Its inputs are the native registered
family, setup, original wallet and its query bounds. The exact target
implication is reflexive for this reader. The source and native bounds
share the same numerical statement and proof, including the first
schema draw, issuer setup, physical log and query costs. The source
bridge remains available to compare full acceptance to this selected
reader using the original accepted operands.


## Adaptive full source public reads

ACL2 `ep-public-full-reader-step` takes the memoized SHA and SHAKE byte
alists and produces the missing key batches or the full reader's result.
Its `:done` result is the ordinary source exact target or rejection.
`ep-public-full-reader-drive-done` proves this for each completed adaptive
execution whose memo alists have the original replies.

The standalone `OperationalPublicReader` bridge uses
`DeviceBinding.VerifierReadTrace` at auth
`06260f86cbd0fcc707764ca5dfb1b5f7805c532e`. It issues the two actual
public query types and uses that package's byte trace encoding.
`SourceReaderStep.drive_eval` matches the fixed-table evaluation of
all transitions, including a request whose supply is exhausted.
The driver result distinguishes that unfinished request from
source rejection.


`ep-public-full-reader-factor` separates the actual source result into
its selected BBS/device read and original remaining vetoes. The latter
keep request validation, registry checks, original envelope build, and
all other credentials and plugins. The selected source reader retains
the original unsigned signing message. `ep-source-drive-xmd-trace`
certifies that the adaptive source stage requests the original XMD
addresses, using the actual first two SHA replies to form the later keys.

`OriginalWireVetoReader` supplies the native selected read under any
read-only remaining veto program. The six-game result
`provisioned_public_schema_original_wire_with_vetoes_authentication`
uses that verifier, with each accepted target supplied by construction
from the actual native selected read. Applying it to the full ACL2
procedure still calls for interpreting that procedure's selected read
and its original remaining vetoes on the same public tables.

The typed staged reader in `OperationalFullSourceReader` follows the
source credential, envelope-dependent device and final result phases.
It queries the original SHA and SHAKE ports, without a fuel limit.
Every source device slot with admitted preparation appears in slot
order, followed by the designated device slot's preparation. Both
profiles read the same transfer, SM_BITS, on-curve and link addresses.
The separate PA profile also reads its round-specific PA addresses.
The byte encodings and earlier first-match replies are retained.

`StagedFullSourceProgram.readTarget_eval` gives the exact staged
result from the acquired byte tables. `StagedSourceAuthentication`
applies the six-game inequality to this staged execution. Its source
interpretation supplies the pure native source-plan and final export
operations. On a returned export it matches the typed original source
operands at those same byte tables. The concrete selected read and its
exact message follow from those fields. This interface identifies
where to connect the certified ACL2 staged implementation and its
exported data with the corresponding typed Lean operations.

`OriginalAcl2Target` decodes the emitted ACL2 keyword alist directly. Its
first `:target` row supplies the exact message bytes, and `:invalid`
returns no message. The staged reader consumes the pure field exporter on
the acquired byte tables. Reusing the typed arithmetic facts still
requires interpreting the accepted operands in that same exported record.

For the single registered schema and fixed issuer,
`FixedSchemaRawSetup.registeredStagedProgram` computes the schema,
disclosure, domain and CD7 jobs from the named request and original proof.
It rebuilds the full envelope for each request's device slots, preserving
the original slot index, encoded parameters and sampled nonce. The
registry supplies the fixed device attribute widths. Its target evaluator
uses the original ACL2 field layout at the acquired public cells.

`FixedSchemaRawSetup.provisioned_registered_staged_source_authentication`
specializes the quadratic inequality to that schedule, the registered
credential positions and the fixed signing routine. Applying it to the
ACL2 verifier identifies the supplied pure field exporter with
`ep-public-accepted-fields` on those retained byte tables and interprets
its accepted columns. `RegisteredJointColumns.originalJointColumns`
constructs the typed witness from those columns and their original checks.
