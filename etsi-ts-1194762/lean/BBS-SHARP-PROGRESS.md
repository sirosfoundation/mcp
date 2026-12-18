# Credential replacement and reuse · 18 December 2026

This work is local on 9950-proof on `codex/rq-strengthening-dec18`. The branch starts at the table commit `7391282c`. The baseline proof sources are at `1c2fc40c96e7cf13801bb1e5dbec12d12aea2353`. The new local proof pin is `0ee52c098ccfd117db717400ea5eb8f9a13d7adb`. The comparison concerns typed presentations. The public choice of core remains visible.

| Item | Lane | Status | Result |
| --- | --- | --- | --- |
| S1 · common DATE obligation | A | Verified | `Native.at_signed_position` connects the actual DATE reader to a signed position in draft-15 BBS, PS and keyed BBS#. Each application retains its own authentication proof and tested alternatives. |
| S2 · one six-message layout | C | Verified | `Six.Sharp.three` exhibits three successful paths for every nonce. `Six.Comparison.native_checks` permits different digests. Equality of DATE projections requires matched calls and replies, with BBS success. |
| S3 · issuance and eligibility | B | Verified | Both records can be issued. Values 1 and 2 qualify separately for [0,1] and [2,3]. An ineligible record cannot explain the presentation. The no-eligible-record bound retains replay costs and four alternatives. |
| D1 · dependency review | D | Verified | 68 earlier endpoints, 1,142 dependency tests and 17 new endpoint walks. The privacy transfers reuse the earlier BBS proof and local PS simulation. The six-message example separately reaches direct PS privacy. |
| E1 · evidence index | I | Verified | [K1–K8 and evidence guide](RQ-EVIDENCE.md) with 108 declaration anchors and 21 earlier paper references. The integrated audit covers 17 new modules, 419 declarations and 106 named entries. |

The tmux sessions used `proofs.slice`. Memory limits were 24 GiB each for A–C, 16 GiB for D and 10 GiB for integration. Existing checks are reused by digest. This local revision leaves the manuscript, Annex, Forge and public branches unchanged. S4–S6 remain outside scope.

[Common reader](device-binding/DeviceBinding/SharpSharedInstall.lean) · [One layout](device-binding/DeviceBinding/SharpSixJoint.lean) · [DATE call comparison](device-binding/DeviceBinding/SharpSixCompare.lean) · [Eligibility bound](device-binding/DeviceBinding/SharpEligibilityBound.lean)

---

# BBS# with DATE — progress on 18 December 2026

## Multi-attribute extension

The vector proof uses the same keyed issuer model. One credential validity proof covers every signed value, including any value left hidden without a commitment. The holder and DATE proofs each retain a separate challenge. All three are logical queries. The application requires an admissible DATE slot. The core itself allows empty selections.

| Package | Status | Checked result or outstanding test |
| --- | --- | --- |
| V0 Public statement | Verified | [Layout and vectors](socket/Socket/Credential/SharpVecTypes.lean), [one validity challenge](socket/Socket/Credential/SharpVecRepresentation.lean), [projection equations](socket/Socket/Credential/SharpVecHolder.lean) and [keyed verifier](device-binding/DeviceBinding/SharpVecProtocol.lean). |
| V1 Vector authentication | Verified | [Authentication](socket/Socket/Credential/SharpVecAuthentication.lean) and [reader soundness](socket/Socket/Credential/SharpVecReader.lean) for the full vector, with two tested exceptional outputs. |
| V2 Selective disclosure | Verified | [Installation and joint reading](device-binding/DeviceBinding/SharpVecFrame.lean) bind all ordered disclosures and openings to one vector. [Raw equality](device-binding/DeviceBinding/SharpVecDisclosure.lean) is conditional on uniqueness or charged explicitly. |
| V3 Honest wallet | Verified | [Client and signer](device-binding/DeviceBinding/SharpVecClient.lean), [exact rates](device-binding/DeviceBinding/SharpVecExact.lean) and [cache support](device-binding/DeviceBinding/SharpVecSupport.lean) for an admitted credential. |
| V4 Attribution | Verified | [Actual vector log](device-binding/DeviceBinding/SharpVecLog.lean), [common frame](device-binding/DeviceBinding/SharpVecExplains.lean) and [raw disclosures](device-binding/DeviceBinding/SharpVecRaw.lean). |
| V5 Quantitative recovery | Verified | [Sampled-key recovery](device-binding/DeviceBinding/SharpVecSampleRecovery.lean), [four scores](device-binding/DeviceBinding/SharpVecScores.lean) and [run and query budgets](device-binding/DeviceBinding/SharpVecReplayBudget.lean). |
| V6 Privacy | Verified | [One ready credential](device-binding/DeviceBinding/SharpVecObservation.lean) and [two eligible choices](device-binding/DeviceBinding/SharpVecPrior.lean) at identical ordered disclosures. |
| V7 Prior replies | Verified | [Two real signing calls and one show](device-binding/DeviceBinding/SharpVecRegisteredShow.lean), [public simulation](device-binding/DeviceBinding/SharpVecRegisteredPrivacy.lean), [retained attribution and exact timeout cost](device-binding/DeviceBinding/SharpVecRegisteredMarkers.lean). |
| V8 Applications and regression | Verified | [Five attributes](device-binding/DeviceBinding/SharpVecExample.lean), [positive recovery](device-binding/DeviceBinding/SharpVecReplayPositive.lean), [native DATE across three cores](device-binding/DeviceBinding/SharpVecNativeDate.lean) and [overlap](device-binding/DeviceBinding/SharpVecExampleOverlap.lean). |

The frame contract checks each disclosed scalar at its signed position. It checks all commitments in their supplied order. Two compatible credential pairs and the DATE pair concern the same accepted original. The result is a joint witness or a checked alternative. The two credential exceptions are a scalar for the issuer key and a zero numerator with its holder scalar and complete vector. Disclosures are encoded field values on this typed packet. Raw equality needs a separate encoding guarantee.

At N commitments with independent uniform blinding, successful issuance and presentation have probability (1 − 1/r)^(N+2) under setup and admission. The width-dependent guard is explicit. On acceptance a delivered report supplies both the actual joint witness and an explanation by the first logged holder and full encoded vector. A claimed raw display matching the packet either agrees with that row or exhibits a specific encoding collision.

For two ready credentials the preparation, digest, optional packet, final cache and keyed outcome have identical distributions at matching disclosures, even with earlier occupied cells. The direct exact simulation starts from empty. Given a covering set of m prior reply words, the public trial sampler has expected cost (m+1)³ trials and a visible timeout at cutoff t with probability (1 − (m+1)⁻³)^t. The proof using the whole word space for equality makes no efficiency claim.

At the sampled issuer the retained original has the exact unfiltered law. Failure to deliver an explanation on that accepted original costs at most q₁/|Nonce| + (q₂+6)·scalarFee plus the four provider scores. This also covers acceptance with no supporting record. The four tests are authentication of an unlogged holder point and entire encoded vector with the holder scalar, a scalar for the issuer key, a zero numerator, and a nontrivial Pedersen relation. No bound on those advantages is presumed. Expected complete phase-two runs are at most q₂+7. Stopping at t+1 runs costs one tail, with stopped clients. Each client forwards at most s signing calls. These counts do not measure total runtime.

Two real signing attempts precede one presentation. Both must succeed. The exact show rate is (1 − 1/r)² and the pass rate is (1 − 1/r)^(N+3). At matching disclosures the two choices give identical issuer observations on any common fixed cache, even when it depends on the public registration. This includes the signing history, nonce when reached, preparation, result, cache, run count and first-match bit. The replay siblings stay private. A returned set of siblings explains the original using the first matching successful row. On an earlier hit at any of the three wallet addresses, the verifier can still pass but this capped audit returns no siblings.

The direct empty-cache presentation simulator is exact. With a cover of m prior reply words and t attempts, the total variation distance including both markers is exactly (1 − 1/r)²·(1 − (m+1)⁻³)^t. The first factor accounts for both signing attempts. The extra timeout can be distinguished from actual refusal or guard failure. When the cover size depends on the issuer, take the expectation at the sampled key. This is a one-show result.

### What the vector result establishes

The typed keyed extension satisfies the following parts of the credential contract under the stated setup, admission and game assumptions. Each installation fixes its own ordered selection. No conclusion requires a publicly evaluable BBS# verifier.

| Contract | Evidence and scope |
| --- | --- |
| K1 Authentication | The credential reader returns the holder scalar and the entire signed vector, including values unused by any predicate, or a tested exceptional result. |
| K2 Selective disclosure | [Position checks](device-binding/DeviceBinding/SharpVecPositionChecks.lean) require duplicate-free, disjoint ordered selections. [Disclosure bounds](device-binding/DeviceBinding/SharpVecDisclosure.lean) cover a display disagreeing with every row. Raw uniqueness adds an ambiguity term, which vanishes for injective encoding on admitted vectors for each holder. |
| K3 Commitment linkage | All openings are checked at their signed coordinates. An opening to a different value gives the explicit Pedersen test. Equal values alone cannot identify a position. |
| K4 Knowledge | The sampled-key theorem retains the original presentation, issuer, nonce and log. The three logical challenge roles and q₂+7 expected complete runs apply to one DATE predicate. |
| K5 Completeness | The wallet includes refusal and all commitment guards. N counts commitments, including ones DATE does not use. |
| K6 Privacy | Two eligible choices with matching public data and ordered disclosures have identical one-show laws. Simulation with a bounded sampler on prior replies has the separate timeout above. |
| K7 Request binding | Both credential addresses bind the typed configuration, ordered selections, public display and commitments. DATE keeps its own digest and nonce. This makes no claim about a byte encoding or physical hash. |
| K8 Attribution | The first matching successful row must have the holder point and entire encoded vector. Authentication on a fresh pair is its own provider obligation, even when the combined signed point is old. |

### Regression evidence

* The [five-attribute instance](device-binding/DeviceBinding/SharpVecExample.lean) discloses 0 and 1, commits 2 and 3, uses 3 for DATE and keeps 4 hidden without a commitment. [Reordering both lists](device-binding/DeviceBinding/SharpVecReordered.lean) preserves the issued credential and the selected value when the request and proofs are rebuilt. [Reversing just the display](device-binding/DeviceBinding/SharpVecExampleReject.lean) under the original request has no supporting row in the example.
* [Issuance selection](device-binding/DeviceBinding/SharpVecExampleSelection.lean) distinguishes a change only to the fifth attribute from a change only to the holder. [Four-run recovery](device-binding/DeviceBinding/SharpVecReplayPositive.lean) has strictly positive probability from empty. [Repeating the identical tape](device-binding/DeviceBinding/SharpVecOccupied.lean) on the resulting occupied cache can reproduce an accepted packet with no returned siblings.
* [BBS, PS and keyed BBS#](device-binding/DeviceBinding/SharpVecNativeDate.lean) agree on the native DATE reader at equal local inputs. The verifier comparison uses the same supplied challenge word. [Prover comparison](device-binding/DeviceBinding/SharpVecDriver.lean) also requires the same DATE call and reply, and a successful BBS presentation. Distinct digests can lead to different queries.
* [Two DATE ranges](device-binding/DeviceBinding/SharpVecExampleOverlap.lean) on signed position 3 recover the same value and blinding. The second local pair is constructed after a supported recovery. The [conditional join](device-binding/DeviceBinding/SharpVecOverlap.lean) does not give a new two-predicate probability or cost bound.

The example uses deliberately related generators to test functionality. The provider security assumptions remain open. The earlier one-hidden-attribute development is preserved below. The vector extension adds 101 Lean modules, 2,717 declarations and 785 named checks across six increments, using the earlier hash-matched receipts for unchanged sources.

### Vector milestones

| Stage | Lean pin | Verification |
| --- | --- | --- |
| V0 | `b99ecb356a6e8161f36bed72ebb92b4db3668770` | 8 modules, 344 declarations including 60 internal, 68 named checks and 8 dependency walks. |
| V1–V2 | `2a3c4d7b84df7dca788fccd46c2a51bd0409fb66` | 13 modules, 401 declarations including 149 internal, 144 named checks and 10 dependency walks. |
| V3, V4, V6 | `48ad7861986d4d626a81e9bac857d55fc5be4f6f` | 22 modules, 627 declarations including 238 internal, 192 named checks and 14 dependency walks. |
| V5 | `a7858fdfefec26d692153caaf33f9814115a7c5a` | 6 modules, 165 declarations including 45 internal, 55 named checks and 10 dependency walks. |
| V7 | `55c006f3fc84e1eba47bb3bcfe4dc93cd2ee4bb7` | 33 modules, 748 declarations including 417 internal, 210 named checks and 17 dependency walks. |
| V8 | `1c2fc40c96e7cf13801bb1e5dbec12d12aea2353` | 19 modules, 432 declarations including 291 internal, 116 named checks and 20 dependency walks. |

## Baseline with one hidden attribute

The original experiment tests one hidden attribute, an existing DATE predicate and a keyed credential with a holder proof. It uses three tagged logical challenges. It is a typed extension of BBS#. No wire-format, public verification, signing-security or deployment claim follows from these tests.

## Where to start

The keyed BBS# example can supply its own authentication and holder argument while retaining the existing DATE reader. A change of credential still requires the installation to prove the wiring and to justify its own challenge and issuance games. This experiment covers a single hidden value and no selective disclosures.

| Question | Lean entry point | Scope |
| --- | --- | --- |
| What does the keyed reader supply? | [`BbsSharp.reader_sound`](socket/Socket/Credential/BbsSharpReader.lean) and [`Keyed.joined`](device-binding/DeviceBinding/SharpKeyedFrame.lean) | A credential, holder scalar and opening, with explicit alternatives. The installed verifier checks with a secret key. |
| Is the DATE code the same? | [`ReaderReuse.three_native`](device-binding/DeviceBinding/SharpDateNativeReaders.lean) | The BBS, PS and keyed BBS# readers agree for common native inputs. Their challenge addresses can differ. |
| What holds for an arbitrary bounded prover? | [`Keyed.Sample.frame_recovery`](device-binding/DeviceBinding/SharpSampleFrame.lean) and [`Keyed.Sample.Recorded.recovery`](device-binding/DeviceBinding/SharpCacheRecovery.lean) | Same-original recovery and no-record bounds, each retaining the four provider terms. |
| What holds for the honest one-request wallet? | [`Bridge.exact_at`](device-binding/DeviceBinding/SharpBridgeSchedule.lean) and [`Bridge.equal_tallies`](device-binding/DeviceBinding/SharpBridgeTallyLaw.lean) | A public lookup history, explicit stops, a fixed cutoff and the returned-frame bit. |
| What if either of two admitted credentials is shown? | [`Common.two_requests`](device-binding/DeviceBinding/SharpCommonTwoRequests.lean) | Arbitrary registered setup satisfying the stated conditions, empty initial table, two real signing attempts, one show. Includes public simulation after signing and the exact recovery event. |
| What changes when earlier replies are present? | [`Common.Prior.two_requests`](device-binding/DeviceBinding/SharpPriorTwoRequests.lean) | The two real issuer views still agree. Actual contact with earlier replies reduces recovery by a measurable amount. |
| Can the public presentation simulator include the run count and first-match bit? | [`Prior.covered_dyadic`](device-binding/DeviceBinding/SharpPriorCovered.lean) and [`ReadList.common_audit_dyadic`](device-binding/DeviceBinding/SharpPriorReadDistance.lean) | Yes. Both marker laws preserve the original distance, with genuine issuance, prior replies and a separate simulator timeout. |
| Can the prior-contact charge be positive? | [`Prior.one_read`](device-binding/DeviceBinding/SharpPriorWitness.lean) | A single reachable DATE cell gives two real choices with identical issuer views and a strictly positive recovery charge. |
| What if one holder has two signed values? | [`SameHolder.second_test`](device-binding/DeviceBinding/SharpSameHolderSecond.lean) | A completed audit of the second wallet selects the second row, even when both holder points coincide. |
| What if two holders have the same date? | [`SameDate.joint`](device-binding/DeviceBinding/SharpSameDateJoint.lean) | One show, two real signing requests, a sampled issuer, an initially empty table and a private record check. |
| What if the same pair is signed twice? | [`Common.duplicate_record`](device-binding/DeviceBinding/SharpCommonDuplicateRecord.lean) | A supported honest run separates exact credential recovery from first-match attribution. |

## Contract status for the single-attribute baseline

| Item | Integrated result | Next check or limit |
| --- | --- | --- |
| K1 Authentication | `BbsSharp.reader_sound` joins validity and holder forks into one keyed reader for any compatible one-slot frame. | Successful output contains the holder scalar and authenticator. The issuer secret stays in the test. |
| K2 Selective disclosure | No disclosed attributes. | Outside this experiment. |
| K3 Opening | `Keyed.framed_iff` includes `Frame.JointWitness` and `Frame.Explains` on the signed row. `ReaderReuse.three_native` equates the actual BBS, PS and keyed BBS# DATE readers at equal local inputs, including failures. | Same DATE configuration, generators, commitment, proof and sibling. Each scheme must justify its own replay. Equality of query addresses is unnecessary. |
| K4 Knowledge | `Bridge.exact_at` gives the full scored law at every cap. `flag_frame` identifies a returned sibling set with acceptance and framed recovery on the admitted wallet. | For arbitrary clients keep H + (q₂ + 6)ℓ/2³⁸⁴ + the four provider advantages. Stopping adds (q₂ + 7)/(t + 1) once. A unique raw claim also accounts for aliases. |
| K5 Completeness | An admitted single request gives acceptance (1 − 1/r)³. `Prior.rates` gives μ(1 − 1/r)⁴ for two signing attempts and one show on any common fixed prior. | Both requests must meet the wallet assumptions whenever they are both signable. μ is the probability of such keys. |
| K6 Privacy | `Common.Prior.two_requests` gives exact real-choice equality including the actual cache, count and recovery bit. `Prior.covered_dyadic` and `ReadList.common_audit_dyadic` retain the public simulator bound. `suppress_exact` gives TV = H₂ for suppression. | Public simulation is for one presentation after real issuance. The capped bounds require a sound filter and public coverage. No issuance, private-witness, timing or history simulation claim. |
| K7 Request | `Bridge.one_original` joins the honest wallet to the actual recorded security client through the post-nonce result. `Bridge.hit_distance` gives H = D. | One fixed registration, sampled issuer and one lookup list. The scoring transcript includes dummy verifier calls. Wallet observations retain the true cache on a stop. |
| K8 Attribution and cost | `Prior.FirstMatch` recovers the actual chosen credential on successful honest replay. The scan selects the first matching signed pair. Completion probability is (acceptance − H₂) · `hitRate` in the two-request audit. | For the separate general replay each reduction uses ≤ s issuer calls. Expected runs ≤ q₂ + 7 or ≤ t + 1 stopped. Provider terms remain. No signature-byte or total-time guarantee. |

`Honest.Online.Branch.positive` gives a positive-probability, four-run recovery for every sampled issuer, non-refusing signing draw and 32-byte nonce in the test profile. The fixed-tape strategy uses one signature request, zero earlier oracle reads and three prover reads. Its fallback on refusal is arbitrary. Deliberately related test generators establish functional compatibility only.

Here r is the scalar field order. The nonce, request and digest function are shared in the privacy comparison. The presentation-only observation excludes the signing log. Domain labels in the typed issuer log do not establish wire-domain separation.

## Provider obligations

[SharpSampleRecovery.lean](device-binding/DeviceBinding/SharpSampleRecovery.lean) draws the issuer key after fixing the reporting client. [SharpKeyedRecovery.lean](device-binding/DeviceBinding/SharpKeyedRecovery.lean) gives the fixed-key version. The four terms measure success of public programs reporting a scalar for the issuer key, a holder/value giving a zero numerator, a nontrivial Pedersen generator relation, or a valid credential on an unlogged holder/value pair. Each program has the same pre-nonce signing interface. No smallness claim follows from fixing the issuer or generators. The last event includes zero or disallowed recovered holder points. Different pairs may have the same combined signed point.

`Delivered` checks the actual extracted values. At an accepted original, `framed_iff` equates this event with the stronger-looking interface statement `Framed`. The no-support corollary asks only for the existence of an opening and a logged in-range credential. It is weaker than recovery of the actual returned values. The dependency trace for the principal results reaches shared linear representation, scalar, DATE and cache utilities in BBS- and PS-named files. It does not use a previous credential scheme’s authentication theorem.

For one eligible fixed wallet tape, `Keyed.exact_iff` equates exact delivery to finding the three compatible pairs on the real replay. `exact_bound` gives a miss probability at most 9ℓ/2³⁸⁴ from empty. The stronger identity of the authenticator applies to honest runs. For arbitrary provers the authentication on the logged pair may differ from the original response.

The covered-prior privacy estimate uses the specified independent draws and three injective offset coordinates for each tagged payload, including DATE. A simulator can suppress a collision where the wallet uses the prior reply. Both views include visible refusal, abort, digest on release, keyed decision and the full logical cache. `same_input` additionally retains signing details for a fixed input.

[SharpLiveSampled.lean](device-binding/DeviceBinding/SharpLiveSampled.lean) works in the honest one-call game. `Live.uniform_empty` discharges its replay premise from empty. `Live.ReturnedRun` compares the tag and signing exponent to the actual sole response and recovers the original holder. `Live.always` also identifies the original private blinding before the scoring tape is erased. `Live.observe_law` projects this same run to the public presentation with the issuer secret retained by the observer. The issuer secret is never a parameter of the simulation kernel.

[SharpPrivacyFixture.lean](device-binding/DeviceBinding/SharpPrivacyFixture.lean) checks that the original fixture policy forces one holder away from the original issuer. Its separate example admits a second holder at those keys. `PairTest.fresh_pair` uses two distinct values and holders for the same DATE request under this policy. Both succeed with positive probability. The example uses related generators for functional checks only.

[SharpSampleFrame.lean](device-binding/DeviceBinding/SharpSampleFrame.lean) gives the concrete logged interpretation of the common contract. [SharpReplayExact.lean](device-binding/DeviceBinding/SharpReplayExact.lean) and [SharpReplayCube.lean](device-binding/DeviceBinding/SharpReplayCube.lean) give `hitRate = onePass³` for an eligible fixed tape from empty. On that run the miss is at most 3(ℓ − 1)/(2³⁸⁴ − 1). A previously filled cell at any one of the three actual addresses prevents this particular replay from producing all pairs. The wallet still uses that reply and can accept. An untouched prior preserves the replay law, with all earlier cells retained in the wallet observation.

## Exact one-call law

[SharpLiveEndpoint.lean](device-binding/DeviceBinding/SharpLiveEndpoint.lean) gives `Keyed.Live.one_show` and `fresh_show`. Both use the same sampled online client. Assume raw admissibility for each installed key. Let a = (1 − 1/r)³, let D be the unconditional probability of release on at least one previously occupied query, and write N = 2³⁸⁴ = qr + t with 0 ≤ t < r. From [SharpReplayRational.lean](device-binding/DeviceBinding/SharpReplayRational.lean),

`onePass = [t(q+1)(N−q−1) + (r−t)q(N−q)] / [N(N−1)]`.

| Event or quantity | Value |
| --- | --- |
| Honest acceptance | a |
| TV distance to the stated simulator | D |
| Acceptance and return of the actual credential from that call | (a − D)·onePass³ |
| Expected complete runs from empty | 4a |
| Expected complete runs for arbitrary prior | ≤ 4a |

The probability uses a new signing draw, independent wallet randomness, a nonce after successful signing and the prescribed logical oracle. No probability is conditioned on a particular released transcript. The verifier observation retains the sampled issuer scalar and signing exponent. The simulator samples its own signing coin and uses the public issuer point to decide refusal. Replayed proofs and the private credential are outside the observation.

[SharpLiveApplication.lean](device-binding/DeviceBinding/SharpLiveApplication.lean) checks positive recovery for both inputs. In a separate single-digit DATE example with fixed nonce and one specified earlier address, D = (1 − 1/r)²/r³. This is a lower bound for this simulator on that example. It does not lower-bound the distance between two real holders.

## Two real wallets

[SharpPrivacyFixedPrior.lean](device-binding/DeviceBinding/SharpPrivacyFixedPrior.lean) gives exact equality for two eligible wallets at one common issuer, request, digest rule, nonce and arbitrary prior table. It retains the public preparation, including on guard failure, and the keyed decision. Reweighting the empty observation uses a common positive factor of 2⁻¹¹⁵². Cancellation proves equality without giving an efficient simulation algorithm.

[SharpPrivacyFixedSampled.lean](device-binding/DeviceBinding/SharpPrivacyFixedSampled.lean) lifts this to the sampled issuer with its signing draw and the presentation observation. [SharpHonestCommonPrivacy.lean](device-binding/DeviceBinding/SharpHonestCommonPrivacy.lean) separately runs both signing requests before choosing the presenter. Both attempts remain visible in either experiment. Either refusal prevents presentation. The fixed-key result covers an empty table directly and accepts a local equality for a common prior.

[SharpHonestCommonSampled.lean](device-binding/DeviceBinding/SharpHonestCommonSampled.lean) gives exact equality for the two presenter choices under the sampled issuer with any initial table selected from public parameters. Its shared evidence includes both attempts, replies, actual successful log and issuer scalar. Under admission at every installed key the wallet is reached with probability (1 − 1/r)² and both signing calls succeed and a verified packet is released with probability (1 − 1/r)⁴. [SharpHonestCommonExample.lean](device-binding/DeviceBinding/SharpHonestCommonExample.lean) witnesses this with distinct rows under the extended test policy.

[SharpPrivacyRejection.lean](device-binding/DeviceBinding/SharpPrivacyRejection.lean) gives an exact one-show simulator on any prior for a ready credential. Its direct rejection method needs 2¹¹⁵² independent attempts in expectation. At cutoff t the extra visible timeout costs exactly (1 − 2⁻¹¹⁵²)ᵗ in TV. Genuine wallet failures are kept. This method has no practical efficiency guarantee.

## Scope of setup and request binding

[SharpSetupRecovery.lean](device-binding/DeviceBinding/SharpSetupRecovery.lean) samples a registration before drawing the issuer key. The same public strategy must meet the budgets at every permitted installation. All four provider programs use the same setup distribution. The installation index stays with the challenger. The registration law must be justified separately.

[SharpReplaySharedDate.lean](device-binding/DeviceBinding/SharpReplaySharedDate.lean) checks a genuine limit of typed request binding. The credential addresses include the complete public front. The DATE address can stay unchanged when the blinded holder point changes. Its digest function takes parameters, request, nonce and commitment. Two eligible draws with different shifts can therefore verify and share just the DATE cell. No hash collision or wire claim is involved.

## Public simulation with a finite reply list

[SharpPrivacyList.lean](device-binding/DeviceBinding/SharpPrivacyList.lean) gives `Supplied.one_show`. A public listing supplies the relevant occupied addresses at the current request and nonce. A sound index may classify DATE payloads. The default retains every unclassified DATE address. Lookup and installation use the original table. A cardinality bound by itself supplies no enumeration algorithm.

Let m be the number of distinct reply words in the filtered list. Each of three guesses has m stored choices and one fresh choice. [SharpPrivacySuppliedLaw.lean](device-binding/DeviceBinding/SharpPrivacySuppliedLaw.lean) proves exact normalized simulation of the ready wallet. [SharpPrivacyCost.lean](device-binding/DeviceBinding/SharpPrivacyCost.lean) proves an expected (m + 1)³ trials to the first successful guess. The cutoff cost for that wallet is exactly (1 − (m + 1)⁻³)ᵗ in TV, with an explicit outer timeout. A genuine wallet abort is retained. An unsuccessful guess has no effect on the public cache.

For the sampled one-call issuer experiment, use an upper bound m valid at every installed issuer and supported nonce. The same formula upper-bounds TV including the issuer and signing draws, genuine signing refusals, the keyed decision, and the final table on every simulated wallet result. No issuer or holder secret is passed to the public simulator. The calculation charges simulation trials. It gives no total runtime, multiple-show or physical-hash result.

## Raw records

[SharpHonestRawAt.lean](device-binding/DeviceBinding/SharpHonestRawAt.lean) requires encoding injectivity only among admitted inputs at the particular holder point to identify the raw value. A second successful signing can give a different response for the same pair. [SharpHonestRawExample.lean](device-binding/DeviceBinding/SharpHonestRawExample.lean) also checks a separate non-injective policy admitting two raw inputs with identical signed pair and reply. [SharpSetupNonce.lean](device-binding/DeviceBinding/SharpSetupNonce.lean) expands the recovery bound for a uniform 32-byte nonce.

[SharpSetupRaw.lean](device-binding/DeviceBinding/SharpSetupRaw.lean) connects this distinction to the sampled recovery game. `Setup.raw_recovery` has the same error bound for the identified raw record when admitted encodings are injective per holder. `raw_or_uncertain` charges a separate probability if a logged holder lacks that property.

## Capped simulation of issuer views

[SharpPrivacyIssued.lean](device-binding/DeviceBinding/SharpPrivacyIssued.lean) gives `Supplied.single` and `known_rows` under the same public enumeration condition. A cap of (m + 1)³ k trials yields TV at most 2⁻ᵏ, where m bounds the number of distinct relevant stored replies. The latter theorem uses one presentation simulator for both choices in the common history of two actual signing attempts. It retains both attempts, the log and the nonce if reached. Signing refusal, a simulation timeout and an honest wallet abort remain separate outcomes. No simulation of issuance itself is asserted.

[SharpPrivacyLivePrice.lean](device-binding/DeviceBinding/SharpPrivacyLivePrice.lean) gives the exact TV for one signing request. Multiply the signing success probability (1 − 1/r) by the average timeout probability over sampled keys and nonces, using each actual list size. [SharpPrivacyTrialFamily.lean](device-binding/DeviceBinding/SharpPrivacyTrialFamily.lean) shows that polynomial reply counts allow polynomially many trials and negligible timeout. This statement concerns the simulation cutoff alone.

## Sharper bounds and reader comparison

[SharpDateThreeReaders.lean](device-binding/DeviceBinding/SharpDateThreeReaders.lean) proves that each of three compatible honest pairs passes both verifier checks and yields the same value and blinding to its DATE reader. The actual BBS, PS and keyed BBS# calls can have independent inputs outside the required common DATE data. Both BBS returns remain explicit. [SharpDateThreeReaderFixture.lean](device-binding/DeviceBinding/SharpDateThreeReaderFixture.lean) checks six calls and the opening (1,1) with distinct digest choices and six distinct DATE words. This exercise uses the existing test basis and pairing. It makes no claim about finding siblings for arbitrary provers.

[SharpReplayNonceContactLive.lean](device-binding/DeviceBinding/SharpReplayNonceContactLive.lean) bounds D by m/(2²⁵⁶·r³) when at most m addresses in total were occupied before an independent uniform 32-byte nonce. The count includes all three tags. No digest injectivity is needed. [SharpHonestSampleCost.lean](device-binding/DeviceBinding/SharpHonestSampleCost.lean) improves the expected honest run bound to 4a for arbitrary priors. An occupied cell can still affect individual replay traces.

[SharpPrivacyRowLive.lean](device-binding/DeviceBinding/SharpPrivacyRowLive.lean) uses one real earlier DATE lookup and the two-holder [0,3] example. With a one-word unclassified book the capped simulator pays exactly (1−1/r)(7/8)ᵗ for the one-attempt experiment. This timeout and a real hit are different events. [SharpPrivacyAnchoredCost.lean](device-binding/DeviceBinding/SharpPrivacyAnchoredCost.lean) filters by the actual public preparation. With a complete list of length ≤ m, sound metadata and known commitments for relevant occupied cells, expected trials are at most 1 + ((m+1)³−1)m/r. At t+1 attempts the live and two-signing simulations cost at most (1−1/(m+1)³)ᵗ⁺¹·m/r. The honest wallet does not retry on a simulation timeout.

[SharpHonestRawAliasBound.lean](device-binding/DeviceBinding/SharpHonestRawAliasBound.lean) gives an exact disjoint decomposition. Raw identification failure is framed recovery failure plus the probability of a delivered record with another admitted raw encoding for its recovered value at that holder. This second input need never have been signed. The successful row remains available in either case of raw uniqueness.

## One installation for all three guarantees

[SharpProfileComposition.lean](device-binding/DeviceBinding/SharpProfileComposition.lean) gives `Profile.combine` at one registration distribution, request function, digest rule and uniform 32-byte nonce. It retains the registration in the joint laws. [SharpProfileSecurity.lean](device-binding/DeviceBinding/SharpProfileSecurity.lean) defines the security claim and its four provider charges. The adversarial strategy runs its own pre-nonce signing and oracle client. Both honest choices use a common prior, receive their own signer replies and satisfy the same raw admissibility premises. The resulting equalities cover both the single-request view and the separate two-request game. They do not equate the adversarial and honest programs.

[SharpPrivacyPublicObserver.lean](device-binding/DeviceBinding/SharpPrivacyPublicObserver.lean) isolates what the simulation uses. The public installation, request, digest rule, nonce program and table suffice for the built-in simulator. The capped version also takes a fixed kernel, with a specific public index and listing in the anchored case. The signing coin is drawn inside the simulation. The challenger retains the issuer scalar. In the two-call comparison the original signer is real and only the subsequent presentation is simulated.

The three sizes are distinct. The finite guesser counts distinct relevant stored **words**. The anchored bound uses the length of a covering **address list**. The contact bound uses the total number of occupied **pre-nonce cells**. [SharpPrivacyRowCost.lean](device-binding/DeviceBinding/SharpPrivacyRowCost.lean) realizes sound public metadata on one DATE cell, giving at most 1+7/r expected trials for a held credential and live TV at most (7/8)ᵗ⁺¹/r at t+1 attempts.

[SharpHonestSameDateLive.lean](device-binding/DeviceBinding/SharpHonestSameDateLive.lean) tests raw value 1 for two different holder points. The probability of both issue successes and correct row matching is (1−1/r)². [SharpHonestPairEncoding.lean](device-binding/DeviceBinding/SharpHonestPairEncoding.lean) eliminates the raw alias term on the two-holder test policy.

## An actual earlier DATE read

[SharpProfilePrefixContract.lean](device-binding/DeviceBinding/SharpProfilePrefixContract.lean) gives `Profile.Prefix.combine`. Both honest comparisons retain the full visible history and cache from a common random prefix drawn before the installation. Each side pays the contact probability D for the simulator that stops on contact. The two real views agree exactly. With at most m occupied prior cells, D ≤ m/(2²⁵⁶ r³). The fresh nonce is independent. This is a joint statement before any selection on acceptance, history or issuer.

[SharpProfileExample.lean](device-binding/DeviceBinding/SharpProfileExample.lean) instantiates the result with a real DATE lookup from empty, the reply left in the table, and one signing call. In `Example.installed` the security client has q₁ = 1, q₂ = 3 and s = 1. Its allowance is 2⁻²⁵⁶ + 9ℓ/2³⁸⁴ plus the four provider advantages. It has at most 10 expected complete phase-two runs, or a hard limit of t+1 with 10/(t+1) charged once for stopping. Its fallback on refusal is arbitrary. The honest wallets stop on refusal.

[SharpProfileApplication.lean](device-binding/DeviceBinding/SharpProfileApplication.lean) proves `Example.issuance` for the first wallet and the security client. The issuer, optional response, earlier table and successful log have the same joint distribution, including refusal with probability 1/r. Their subsequent programs differ. `Example.holders` proves that both eligible holders have positive recovery probability, equal observable distributions, and 0 < D ≤ 1/(2²⁵⁶ r³). A separate indexed simulator has TV at most (7/8)ᵗ⁺¹/r after t+1 attempts.

[SharpProfileEvents.lean](device-binding/DeviceBinding/SharpProfileEvents.lean) gives `Example.strict_events` on one fixed-tape strategy without a cutoff. The probability of acceptance without a supporting record is strictly smaller than the probability of acceptance with missed recovery, which is strictly smaller than acceptance. A saved DATE reply can preclude a sibling even for a legitimately issued, accepted packet.

## Evidence at `5bf07056`

The 23 carried modules and 242 new modules match their source and object digests. The incremental audits cover 6,520 declarations including 3,346 internal declarations, with 1,832 distinct named checks including three separately checked definitions. No fresh package rebuild or ACL2 recertification was used. The ACL2 tree is unchanged from `bfb3cf23`.

A separate dependency walk through the types and proofs of 29 endpoints reached 3,266 distinct first-party declarations in 316 modules. `Profile.Prefix.combine` reaches 2,164 in 219 modules, including `BbsSharp.reader_sound`, `Frame.joint_of_aligned` and `Keyed.delivered_frame`. Its dependencies in earlier scheme files cover representation algebra, uniform sampling, scalar bounds, DATE intervals and simulation, and lazy table steps. The three-core reader tests and concrete generator fixtures are separate roots. The keyed guarantee uses its own four provider terms.

## Four-run limit on honest recovery

[SharpProfileCap.lean](device-binding/DeviceBinding/SharpProfileCap.lean) gives `Profile.Capped.one_show`, `original_law` and `privacy` on the actual one-call client. For every admitted plan, even with an occupied prior, the operational cutoff preserves the joint law of issuer, log, original outcome, cache, three replies and saved siblings. The run counter becomes the smaller of the original count and four. Signing refusal and failed wallet guards spend zero replay runs. [SharpReplayThreshold.lean](device-binding/DeviceBinding/SharpReplayThreshold.lean) proves that on a fresh eligible draw this particular search can return all three siblings with positive probability exactly when it permits at least three runs after the original. The arbitrary-prover bound is unchanged.

[SharpProfileLedger.lean](device-binding/DeviceBinding/SharpProfileLedger.lean) joins the honest wallet to the same `Framed` and `Supported` tests used for adversarial recovery. Every released packet has a supporting issuance and the actual honest report cannot win any provider test. For both replay budgets, the mass of acceptance without a returned frame is exactly a − (a − D)·onePass³. [SharpProfileGap.lean](device-binding/DeviceBinding/SharpProfileGap.lean) proves this mass lies strictly between zero and a when D < a, even when D = 0. A missing sibling does not invalidate the original.

[SharpPrivacyRowNoncePrefix.lean](device-binding/DeviceBinding/SharpPrivacyRowNoncePrefix.lean) sharpens the indexed simulator bound for the earlier DATE read to (7/8)ᵗ⁺¹/(r·2²⁵⁶). The new uniform nonce must equal the previous one before that entry can affect the guesses. This cap counts simulation trials separately from replay runs.

## Public DATE lookup after issuer sampling

[SharpProfileAfterContract.lean](device-binding/DeviceBinding/SharpProfileAfterContract.lean) gives `Profile.AfterKey.combine`. The lookup receives the public parameters after installation, before signing and the new nonce. Its history and cache stay visible. A common independent tape must realize its distribution at each public input. The tape may remain hidden. An observable contact marker preserves the exact distance D to the suppressing simulator. The second comparison, `AfterKey.issuer_equal`, retains both signing attempts and needs no tape representation.

[SharpProfileInstalledRow.lean](device-binding/DeviceBinding/SharpProfileInstalledRow.lean) uses an actual earlier DATE read. The digest is evaluated at the sampled issuer point. `IssuerRow.two_keys` checks that two supported issuers can select different cells. `InstalledRow.issuance` matches the first wallet to the security client's signing prefix, including the sampled key, optional response, stored reply and successful log. The honest wallet stops on refusal. The security client can continue with a fallback. Its budgets are one earlier read, one signing call and three prover reads. Its four provider advantages remain explicit.

[SharpProfileInstalledComparison.lean](device-binding/DeviceBinding/SharpProfileInstalledComparison.lean) proves equal views for two eligible holders, 0 < D ≤ 1/(2²⁵⁶·r³), and positive accepted framed return mass (a − D)·onePass³ for each. The alternative public simulator with an index and t + 1 attempts costs at most (7/8)^(t+1)/(r·2²⁵⁶) in statistical distance. This is one presentation. The choice of holder is fixed before sampling.

At `54b2321e` the cumulative receipts cover 294 modules, 7,299 declarations including 3,910 internal declarations and 1,976 named checks. The new dependency walk from 18 endpoints reaches 2,728 first-party declarations in 300 modules. `AfterKey.combine` reaches 2,196 in 229 modules without the concrete test fixtures. The 190-entry ACL2 digest manifest is unchanged.

## Lists of public lookups and repeated replies

[SharpPrefixContract.lean](device-binding/DeviceBinding/SharpPrefixContract.lean) gives `Profile.Lookups.contract`. A bounded list of prior addresses may depend on the sampled public parameters. Its entries are fixed before reading replies. Each lookup uses the same lazy table. The construction provides the independent tape representation, coverage of occupied cells and public enumeration used by the earlier bounds. The security client and the first honest wallet have exactly the same pre-nonce distribution through one signing attempt. This preserves the ordered replies, cache, optional signature and successful log. The client can use any separately budgeted continuation.

The pre-nonce client makes at most q lookups and one signing request. The general query-count bound charges q/2²⁵⁶. The refinement below prices actual accepted contact. The honest contact bound charges m/(2²⁵⁶·r³) for m distinct addresses. Two real wallets have the same verifier view. A single public simulator for this view costs at most 2⁻ᵏ in statistical distance with (m + 1)³ k trials. The separate issuer comparison includes two real signing attempts and the ledger. It has a common simulator with the same bound. These count simulation trials, excluding the cost of a trial.

[SharpPrefixTwice.lean](device-binding/DeviceBinding/SharpPrefixTwice.lean) applies this to two earlier reads of the same DATE cell at the installed issuer. The second answer is the first answer. One cell is occupied. Removing the duplicate reply from the history recovers the complete one-read honest law. The contact price stays positive and unchanged. The bounded simulator uses 8k trials. The security test uses two earlier reads, one signing attempt and three prover reads.

## Charging actual contact in recovery

[SharpCacheRecovery.lean](device-binding/DeviceBinding/SharpCacheRecovery.lean) gives `Keyed.Sample.Recorded.recovery`. Keep the actual client state and cache with the issuer, log, nonce, packet and three original answers in the scoring experiment. The public report and provider programs have their existing inputs. Let H be the joint probability that the original is accepted and at least one of its three verifier addresses already occurs in that pre-nonce cache. H is measured before selecting any successful record or presentation.

Both an accepted framed miss and an accepted original with no supporting issuance are bounded by H + (q₂ + 6)ℓ/2³⁸⁴ + the four provider advantages. A stopped trial adds (q₂ + 7)/(t + 1) once, with its own stopped programs. This changes neither the signing nor the execution budget. H belongs to the arbitrary client, while D above belongs to the honest wallet.

[SharpPrefixCharge.lean](device-binding/DeviceBinding/SharpPrefixCharge.lean) gives H ≤ m/2²⁵⁶ from m occupied addresses or H ≤ b/2²⁵⁶ from b possible earlier nonce values for this request. [SharpPrefixNamed.lean](device-binding/DeviceBinding/SharpPrefixNamed.lean) checks a three-address packet with one old nonce and the repeated DATE fixture with two lookups of one address. Each pays at most 2⁻²⁵⁶ for this term. The first client still makes three calls and the second two. The earlier packet need not have been accepted.

[SharpPrivacyReadTwice.lean](device-binding/DeviceBinding/SharpPrivacyReadTwice.lean) checks a fixed two-payload public index for the test digest that varies across issuer points. In this example the public simulator pays at most 2⁻²⁵⁶·(7/8)^(t+1) for t + 1 trials. The two-signing comparison keeps its own 8k trial cap and 2⁻ᵏ bound.

At `77067691` the cumulative receipts cover 321 modules and 7,970 declarations including 4,369 internal declarations and 2,118 named checks. The new dependency walk reaches 2,773 first-party declarations in 306 modules across 17 roots. The generic `Recorded.recovery` and `Trio.installed` proofs use no fixture modules. The 190-entry ACL2 digest manifest remains unchanged.

## Matching the live wallet after issuance

[SharpBridgeContract.lean](device-binding/DeviceBinding/SharpBridgeContract.lean) gives `Bridge.installed` for one fixed registration with an actually sampled issuer key. The same client makes the earlier lookups, requests one signature and runs the randomized holder. The strategy receives its ordinary wallet state and the public key. Neither the signing secret nor the challenger log goes to replay. The recorded experiment retains them for scoring.

`Bridge.one_original` equates the projected original laws including the ordered replies, prior cache, issuer, log, optional nonce, released packet and final wallet table. Refusal suppresses the nonce. A failed wallet guard after signing keeps the successful log and nonce. The mandatory-packet interface sends a packet with a zero blinded holder point on either kind of stop. It always rejects. There are up to three post-nonce prover lookups plus three verifier calls, including verifier calls on the marker. The observed wallet table at either stop is the actual pre-decoration table.

For this client H = D. The accepted-contact term equals both the honest release-contact mass and the distance to the simulator which suppresses prior hits. `Bridge.privacy` also compares two real views with potentially different fallback packets. `Bridge.no_row_zero` gives zero probability of accepted originals without a supporting record for this admitted wallet. This is separate from finding the record by replay. The general recovery bound still carries its four provider terms. Equality of the original laws gives no identity of the replay continuations. The dedicated honest run limit is four. The generic bound at q₂ = 3 is ten expected complete runs.

## One private draw throughout the scored replay

[SharpBridgeReplay.lean](device-binding/DeviceBinding/SharpBridgeReplay.lean) moves the holder's private draw outside replay without changing the saved original, verifier replies, siblings or execution count. The continuation makes no further private draws. Both wallet guards and arbitrary starting caches remain in the law.

[SharpBridgeFour.lean](device-binding/DeviceBinding/SharpBridgeFour.lean) proves `Bridge.four_law`. At three extra executions the scored program projects to the entire monitored honest program, including the actual sibling results. On a refusal or wallet stop the scored program charges one execution and issues three verifier reads. The wallet projects to zero executions and exposes its earlier table. On a release the scored counter is retained and the verifier rereads the same three cells. This comparison concerns the installed client.

[SharpBridgeTwice.lean](device-binding/DeviceBinding/SharpBridgeTwice.lean) tests both holders with a concrete rejecting marker and two earlier DATE lookups at one cell. The two projected views agree at every cutoff, the alias term vanishes under the fixture policy and the contact charge is strictly positive. For the two-tag example digest the capped simulation bound is 2⁻²⁵⁶(7/8)ᵗ⁺¹.

`32a0cc85` includes 355 checked BBS# modules across the base and subsequent batches. The cumulative inventory reconciles 2,251 named checks. The new dependency trace follows 18 roots through 2,914 first-party declarations in 337 modules. The ACL2 tree is unchanged.

## Actual recovery at each cutoff

[SharpBridgeSchedule.lean](device-binding/DeviceBinding/SharpBridgeSchedule.lean) gives `Bridge.exact_at` on the actual scored trial. The input must be admitted at every installed issuer key. The public list of prior reads has a finite length bound. Let c = t + 1 be the operational cap including the original execution. Let a = (1 − 1/r)³ and let D denote the unfiltered joint contact mass for this client.

| Scored event | c < 4 | c ≥ 4 or uncapped |
| --- | --- | --- |
| Original accepted | a | a |
| Accepted with a returned frame | 0 | (a − D)·onePass³ |
| Accepted with no returned frame | a | a − (a − D)·onePass³ |
| Accepted with no supporting issuance | 0 | 0 |

`Bridge.sibling_floor` requires at least four complete executions for a triple returned by this extractor. On the admitted wallet, every cap of at least four preserves the saved output and clips the charged count at the cap. This gives no hard upper bound for the uncapped run. The four public report tests never win on this particular honest installation. The arbitrary-client theorem still has four separate provider terms.

[SharpBridgeWitness.lean](device-binding/DeviceBinding/SharpBridgeWitness.lean) gives `Bridge.witnessed` for two holders, both with a raw record, one real signing attempt and two earlier DATE lookups at a single cell. Both have positive joint recovery probability exactly at c ≥ 4. At every cap the projected observer laws agree, the alias term vanishes, and the raw miss probability equals the frame miss probability. Signing refusal has probability 1/r. A wallet stop after signing has joint probability 1 − a − 1/r. The related test generators only support the functional example.

## Including the capped replay count

`Bridge.countedView` gives the designated verifier the ordinary observation plus the recorded count for the extractor capped at four executions. It keeps refusals and wallet stops. It excludes siblings, the private tape and the signing log. This is a count in an analysis experiment, with no inference about device timings.

* `Bridge.recorded_interval` and `recorded_mean` give one to four runs on every supported trace and 1 + 3(a − H) ≤ E[runs] ≤ 1 + 3a for the admitted client.
* `Bridge.counted_sim` gives exactly H in total variation for the suppressing simulator with the public prediction of four on release and one on stop. At an empty prior the distributions agree. `counted_pair` gives an upper bound H for the two real counted views.
* `Replay.HonestRun.occupied_support` explains why the cap matters. On a fixed eligible tape with a prior hit the uncapped count has support {1, 2³⁸⁴ + j}, with j the zero-based first occupied role. To take the long branch the independent positional checks must all agree with the occupied raw words. This is an existence statement about support, without a lower bound of practical significance on that probability.

## Exact public count at any cutoff

The projection in `Bridge.original_count` preserves the full original draw jointly with the real counter. `Bridge.public_count` samples that counter at the ordinary observation. `Bridge.fullCost_bits` and `cappedCost_bits` require just a no-packet marker or three ordered bits identifying the previously occupied slots, plus fresh independent randomness. The words used internally by the sampler do not change the cache. No signing log, issuer exponent or sibling is needed by this sampler.

* `Bridge.equal_counts` strengthens the previous upper bound. The two eligible real observations have identical laws including the actual count, for any common cutoff and also uncapped.
* `Bridge.count_transfer` preserves the exact distance to any comparison law when the same sampler augments that law. `counted_distance` gives H for the suppressing simulator. `counted_bounded` retains the 2⁻ᵏ bound with visible timeout.
* For a fixed eligible draw with h > 0 occupied roles, `Replay.HonestRun.Pad.tail` gives probability (2³⁸⁴)⁻ʰ of more than four executions. `Bridge.over_four` and `mean_all` give the exact averages on the whole issued experiment, upper bounds H / 2³⁸⁴ on the tail and 4 on the mean. These are counts of complete executions in this proof experiment. Generic adversaries retain the earlier budget.

## Sharpness on one stored DATE address

* `Bridge.bit_law` constructs the count jointly with the full designated-verifier view, using only the public occupancy bits. `trial_mean` and `trial_tail` use the counter of the actual sampled-issuer trial. In contrast, `Setup.charge` denotes the sum of provider advantages.
* `Bridge.one_trial_tail` attains H / 2³⁸⁴ when there is at most one distinct prior cell at each installed key. `twice_sharp` has two repeated reads of a single DATE address. Both eligible holders attain the same positive D / 2³⁸⁴ and have identical counted observations at every common cutoff.
* `Bridge.flag_frame` proves that a returned sibling set on this honest client is equivalent on support to acceptance with an actual returned frame. `visibleWords_cells` proves public readback of all three original replies on release. On a fresh eligible draw, `Replay.HonestRun.fresh_joint` retains the count, the original and the return bit. Its success probability depends on the replies.

## Testing the returned frame and two same-date enrollments

`Bridge.recovered_test` permits any common test of the designated-verifier view and the execution count together with actual verified frame recovery. `equal_tallies` gives equality for two eligible real choices with this bit included, at any fixed cutoff or uncapped. `tally_fields` uses the occupancy marker and the three original words from the final table. Its bit is false on stops, prior contact or fewer than four allowed runs. Fresh trials with enough budget use the actual word-dependent return probability, with pointwise error at most 3(ℓ − 1)/(2³⁸⁴ − 1). The sampler reveals neither a witness nor a sibling. The existing protocol observation is unchanged.

The separate `Honest.Online.SameDate` test uses one issuer and two real requests with the same encoded value 1 but different holder points. `actual_rows` and `release_probability` retain the ordered history, both attempts and acceptance probability (1 − 1/r)⁴. `Privacy.SameDateShow.sampled` gives exact equality when either holder presents, including refusal paths and the visible front. `Keyed.Selection.pair` preserves an actual singleton framed return on extending the log to those two distinct holders. These related generators test functionality only.

## Two requests and one replayed presentation

[SharpCommonSampleAudit.lean](device-binding/DeviceBinding/SharpCommonSampleAudit.lean) fixes the two requests before sampling the issuer. The signer handles both, even if the first is refused. The wallet receives the replies. It proceeds only after two successes. This test begins with an empty logical table. `Common.sampleAudit_project` recovers the unfiltered ordinary view after forgetting the private replay data and count. `Privacy.SameDateShow.audit_sampled` and `audit_fixed` give exact equality of issuer observations under the two choices, including the attempt history, wallet front, decision and final table.

| Event in this test | Unconditional probability |
| --- | --- |
| Both requests succeed | (1 − 1/r)² |
| The keyed verifier accepts | (1 − 1/r)⁴ |
| All three replay siblings are returned | (1 − 1/r)⁴ · `Replay.HonestRun.hitRate` |

`SameDate.audit_positive` proves that the last event has positive probability for either choice. The replay counts zero runs at either kind of stop and four on release. This count excludes the two signing calls. On a completed replay for aligned distinct holders, `Common.audit_pair` identifies the selected signing record and the chosen credential. The issuer does not see the recovered credential or the siblings.

## Which response was used?

[SharpSameDateRecovered.lean](device-binding/DeviceBinding/SharpSameDateRecovered.lean) checks both successful records, the same encoded value, the original nonce, the retained packet and replies, acceptance, and the exact credential and blinding returned on replay. [SharpSameDateJoint.lean](device-binding/DeviceBinding/SharpSameDateJoint.lean) puts this check and the previous table's rates on the same experiment. Distinct holder points ensure that the unique row returned by the scan is the presenting holder's row, including when it comes second. For every common test of the issuer observation and count, the joint probability of that test and correct recovery agrees under either choice. The issuer may see the success bit. The credential, opening, sibling responses and selected row remain private.

For a duplicate pair, [SharpCommonDuplicateRecord.lean](device-binding/DeviceBinding/SharpCommonDuplicateRecord.lean) gives a supported run with two different replies for the same holder point and value. The wallet uses the second reply. The honest reader recovers that second credential, including its tag and exponent. The scan selects the first matching row and cannot select the second in this run. General attribution promises a successful issuance of the pair. It need not identify a unique signing event.

## A general rule for two requests

[`Common.two_requests`](device-binding/DeviceBinding/SharpCommonTwoRequests.lean) applies to any registration satisfying the installed setup and admission conditions, with one common request and initially empty logical table. The holder points and encoded messages may each be equal or different. The choices of request and holder data may depend on the sampled public installation. This is a fixed pair of signing programs, followed by one showing.

The rates in the two-request table above apply unchanged. A complete return coincides on support with [`FirstMatch`](device-binding/DeviceBinding/SharpCommonFirstMatch.lean), which checks the exact credential and blinding, the original packet and verifier words, and the first matching successful entry for the holder point and encoded value. The mean is 4(1 − 1/r)⁴ complete proof executions, excluding issuance. This experiment performs zero executions at a stop. The mandatory-packet scoring experiment described earlier has a different stop convention.

| When the second credential is presented | Which logged response matches? | Regression |
| --- | --- | --- |
| Different holder, same value | Second | `SameDate.joint` |
| Same holder, different value | Second | `SameHolder.second_test` |
| Same holder and value, different responses | First | `Common.duplicate_record` |

Both choices have exactly the same issuer-visible law, including refusals, the public preparation on a wallet stop, the keyed decision, final cache, count and one recovery bit. [The presentation simulator](device-binding/DeviceBinding/SharpCommonSimulated.lean) uses the public installation, request, digest rule, nonce program and one permission bit from the two actual signing attempts. The original signer and log remain in place. [The sampler for the count and recovery bit](device-binding/DeviceBinding/SharpPrivacyAuditPublic.lean) uses public parameters, request, digest rule and the optional nonce, packet and table. It receives no issuer secret or private credential. No extraction from a public transcript alone follows.

At `7301d452`, tracing the type and proof of `Common.two_requests` reached 1,531 first-party declarations in 156 modules. No fixture declarations occurred. Shared scalar, cache and DATE utilities in earlier scheme files remain dependencies. The example bases used in the three regressions carry no hardness claim.

## When signing is impossible at some issuer keys

[Eligibility.joint](device-binding/DeviceBinding/SharpEligibilityJoint.lean) keeps both real signing attempts, even when either is certain to fail. Write μ for the probability of sampling a key at which both requests could be signed. A request can be signed if the policy allows it, the holder point is nonzero, encoding succeeds, and the signed numerator is nonzero. The wallet assumptions, including the holder relation and DATE interval, must hold for both requests at every key where both are signable. This condition excludes pairs of signable requests with invalid wallet inputs.

With the empty initial table and one showing, both signatures succeed with probability μ(1 − 1/r)². Acceptance has probability μ(1 − 1/r)⁴. Multiply this last probability by `hitRate` for the first matching record and by four for the expected audit count. Recovery has positive support exactly when μ > 0. Both choices have the same issuer observation, including refusals, count and recovery bit. This audit makes zero presentation runs on a refusal or wallet stop. The separate totalized single-request security experiment still charges the verifier on stops.

[Original.experiment](device-binding/DeviceBinding/SharpEligibilityOriginal.lean) tests the two existing input records under the original example policy. Both are signable exactly at issuer scalar 1, so μ = 1/(r − 1). The small mass illustrates how an unconditional rate can differ from a rate conditional on key eligibility. The example uses deliberately related generators and makes no binding-security claim.

## Two requests on an existing table

[Common.Prior.two_requests](device-binding/DeviceBinding/SharpPriorTwoRequests.lean) keeps any common initial table fixed by the installation at the sampled key. Each of two request programs is fixed before sampling. The same issuer makes both attempts. One presentation follows if both succeed and the wallet passes its guard. The two choices give exactly the same issuer distribution with all earlier replies, the final table, decision, observed preparation, actual run count and a single recovery bit. An earlier hit never erases a real packet. No bound on the number of earlier replies is needed for this equality.

[Prior.publicCountBit](device-binding/DeviceBinding/SharpPriorDisplay.lean) samples the two additional outputs from the installed public parameters, request, digest rule, input table and the optional nonce, packet and final table. The complete observation still comes from real issuance and a real presentation. The issuer knows its own scalar, both attempts, replies and successful log. The private readout, holder scalar and chosen credential remain outside that observation. The [empty specialization](device-binding/DeviceBinding/SharpPriorSample.lean) is the original audit, where the stronger public presentation simulation remains available.

Write A = μ(1 − 1/r)⁴ and let H₂ be the probability that a released packet actually reads an occupied address among its three queries in this same two-request experiment. [Prior.partition and touched_rate](device-binding/DeviceBinding/SharpPriorContact.lean) give acceptance A and [first-match recovery](device-binding/DeviceBinding/SharpPriorMatch.lean) (A − H₂) · `hitRate`. A successful recovery has positive support precisely when a released packet with three fresh cells has positive support. The charge H₂ concerns recovery. Distinguishing the two real choices costs zero even if H₂ is large. There is no conditioning on success or on which record the issuer would prefer to see.

The audit uses zero runs on a refusal or wallet stop, one to four runs on release, and exactly four on successful recovery. Even on completion the scan chooses the first row matching the signed pair. It need not select the row with the same signature bytes. All statements concern one show and logical tagged replies. They give no adaptive-session result.

## A reachable test of the two-request charge

[Prior.extra_contact](device-binding/DeviceBinding/SharpPriorTransfer.lean) connects H₂ to the earlier single-request measure when both requests meet all wallet conditions at every sampled key. Let D be the distance from the one-request real presentation to the specific simulator that suppresses occupied releases. Then H₂ = D · (1 − 1/r). The second signing attempt explains this factor. [Prior.extra](device-binding/DeviceBinding/SharpPriorExtra.lean) proves it for any test of the projected public trial that is false on signing refusal. This projection forgets issuer history. The separate issuer-choice theorem above retains it.

[Prior.one_read](device-binding/DeviceBinding/SharpPriorWitness.lean) uses two different holders and values, the sampled issuer and the actual uniform 32-byte nonce. A [single earlier DATE lookup](device-binding/DeviceBinding/SharpPrivacyRow.lean) from empty can produce the stated table. For every fixed stored reply, either choice has both of the following outcomes with positive probability.

* Both signing calls succeed and the packet verifies. A prior contact prevents the audit from returning all siblings. The mass of such contacts is H₂.
* Both signing calls succeed and the audit recovers the actual credential with a first matching record. Its probability is ((1 − 1/r)⁴ − H₂) · `hitRate`.

Here 0 < D ≤ 1/(2²⁵⁶ r³), so the contact term in this example is small. The [issuer-choice law](device-binding/DeviceBinding/SharpPriorTwoRequests.lean) gives exactly zero distinguishing distance between the two real choices. The two distances answer different questions. This functional test uses related generators. It does not estimate deployed security or model a second showing.

## Public presentation simulation with two real requests and earlier replies

The issuer processes both requests before any presentation simulation. The presentation stage receives the public installation, request, nonce, digest rule, prior table, required public coverage inputs and permission to proceed. It receives neither the issuer scalar nor the selected holder, signing history or credential. The surrounding issuer experiment retains the actual signer, attempts, coins, responses, records and cache. The cap below counts simulation trials separately from honest replay executions.

[Prior.distance](device-binding/DeviceBinding/SharpPriorSimulation.lean) and [ReadList.common_audit_distance](device-binding/DeviceBinding/SharpPriorReadDistance.lean) give exact preservation of statistical distance when appending the run count and first-match bit. The same randomized function adds both to the real and simulated views. It retains the whole previous view, so projecting back proves the reverse inequality. [Prior.record_matches](device-binding/DeviceBinding/SharpPriorSimulation.lean) and [ReadList.readAt_matches](device-binding/DeviceBinding/SharpPriorReadMatch.lean) interpret the real bit using the original credential, actual nonce, replies and first matching signed pair. The annotation contains only a count and a Boolean.

| Comparison after appending the count and bit | Guarantee | Required public inputs and scope |
| --- | --- | --- |
| Two real choices | Identical distributions | One showing on a common table, with both requests admitted whenever both can be signed. |
| [Covered simulator](device-binding/DeviceBinding/SharpPriorCovered.lean) | TV ≤ (1 − 1/(m+1)³)ᵗ for t attempts, hence ≤ 2⁻ᵏ for (m+1)³k attempts | Sound metadata and a public listing covering the relevant cells at each installed key and supported nonce. Here m bounds the number of distinct stored words after filtering. |
| [Public lookup list](device-binding/DeviceBinding/SharpPriorReadDistance.lean) | Same bound, retaining the actual list of replies and final table | Draw registration and issuer, execute the public list and retain repeats. Both input plans satisfy admission. Here m bounds the number of distinct addresses in the list. |
| [Suppressing simulator](device-binding/DeviceBinding/SharpPriorSuppressExact.lean) | TV = H₂ exactly | No public cover needed. H₂ counts actual released packets contacting an earlier cell, in this same two-request law. [The list version](device-binding/DeviceBinding/SharpPriorReadSuppress.lean) measures the contact event after the actual earlier lookups. |

[Prior.append_support](device-binding/DeviceBinding/SharpPriorFill.lean) distinguishes three outcomes. Signing refusal leaves the nonce absent, and a wallet stop retains the nonce and preparation. Both give (0, false). Only a simulator timeout gives no count or bit, with the nonce and issuance evidence retained. These statements supply no total-time or adaptive-history claim.

## Milestones

| Checkpoint | Scope | Validation |
| --- | --- | --- |
| Base · `4cd05c94` | Integrated 23 archived BBS# modules from `fc6053c1` on `bfb3cf23`. | Both aggregate imports passed. Axiom audit covered 829 declarations in these modules, 144 named queries and 3 additional definition checks. |
| First · `0b94f835` | Reusable reader, joint scan, verifier decomposition and cost, raw honest trial, public one-show simulation. | Strict checks and aggregate imports passed. Axiom audit covered 530 declarations in 19 new modules, 180 named checks. |
| Second · `199e4ea6` | Same-original pair bound, native DATE report, exact honest trial, issuer prefix and prior-cache privacy. | Strict checks and aggregate imports passed. Axiom audit covered 300 declarations in 14 new modules, 112 named checks. |
| Third · `f9a308b5` | Fixed-issuer recovery and operational cutoff, four report clients, online signing and privacy after actual issuance. | Strict checks and aggregate imports passed. Axiom audit covered 446 declarations in 18 new modules, 148 named checks. |
| Fourth · `133a1227` | Sampled registration, matching recovery clients, exact scalar fibre, earlier-cell privacy and signing assumptions. | Strict checks and aggregate imports passed. Axiom audit covered 448 declarations in 18 new modules, 178 named checks. |
| Fifth · `192376c6` | Exact honest output, sampled cache privacy, signing-point alternatives and replay cost. | Strict checks and aggregate imports passed. Axiom audit covered 332 declarations in 19 new modules, 94 named checks. |
| Sixth · `4d350f7b` | Scored one-call law with retained credential and aborts, direct row analysis, two-holder test and one-show simulation retaining issuer coins. | Strict checks and aggregate imports passed. Axiom audit covered 405 declarations in 23 new modules, 146 named checks. |
| Seventh · `b2a75e07` | Same-row frame theorem, exact four-run count from empty, fixed-query prior behavior and public contact. | Strict checks and aggregate imports passed. Axiom audit covered 364 declarations in 16 new modules, 86 named checks. |
| Eighth · `4ef94217` | Exact simultaneous online law, closed replay probability, two-holder and occupied-row applications. | Strict checks and aggregate imports passed. Axiom audit covered 209 declarations in 10 new modules, 40 named checks. A dependency trace reached 2,068 first-party declarations in 201 modules. |
| Ninth · `0d025806` | Arbitrary fixed prior equality, sampled key and common two-call experiment. | Strict checks and aggregate imports passed. Axiom audit covered 217 declarations in 7 modules, 66 named checks. |
| Tenth · `fd22d598` | Sampled registration, address sharing, common full issuer log and exact mathematical simulation. | Strict checks and aggregate imports passed. Axiom audit covered 235 declarations in 12 modules, 86 named checks. |
| Eleventh · `838715a6` | Finite public prior simulation, cutoff, holder-scoped encoding and concrete nonce. | Strict checks and aggregate imports passed. Axiom audit covered 347 declarations in 18 modules, 136 named checks. A separate dependency trace reached 1,950 first-party declarations in 185 modules. |
| Twelfth · `46d4d690` | Identification of the actual logged raw value, exact one-call TV and a common trial cap for both issuer views. | Strict checks and aggregate imports passed. Axiom audit covered 173 declarations in 13 modules, 86 named checks. |
| Thirteenth · `bd77cbb0` | Equal DATE readers, a signed four-run recovery with positive probability, and timeout at fixed public preparation. | Strict checks and aggregate imports passed. Axiom audit covered 269 declarations in 12 new modules, 67 named checks. |
| Fourteenth · `65c4fcf0` | Three honest DATE readers, raw alias partition, prior contact, one-row simulation and improved costs. | Strict checks and aggregate imports passed. Axiom audit covered 340 declarations in 15 new modules, 91 named checks. |
| Fifteenth · `d48f754a` | One sampled profile, simulator inputs, sound prior metadata and equal-date holder selection. | Strict checks and aggregate imports passed. Axiom audit covered 393 declarations in 11 new modules, 83 named checks. |
| Sixteenth · `5bf07056` | Recorded DATE read, shared signing prefix, two holders and distinct security events. | Strict checks and aggregate imports passed. Axiom audit covered 683 declarations in 17 new modules, 86 named checks. |
| Seventeenth · `49e6419e` | Hard honest cutoff, common frame, strict miss gap and indexed prior cost. | Strict checks and aggregate imports passed. Axiom audit covered 306 declarations in 14 new modules, 63 named checks. |
| Eighteenth · `54b2321e` | Installed issuer-dependent prior, exact privacy and honest return, signing prefix and indexed simulator on the actual lookup. | Strict checks and aggregate imports passed. Axiom audit covered 473 declarations in 15 new modules, 81 named checks. |
| Nineteenth · `1bd9ec51` | Bounded lookup lists, common signing prefix, public simulators and a two-read DATE test. | Strict checks and aggregate imports passed. Axiom audit covered 353 declarations in 15 new modules, 75 named checks. |
| Twentieth · `77067691` | Actual accepted contact, covered nonce bounds, retained state and cache, indexed comparison with two DATE calls. | Strict checks and aggregate imports passed. Axiom audit covered 318 declarations in 12 new modules, 67 named checks. |
| Twenty-first · `87acb810` | Joined the unfiltered randomized wallet, recorded acceptance, prior contact, exact observer comparison and successful issuance support. | Strict checks and aggregate imports passed. Axiom audit covered 347 declarations in 19 new modules, 79 named checks. |
| Twenty-second · `32a0cc85` | Fixed the private draw throughout replay and matched the four-run saved record. Two holders use the same installable blank marker. | Strict checks and aggregate imports passed. Axiom audit covered 371 declarations in 15 new modules, 54 named checks. |
| Twenty-third · `13be5aa8` | Exact scored recovery and reporting events, two actual holders and the four-execution threshold. | Strict checks and aggregate imports passed. Axiom audit covered 325 declarations in 10 new modules, 39 named checks. |
| Twenty-fourth · `88e36485` | Recorded mean, prior-contact counts and simulation including the count. | Strict checks and aggregate imports passed. The audit covered 225 declarations in 8 modules, 30 named checks. Hash inventory covers 373 modules and 2,320 checked names. Traced 16 endpoints. |
| Twenty-fifth · `990ef35e` | Exact public sampling, two real counted views and all cutoffs. | Strict checks and aggregate imports passed. The audit covered 423 declarations in 15 modules, 94 named checks. |
| Twenty-sixth · `b51f3388` | Exact one-cell tail, return-flag interpretation and fresh word law. | 297 declarations in 10 modules with 44 named checks passed. Cumulative hash inventory covers 398 modules and 2,458 checked names. Traced 17 endpoints. |
| Twenty-seventh · `962ef8cc` | Joint framed-return test and two genuine same-value requests. | Strict checks and aggregate imports passed. The audit covered 291 declarations in 12 modules, 60 named checks. |
| Twenty-eighth · `d286cd9b` | Two calls, actual replay and equality of issuer observations. | Strict checks and aggregate imports passed. Axiom audit covered 214 declarations in 12 new modules, 53 named checks. The accumulated receipts match 422 modules and 2,571 named checks. Dependency traces cover 17 additional endpoints. |
| Twenty-ninth · `c06dc7ab` | Exact signed credential, selected row, duplicate test and issuer view including the private recovery test bit. | Strict checks and aggregate imports passed. Axiom audit covered 148 declarations in 11 modules, 36 named checks. Fourteen dependency walks passed. Cumulative receipts match 433 modules, 10,611 declarations including 6,349 internal, and 2,607 named checks. |
| Thirtieth · `7301d452` | Any two admitted requests, one public presentation simulator and the same-holder test. | Strict checks and aggregate imports passed. Axiom audit covered 108 declarations in 9 modules with 35 named checks. Twelve dependency walks passed. Cumulative receipts match 442 modules, 10,719 declarations including 6,411 internal, and 2,642 named checks. |
| Thirty-first · `73084ed2` | Key-dependent signability, first-match support, issuer view and original-policy regression | Aggregate imports and delta audit passed for 93 declarations, 10 modules and 33 named checks. Five dependency walks. Cumulative 452 modules and 2,675 named checks. |
| Thirty-second · `c9e8a0b7` | Two real issuer views on any common fixed prior, including first-match bit and exact contact charge | Aggregate imports and delta audit passed for 300 declarations, 19 modules and 81 named checks. Eleven dependency walks. Cumulative 471 modules and 2,756 named checks. |
| Thirty-third · `41f85bda` | Exact second-call factor and a reachable DATE cell with positive contact and recovery | Aggregate imports and delta audit passed for 77 declarations, 6 modules and 13 named checks. Six dependency walks. Cumulative 477 modules and 2,769 named checks. |
| Thirty-fourth · `a45e06cc` | Public simulation after two requests with prior replies, first-match bit, run count and separate timeout | Aggregate imports and delta audit passed for 140 declarations, 11 modules and 59 named checks. Eighteen dependency walks. Cumulative 488 modules and 2,828 named checks. |

## Parallel work at the end of the single-attribute baseline

| Lane | Latest verified result |
| --- | --- |
| A | Exact distance preservation, covered bounds and first-match interpretation |
| B | Exact contact price for the suppressing simulator |
| C | Joint count and bit with refusal, guard and timeout distinguished |
| D | Public lookup-list law with repeated replies and unchanged error |

Lean 4.36.0. Validation reuses unchanged imports by digest. Each new module receives a strict check. Each integrated batch checks affected aggregate imports and transitive axiom dependencies of its declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The branch leaves ACL2 unchanged.
