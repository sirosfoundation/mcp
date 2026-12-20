# Gate 3 • Interleaved issuance and selective disclosure across three cores

Companion to [the PS service and shared architecture](README.md).

**Result.** The same DATE and polynomial pseudonym argument supports three separate attribution bounds. A prior honest presentation alone gives the observer no right to use that credential. An entitled row comes from a successful direct issuance or the first successful release of an enrolled credential following a corruption request. The proof bounds the probability that a final presentation is accepted without such an explanation.

| Installation | Checked result | What must match |
| --- | --- | --- |
| PS, Gates 1–2 | [HonestShows.Multi.afterInterleaved256](../../Lib/DeviceBinding/PSMultiFixedNonce.lean#L44) and [the unfiltered bound](../../Lib/DeviceBinding/PSMultiUnfiltered.lean#L49) | One entitled record and its authenticated vector |
| BBS | [BbsShows.Mixed.afterInterleaved](../../Lib/DeviceBinding/BbsMixClaims.lean#L49) | One entitled record and its authenticated vector |
| Typed keyed BBS# extension | [SharpVec.WithPm.Mixed.afterInterleaved](../../Lib/DeviceBinding/SharpMixClaims.lean#L47) and [the six-field application](../../Lib/DeviceBinding/SharpMixSix.lean#L30) | Both the holder point corresponding to the recovered scalar and the full encoded vector in the same entitled row |

Each result keeps the law of the original submission. The reader must recover evidence for that submission, including the selected openings, disclosed value and predicate witnesses. A valid authentication for a matching vector can differ from the logged signature. Matching an identical vector in two PS or BBS records cannot identify the presenter. In the six-field overlap example the disclosure uses position 0, DATE uses 1 and the polynomial uses positions 2 then 1. Each core uses its own installed context and digest.

## Experiment

* A bounded observer interleaves direct signing requests, enrollment, honest displays, ordinary oracle reads and selective disclosures before one final verifier nonce. Each slot holds at most one credential. Failed reservations consume their slot. Earlier replies, failed attempts and verifier reads persist in the experiment. The logical table starts empty.
* The first successful disclosure gives the actual stored credential and ends honest service for that slot. Repeated disclosure reuses the saved result. For the [keyed enrollment](../../Lib/DeviceBinding/SharpMixEnrollment.lean) the service draws a fresh nonzero holder scalar. The point is public even on a failed new request. Disclosure of a live slot also releases the scalar. The public observer has no general access to the private store, journal or table.
* Issuance and disclosure close before the final challenge. The final prover has its state and ordinary read access on the inherited table. Only this last phase is replayed. Each bound covers the joint event of acceptance and recovery failure, acceptance without an entitled explanation, and the fresh subset of unsupported acceptance. These are unconditional probabilities. Freshness excludes nonces from all prior display attempts and previously released packets even if the answer decorations change. See [BBS](../../Lib/DeviceBinding/BbsMixLedger.lean#L50) and [BBS#](../../Lib/DeviceBinding/SharpMixTerms.lean#L47).

## Costs and residual assumptions

Let s, c, u and k bound direct signing attempts, first disclosures, direct reads and display attempts, respectively. Let q bound final prover reads, r be the scalar order, N the size of the verifier nonce domain and κ the ratio of `BbsDate.ell` to the size of `FieldWord`. For each row set T = u + g k. For each real live attempt, count earlier cells before the fresh draw. [PS](../../Lib/DeviceBinding/PSShowGate.lean#L68) counts the cells relevant to its request. [BBS](../../Lib/DeviceBinding/BbsMixLive.lean#L40) and [keyed BBS#](../../Lib/DeviceBinding/SharpMixService.lean#L32) count the entire occupied table. In each row C is the expectation of the sum of those counts divided by r. The common ceiling is (k u + g choose(k, 2)) / r.

| Core | g | Upper bound | Signing calls by the derived reporter | Expected final prover executions |
| --- | ---: | --- | ---: | ---: |
| PS | 3 | 3T/N + (q + 3)κ + R_PS + C + L | s + c | q + 4 |
| [BBS](../../Lib/DeviceBinding/BbsMixPrice.lean#L47) | 3 | 3T/N + (q + 3)κ + R_BBS + C + L + (3 + 2c)/r | s + c + 1 | q + 4 |
| [Typed keyed BBS#](../../Lib/DeviceBinding/SharpMixClaims.lean#L69) | 4 | T/N + (q + 8)κ + R_# + C + c/r | s + c | q + 9 |

The [controller](../../Lib/Socket/Credential/MultiService.lean#L83) spends one of the s direct attempts on each in-budget request. PS and BBS check admission before calling the signer. [Keyed BBS#](../../Lib/DeviceBinding/SharpMixPort.lean#L25) forwards the request to the [signer](../../Lib/DeviceBinding/SharpVecIssue.lean#L35). A policy rejection there costs one signing call and adds no successful row. The [reporter](../../Lib/DeviceBinding/SharpMixClient.lean#L24) accounts for that call within s + c.

The table gives upper limits for the derived clients and final replay. The real service also performs enrollment. These limits do not bound total running time.

* R denotes the probability of the corresponding provider event for the actual public reporter. Each provider has its own game and must justify its own bound. For PS and BBS, L adds the actual distinct-message opening conflict and DATE alternative in that installation. The pseudonym has no separate exception. For the keyed extension the [provider event](../../Lib/DeviceBinding/SharpPmRecovery.lean#L36) already scores the applicable alternatives. Its signing log projects to ordered holder-point and vector pairs. Freshness of a pair alone says nothing about freshness of a combined group point.
* The [BBS comparison](../../Lib/DeviceBinding/BbsMixSwitch.lean) makes one supplementary signing request before the service for the simulation sample. A successful response remains the oldest extra row in the provider log. The one-time 3/r allowance covers refusal and coincidence with this extra row. The remaining 2c/r covers delayed disclosure. For PS admitted signing succeeds. For keyed BBS# the disclosure allowance is c/r.
* The bounds require the respective setup, registration, admissibility, seed and group hypotheses, the nonce encoding conditions and the stated query limits. The BBS and keyed statements are pointwise at their configured keys. The [BBS](../../Lib/DeviceBinding/BbsMixExample.lean) and [keyed](../../Lib/DeviceBinding/SharpMixExample.lean) live examples establish feasible draws under their premises. The claims exclude exposure after the final challenge, release of past showing randomness, physical hash and wire behavior, and any unconditional provider security estimate.

## Verification record

[CheckThreeMix](CheckThreeMix.lean) traverses declaration types and bodies. All three applications depend on `DeviceBinding.DatePm.qualified`, `MultiUser.Port.World.publicComparison` and the common service reasoning. The audit checks each against named dependencies on the other cores’ authentication arguments. This establishes reuse of the predicate implication given compatible evidence. Each application still supplies its own replay and authentication proof.

[The BBS installation](../../Lib/DeviceBinding/BbsMixPublic.lean#L21) and [the keyed installation](../../Lib/DeviceBinding/SharpMixInstall.lean#L36) identify the public reporters with the programs scored in the games. [CheckMixReporters](CheckMixReporters.lean) and the [BBS](CheckBbsMixInterface.lean) and [keyed](CheckSharpMixInterface.lean) checks inspect their inputs and dependencies separately from real execution. The static checks supplement the type signatures. They do not prove information flow for deployed implementations.

| Stage | Library modules | Audit inputs | Named axiom checks |
| --- | ---: | ---: | ---: |
| 3a | 24 | 3 | 77 |
| 3b | 20 | 2 | 75 |
| 3c | 3 | 5 | 12 |
| Total | 47 | 10 | 164 |

The combined artifact includes these scripts in `lake exe audit`. See the [complete source hashes](../../Evidence/Source.sha256), [required and excluded dependencies](../../Evidence/Controls.tsv) and [named checks](../../Evidence/OptionC.tsv). The aggregate check visits internal declarations as well as the named theorems.
