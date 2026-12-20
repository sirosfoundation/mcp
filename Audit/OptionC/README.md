# Option C • Interleaved issuance and holder disclosure

20 December 2026 • Gates 1–2 • Local follow-up to the frozen paper evidence

> [Gate 3](GATE3.md) adds the BBS and typed keyed BBS# applications and checks reuse across all three cores.

**Result.** In the six-field PS example an observer can interleave its own issuance requests, enrollments, honest presentations, logical oracle reads and selective disclosures before the final verifier challenge. The approved rows for the final presentation consist of successful direct requests and credentials already disclosed to the observer. Seeing a presentation by itself adds no row. The theorem bounds the probability that the verifier accepts and the reader fails to recover evidence for an approved row on that same submission.

Start with [afterInterleaved](../../Lib/DeviceBinding/PSMultiClaims.lean#L51) in `DeviceBinding.HonestShows.Multi`. [afterInterleaved256](../../Lib/DeviceBinding/PSMultiFixedNonce.lean#L44) uses the existing 32-byte encoding. These live outside the frozen paper imports. The previous paper proof pin is `20fd94251ffa9ac9361bc273da7a7e28d602b9f1`. The Lean artifact used as the parent is `cc0139a134a6e5086a8ebe2322fa91afacd90d66`.

## What the experiment means

* One fixed installation and one sampled PS issuer. A bounded list of randomized actions can depend on the public key and on prior permitted observations. There are finitely many holder slots, one credential per slot. The [controller](../../Lib/Socket/Credential/MultiService.lean) enforces budgets on every path. An invalid initial enrollment consumes that slot. Direct issuance checks the admission policy. Honest enrollment additionally checks the [honest wallet conditions](../../Lib/DeviceBinding/PSDatePmOriginal.lean#L35).
* Enrollment stores the real credential. A first successful disclosure ends honest service for that slot and adds the actual stored row to the entitled list. Reading it again returns the saved credential. See [controller equations](../../Lib/Socket/Credential/MultiExercise.lean), [record matching](../../Lib/DeviceBinding/PSMultiProofRows.lean#L61) and [the successful ledger](../../Lib/DeviceBinding/PSMultiSeparation.lean#L50). The journal orders forwarded signing attempts and releases newest first, retaining duplicates. Policy rejections never reach the signer. The [recording schedule](../../Lib/DeviceBinding/PSMultiRecording.lean) also records attempted operations and observer replies in the controller state, including rejections, and projects that state before running the final prover.
* One initially empty tagged logical oracle persists throughout the run. The controller keeps the table private. It returns read answers and the [wallet notice](../../Lib/DeviceBinding/PSMultiPort.lean), including stops and verification decisions. The private show history carries each submitted nonce, starting table and available delivery with its tables. Unavailable requests count for the nonce test. The [real prefix](../../Lib/DeviceBinding/PSMultiLive.lean) uses fresh preparation randomness with the same stored credential. The profile discloses coordinate 0, reads DATE at 1 and takes polynomial coefficients in order [2, 1].
* The mixed service replaces the old phase one. Only the final prover of the preceding two-phase interface is used. It receives its state, a newly sampled nonce and ordinary logical read access. The prefix stays closed during final replay. [The actual unfiltered run](../../Lib/DeviceBinding/PSMultiOriginal.lean) has the original projection of the retained experiment. The extractor and scorer have different inputs from the observer.
* Recovery is for the same original, full authenticated vector, disclosure, commitments and predicate witnesses. A valid authentication for that vector may differ from the signing response. Matching a vector shared by different slots does not identify a person. Freshness excludes earlier attempted show nonces and earlier released packets, even with changed reply decorations. The [unfiltered corollary](../../Lib/DeviceBinding/PSMultiUnfiltered.lean#L49) also bounds acceptance with no entitled explanation without applying this test.

## Why the signing reduction works

[World.publicComparison](../../Lib/Socket/Credential/MultiRefusal.lean#L39) combines two comparisons. First apply a conditional bound on each live presentation, with credentials held fixed. This preserves the ability to reveal any of them later. Then integrate the hidden signatures out of the simulated service. At first disclosure the [public client](../../Lib/DeviceBinding/PSMultiPublic.lean) can make an ordinary signing request. The [projection](../../Lib/Socket/Credential/MultiClientLaw.lean) keeps the external signing log with the challenger. In general a mismatch on a first disclosure is charged against the refusal allowance.

For PS the second step is [exact](../../Lib/DeviceBinding/PSMultiDelay.lean#L43) since every admitted signing request succeeds. The first step still costs the relevant prior contact probability. The [fixed-signature comparison](../../Lib/DeviceBinding/PSMultiFixed.lean) uses the prior one-show argument for every supported signing draw. The [public inputs](../../Lib/DeviceBinding/PSMultiPublic.lean) supply the installed configuration, public key, public generator, context, digest and pseudonym functions. The client can calculate the disclosed field and pseudonym from the requested enrollment vector. It has no secret key, honest signature vault or scoring log as input.

## Quantitative claim

Let s bound direct issuance attempts, c first disclosures, u direct reads, k display attempts within the service budget and q final phase reads. Let r be the scalar order, N the sampled nonce domain and W the wide logical reply domain. Put T = u + 3k. For either recovery failure on an accepted original or fresh acceptance without an entitled explanation, the joint probability is at most

    3T / |N| + (q + 3) · ell / |W| + R_PS + C + L_open + L_DATE
    C ≤ (k · u + 3 · choose(k, 2)) / r

C is the [expected sum](../../Lib/DeviceBinding/PSMultiExposure.lean) of relevant occupied cells divided by r along real live attempts, before drawing fresh randomness. R_PS is the unlogged PS authentication event of the new [public reporter](../../Lib/DeviceBinding/PSMultiProvider.lean). It uses at most s + c signing calls. Expected final prover executions are at most q + 4 for recovery and pointwise for the reporter continuation. The [two actual local reports](../../Lib/DeviceBinding/PSMultiReports.lean) are distinct-message opening conflict and the DATE alternative. The pseudonym has no exception output. The theorem supplies no numerical bound for these three remaining probabilities. The shared slot constant `BbsDate.ell` is used in the replay estimate.

The proof needs the existing pairing and group interfaces, public installation and guards, generator surjectivity, injective nonce encoding and final query limit. It does not cover post-challenge signing or corruption, use of a leaked earlier wallet tape, arbitrary extensions to other cores, physical hash or wire behavior, or total polynomial running time.

## Evidence

| Gate | Additional library modules | Audit inputs | Named axiom queries |
| --- | ---: | ---: | ---: |
| 1 · Common service and pilot | 21 | 2 | 52 |
| 2 · General score projection and PS application | 32 | 4 | 69 |

The targeted run used Lean 4.36.0, warnings as errors, and disabled ordinary and relaxed auto-implicit binders. It verified the input hashes before reusing 1,879 existing compiled modules. The paper inventory and its original build targets remain unchanged. The new checks are separate. [Proof dependencies](CheckPSMultiDependencies.lean) require the same `DatePm.qualified` family, the PS credential argument, the mixed-service comparison and the original replay path. They exclude the older fixed-service conclusion and named BBS authentication results. [Client inputs](CheckPSMultiInterface.lean) checks the real program and public reporter separately. These dependency checks complement the source review.

The two `gate*/sources.sha256` files are relative to the repository root. The object manifests refer to the isolated worker overlay on 9950-proof. The six check files can be run with the pinned Lean environment after building the five roots `Socket.Credential.MultiExercise`, `DeviceBinding.PSMultiUnfiltered`, `DeviceBinding.PSMultiFixedNonce`, `DeviceBinding.PSMultiRecording` and `DeviceBinding.BbsShowResources` plus the original `BbsFamilyRecovery` and `PSFamilyRecovery` modules used by the exclusion checks.
