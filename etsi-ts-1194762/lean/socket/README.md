# lean/socket: the socket theorem for Annex A

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

Clause A.7.1.9 says that if every plugin is knowledge-sound and zero-knowledge for its relation
over the commitments and follows binding rules a)–e), the presentation "is intended to be sound and
zero-knowledge"; its Editor's Note calls this informal. This folder states, and will prove, a
machine-checked form of it: take the BBS proof with committed disclosures and plugins that follow
rules a)–e) and fit one of the socket's slots, **with their own completeness, soundness and privacy
as hypotheses**; then the presentation is complete, sound (knowledge-sound, hence unforgeable) and
unlinkable, also against a verifier that colludes with a malicious issuer. Plan: PLAN.md version 2
(kept with the work plan, outside this repository).

**Status: Phase 0 (statements only).** The definition and statement files type-check; no top
theorem is proved; `scripts/check-socket.sh` exits 3 (all tops pending).

## The contract (hypotheses on each plugin and on the core)

- **Meaning** (`Socket/Contract.lean`): the commitments of the plugin's view, an **issuance
  predicate** on the committed messages (what the issuer's attribute handler guarantees, for
  example device binding's limb bound), the plugin's witness and relation over the openings, and
  its stated failure events.
- **Soundness, one of three slots:**
  - slot 1, transcript pair: Theorem A's compact form, two answers compatible when their views
    differ (`slot1`);
  - slot 2, pair with derived challenges (`Socket/Slot/Derived.lean`): one hash query whose answer
    carries the root and the derived sub-challenges; compatible when the sub-challenges do not
    collide; `ell / |Chal|` is the stated collision probability. The bridge to separate oracles
    (SHA-256, SHAKE-256 as random oracles) costs `(q_H + n)(q_H + n + q_G)/|Root|`, with the
    derivation queries `q_G` bounded separately;
  - slot 3, transcript tree (`Socket/Slot/Tree.lean`): each round a hash query on the transcript so
    far; `(k₁,…,k_μ)`-special soundness on transcript trees.
- **Abort semantics, completeness, privacy** (`Socket/Prover.lean`): a prover returns `none` after
  its own retries; completeness with a stated abort bound for every oracle function; privacy for
  each challenge (exact, as RP-5, or within `δ`, with first-message predictability `β`), in
  VCV-io's identification-scheme-with-aborts form.
- **Binding:** the per-proof injective encoding of the challenge input (`Star.StarSetting.hashIn_inj`,
  each plugin brings it or `Tr` does) and, for unforgeability, the **nonce requirement**: every
  proof's challenge input determines the request nonce (`binds`, at most `ν_i` nonces per
  statement).

## The statements

| Statement | File | In plain words |
|---|---|---|
| `s1Statement` (S1) | `Statements/S1.lean` | an honest presentation of a valid credential is accepted with probability at least `1 − Σ δ_i`, for every oracle function |
| `compatTableStatement` (T′) | `Statements/S2Pair.lean` | the star table lemma with compatibility and position multiplicity `d`: loss `d·P·ℓ/N`, cost `1 + d·P·ℓ` |
| `socketExtractionStatement` (X′), `…Cost…` (C′), `…Sound…` (S′) | `Statements/S2Pair.lean` | the socket extractor gives a compatible pair for every proof, with loss `d(q+m)ℓ/N` and `1 + d(q+m)ℓ` expected runs, `d` the hash-input multiplicity of star-sharp; the forms at `d = m` are corollaries |
| `jointMeaningStatement` (J) | `Statements/S2Pair.lean` | compatible pairs, with the core's and the plugins' soundness and the wiring, give the BBS witness (a solution of the signature equation, `e = 0` allowed) and every plugin witness on the same openings, or an explicit failure event |
| `s2PairStatement` (S2) | `Statements/S2Pair.lean` | the joint extraction for the pair slots |
| `derivedBridgeStatement` | `Slot/Derived.lean` | slot 2: two oracles against one answer |
| `treeExtractionStatement` (XT) | `Statements/S2Tree.lean` | slot 3 (draft, M3): a black-box extractor gives pairs and transcript trees, loss `(q+M)Σκ_t` |
| `unforgeStatement` (U) | `Statements/Unforge.lean` | unforgeability, issuance before the request nonce, ending at assumptions a)–c) through named reductions |
| `s3Statement` (S3) | `Statements/S3.lean` | unlinkability against a malicious, colluding issuer, oracle form: `q_p·Σ b_i`, `0` for perfect proofs |
| `s3PrimeStatement` (S3′) | `Statements/S3Prime.lean` | simulation zero knowledge with an honest issuer and a programmed oracle |
| `privOfChallengeStatement` | `Prover.lean` | privacy for each challenge gives privacy for each oracle state |
| `annex…Statement` | `Instance.lean` | BBS plus date range: slot 1, `ℓ = 1`; the socket extractor is Theorem A's; with `RangeStmtEntryInj`, `d = 1` and the loss `(q+k+1)/N` |

## Modelling choices and assumptions

- **Assumptions a)–c) enter only as named reductions' success probabilities**
  (`Socket/Games.lean`): a) as the forgery game for the **signature equation** (`A ≠ 0`,
  `(x+e)·A = B(m)`, `e = 0` allowed; review round 2, B2) and the key-recovery game, both with a
  deterministic signing oracle; b) as a relation among the fixed generators; c) as a collision of
  the message map. No statement assumes that an assumption holds. There is no q-SDH proof.
- **Unforgeability game** (approved choice of game): issuance before the request nonce, in the
  random-oracle model; concurrent issuance only in the algebraic group model (`annexConcrete`,
  `lean/agm`).
- **One credential per presentation** (as JX and DR-TOP).
- **Slot 2 in one answer:** the derived sub-challenges are part of the one hash answer in the
  extraction statements; `derivedBridgeStatement` relates this to separate oracles.
- **Group level:** `F` a field, `G` an `F`-module, the issuer key as the scalar `x` (`W = x·BP2`,
  read through NP-9); the pairing stays in the core's hypotheses (CD-10).

## Reuse

- `../star-sharp` by import, unchanged: `HashMult`, `PosMult`, `hashMultCard`,
  `AnnexData.RangeStmtEntryInj` and the annex statements.
- `../star` by import, unchanged: `CompactFS`, `TranscriptPair`, `StarSetting`, `StarPairs`,
  `posRun`, `RunOut`, `accRun`, `starVerifyRun`, `starExtractor`, `LookupSpec`, `look`, `pool`,
  `untilFail`, `seqFin`, `expRuns`, the annex instance (`AnnexData`, `annexSetting`, `HashIn`).
- VCV-io `1527575` by import: `Rewinding.fixedTape`, `Rewinding.collectChildren`,
  `Rewinding.coins`, `Rewinding.counted`, `IdenSchemeWithAbort` (with `honestExecution`),
  `measureETVDist`, `IsQueryBoundP`, `UniformAnswerMeasure`.
- `lean/agm` is **not** imported (a lighter build); its group-level BBS vocabulary is restated in
  `Socket/Group.lean`: here the generators are global and the issuer key is a scalar, where agm's
  `Bbs.Stmt` carries the generators in the statement and checks the pairing; `IsGenRel` is a
  relation among the fixed generators, where agm's `IsRelation` is over the prover's received
  elements.

## Build and check

    CAP="<scratchpad>/capped 22" scripts/check-socket.sh    # FRESH=1 to rebuild Socket

`.lake/packages` is a symlink to an existing checkout's packages; `../star/.lake/build` and
`../star-sharp/.lake/build` hold their outputs. `GIT_ALLOW_PROTOCOL=file` keeps Lake offline. The gate checks headers and the
250-line cap, the escape-hatch scan, one build per module within 60 s, and the axiom audit; exit 0
all proved, 3 tops pending, 1 failure.
