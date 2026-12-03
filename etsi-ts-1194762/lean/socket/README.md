# lean/socket: the socket theorem for Annex A

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

**All 32 original top theorems are proved.** At `e149ae5`, a fresh run of
`scripts/check-socket.sh` rebuilt all 168 modules and exited 0. The axiom audit checked
1,911 declarations using only `propext`, `Classical.choice` and `Quot.sound`.

| Part | Status |
|---|---|
| Pair slots (transcript pairs; pairs with derived challenges, in the model where one oracle answer carries the derived challenges, related to separate oracles by `derivedBridge`) | complete, sound, unforgeable, unlinkable, zero knowledge: proved |
| One-round trees, any supported arity | complete, sound (named extractor `treeAlg`), unforgeable, unlinkable, zero knowledge: proved |
| General multi-round trees | Completeness, output soundness, joint extraction, unforgeability, unlinkability and zero knowledge are proved under the socket hypotheses. |
| ACL2 premises (`../../acl2/a7/socket/`) | proved: the annex's binding rules give the socket's premises (SOCK-P), and EV-C for any plugins |

## One BBS credential with a date-range proof

The checked instance uses one committed hidden scalar, shared between BBS and
the date proof. Both holders use the same public request, disclosures and
credential metadata. The packed-date adapter derives the digit weights from
the requested inclusive bounds. It checks the prover's public minimum window
and reads the signed packed date from the designated hidden-message index.

| Property | Proved statement |
|---|---|
| Two-credential privacy | The two worlds have identical laws with uniform field coins, including rejection of an identity commitment. With independent 48-octet draws, the distinguishing advantage for at most `q_p` presentations is at most `2 q_p M / 2^128`. [Theorem](Socket/Proofs/Priv/BbsDatePackedProfile.lean) |
| Honest-issuer zero knowledge | A joint simulator uses the issuer exponent and public data. The bound includes the initial commitment rejection, the BBS randomizer rejection, the original scalar sampler and programming the two challenge inputs. [Theorem](Socket/Proofs/Priv/BbsDateOctetSampler.lean) |
| Honest completeness | Every successful presentation passes both typed verifiers using the same live oracle. From an initially empty oracle the probability of failure is at most `(u+9)/r + M/2^128`. This includes the wallet's four-attempt BBS limit and the subsequent verification calls. [Verifier](Socket/Proofs/Priv/BbsDateWordAcceptance.lean) · [Packed-date bound](Socket/Proofs/Priv/BbsDatePackedProfile.lean) |

Here `r` is the scalar-field order, `u+1` is the number of hidden messages
and `n+1` is the number of range-proof digits. The maximum number of
scalar draws is `M = 1 + 4(u+7) + (4n+3)`. Each draw applies big-endian
OS2IP to 48 independent uniform bytes and reduces modulo `r`.

The instance uses the sequential presentation procedure and typed,
domain-separated ideal challenge inputs. Its observer sees the public
commitment, both compact proofs or refusal, and can continue querying the
oracle. Publication of other metadata, timing, wire parsing, the concrete
hash functions and wallet RNG implementations have separate proof obligations.
The numeric date input begins after calendar decoding. The zero-knowledge
result assumes valid honest issuance and the key relation in the BBS model.

## Import paths

- `import Socket`: the definitions and the **statements** (`…Statement`, `Prop`s).
- `import Socket.Proofs.All` imports the proofs of the original socket statements.
- `import Socket.FirstAccepting` adds the first-accepting pair extractor and its proofs.
  The axiom audit imports both proof roots. The top theorems appear in `scripts/tops-socket.txt`.

## Scope

These are **conditional results in the classical random-oracle model**. Each plugin's
completeness, soundness and privacy are hypotheses in the form of one of the socket's slots, and
assumptions a)–c) enter only as the success probabilities of named reductions. In particular:

- **Extraction.** The pair algorithm (`socketExtractor`, `Socket/Extractor.lean:96`) returns a
  common base run with compatible local transcript pairs. The one-round extractor (`treeAlg`,
  `Socket/TreeAlg.lean:109`) and general multi-round extractor (`treeExtractor`,
  `Socket/TreeExtractor.lean:127`) return witnesses for the same accepted base output. For the
  general extractor, success is at least ε − (q + M) Σₜ κₜ and expected complete prover runs
  are at most 1 + (q + M) Σₜ (K′ₜ − 1). Each plugin supplies a sound extractor and a defined
  failure event. For one BBS proof and its date-range proofs, the [AGM result](../agm/README.md)
  gives a lower bound on the probability of extracting all transcript pairs in a single run,
  with issuance allowed throughout that run.
- **First-accepting pair extraction.** For a winning original presentation with probability
  ε_W, the extractor retains its first locally accepting alternative for each component and
  checks compatibility. It returns compatible pairs containing the original proofs with
  probability at least max(0, ε_W − d(q+m)ℓ/N). Its unconditional expected number of complete
  prover runs is at most 1 + d(q+m), including discarded attempts. Here q bounds prover
  queries, m counts verifier entries, d bounds the number of slots sharing an address, and
  ℓ bounds the number of incompatible answers among N answers, including the centre itself.
  Both bounds hold on every supported replay table as well as in the original prover
  experiment. [Formal statements](Socket/FirstAccepting/Frozen.lean) · [Proofs](Socket/FirstAccepting/Theorem.lean)
- **Presentation unforgeability** is proved for one fixed issuer environment and arity. The
  issuance phase ends before the verifier samples an independent request nonce. The reduction
  uses the log of successful issuances from that phase.
- **Privacy.** The games require admissibility of the two credentials, hiding or simulation of the
  public data, and the plugins' privacy hypotheses.
- **One credential per presentation** (one core). For `K` credentials the joint extraction is
  `socketExtractionStatement` at `d = K`, under `HashMult S K`: at most `K` proofs can share a
  hash input.
- **Run counts.** `expRuns` counts complete runs of the prover under the fixed-tape reset policy,
  failures included. It does not count sampling challenges from the finite challenge domain, the
  plugins' local extractors, searches by classical choice in the named reductions, or the issuer.
  A running-time or hardness corollary would need those costs too.
- **BBS plus date range** (`Socket/Instance.lean`) is a specialization of the abstract pair
  extraction: with slot 1 and `ℓ = 1` the socket extractor is Theorem A's star extractor
  (`annexExtractorEq`), and with `RangeStmtEntryInj` the loss is `(q+k+1)/N`. Claims about the
  concrete verifier and about hardness are reserved for instantiations that supply the missing
  premises.

## Annex statement ids

The annex (clause A.9) cites these ids. Statements are in `Socket/`, proofs in `Socket/Proofs/`.

| Annex id | Top theorem | Statement | Proof |
|---|---|---|---|
| SOCK-1 completeness | `s1` | `Statements/S1.lean:36` | `Proofs/S1.lean:97` |
| | `s1Tree` | `Statements/S1Tree.lean:55` | `Proofs/Tree/S1Tree.lean:63` |
| SOCK-2 joint extraction, pair slots | `socketExtraction` | `Statements/S2Pair.lean:85` | `Proofs/Extraction.lean:111` |
| | `s2Pair` | `Statements/S2Pair.lean:144` | `Proofs/S2.lean:26` |
| SOCK-2T one-round trees | `xtOneRound` | `Statements/TreeOneRound.lean:47` | `Proofs/Tree1/Theorem.lean:29` |
| | `treeAlgSound` | `Statements/TreeOneRound.lean:54` | `Proofs/Tree1/Theorem.lean:90` |
| | `s2TreeOneRound` | `Statements/TreeOneRound.lean:67` | `Proofs/Tree1/S2.lean:26` |
| SOCK-U unforgeability | `unforge` | `Statements/Unforge.lean:152` | `Proofs/Unforge/Theorem.lean:69` |
| SOCK-UT one-round trees | `unforgeTreeOneRound` | `Statements/TreeOneRound.lean:71` | `Proofs/UnforgeT/Theorem.lean:69` |
| SOCK-3 unlinkability | `s3` | `Statements/S3.lean:96` | `Proofs/S3/Theorem.lean:115` |
| | `s3Tree` | `Statements/S3Tree.lean:74` | `Proofs/S3/Theorem.lean:56` |
| | `privOfChallenge` | `Prover.lean:135` | `Proofs/Priv/Stat.lean:131` |
| | `privOfChallengeTree` | `Statements/S3Tree.lean:35` | `Proofs/Tree/StatTree.lean:109` |
| SOCK-4 simulation zero knowledge | `s3Prime` | `Statements/S3Prime.lean:107` | `Proofs/ZK/Theorem.lean:38` |
| | `s3PrimeTree` | `Statements/S3PrimeTree.lean:103` | `Proofs/ZKT/Theorem.lean:37` |
| SOCK-P premises (ACL2) | `sock-1-…` to `sock-5-…` | `../../acl2/a7/socket/premises.lisp` | same file |
| EV-C for any plugins (ACL2) | `sock-4-ev-c-generic` | `../../acl2/a7/socket/ev-c-generic.lisp:1173` | same file |

The following general multi-round results extend the one-round tree claims cited by the annex draft.

| Result | Top theorem | Statement | Proof |
|---|---|---|---|
| Joint extraction and meaning | `s2Tree` | `Statements/S2TreeJoint.lean:69` | `Proofs/TreeM/Joint.lean:20` |
| Extraction success and expected cost | `treeExtractionK'` | `Statements/TreeK.lean:84` | `Proofs/TreeM/Full.lean:34` |
| Soundness of every extractor output | `treeExtractorSound` | `Statements/TreeK.lean:91` | `Proofs/TreeM/Outputs.lean:110` |
| Unforgeability for issuance before the nonce | `unforgeTreeK'` | `Statements/TreeK.lean:107` | `Proofs/TreeM/Unforge.lean:23` |

The ACL2 books are checked by `../../check.sh` (every book certified from source and loaded in
one session). The other top theorems (`compatTableLemma`, `socketExtractorCost`,
`socketExtractorSound`, the `…Card` forms, `jointMeaning`, `jointTree`, `derivedBridge` and the
`annex…` instance theorems) support these; `scripts/tops-socket.txt` lists all 32.

## The contract (hypotheses on each plugin and on the core)

- **Meaning** (`Socket/Contract.lean`): the commitments of the plugin's view, an issuance
  predicate on the committed messages, the plugin's witness and relation over the openings, and
  its stated failure events.
- **Soundness, one of three slots:**
  - slot 1, transcript pair: two accepted transcripts with the same first message and compatible
    challenges give a witness;
  - slot 2, pair with derived challenges (`Socket/Slot/Derived.lean`): one hash query whose answer
    carries the derived sub-challenges; `derivedBridge` relates this to separate oracles;
  - slot 3, transcript tree (`Socket/Slot/Tree.lean:74`): each round a hash query on the transcript
    so far; special soundness on trees whose edges are labelled by challenges (leaves that share a
    path through round `r` share the round-`r` challenge; siblings are pairwise compatible).
- **Abort semantics, completeness, privacy** (`Socket/Prover.lean`, `Socket/RoundProver.lean`):
  a prover returns `none` after its own retries; completeness with a stated abort bound; privacy
  for each challenge (exact, or within `δ` with predictability `β`).
- **Binding:** the injective encoding of each challenge input (`Star.StarSetting.hashIn_inj`;
  for multi-round plugins, distinct rounds never share a hash input), and, for unforgeability,
  every statement of proof `i` binds at most `ν i` request nonces (`binds`, `NonceBound`). The annex supplies
  these up to a collision of SHA-256 or `hash_to_scalar`, which assumption c) excludes.

## Modelling choices

- Assumptions a)–c) as named reductions (`Socket/Games.lean`): a) the forgery game for the
  signature equation and the key-recovery game, b) a relation among the fixed generators, c) a
  collision of the message map. No statement assumes that an assumption holds; there is no q-SDH
  proof.
- Group level: `F` a field, `G` an `F`-module, the issuer key as a scalar; the pairing stays in the
  core's hypotheses.
- The superseded statements `treeExtractionStatement` and `unforgeTreeStatement`
  (`Statements/S2Tree.lean`, `Statements/UnforgeTree.lean`) stay in the source, marked
  superseded: their cost bound is mis-specified for trees with two or more rounds with `ell ≥ 2`.
  `treeExtractionStatementK'` and `unforgeTreeStatementK'` (`Statements/TreeK.lean`) replace them
  and name the extractor (`treeExtractor`, `Socket/TreeExtractor.lean:127`).

## Reuse

- `../star` and `../star-sharp` by import, unchanged (the star extractor, `StarSetting`, `posRun`,
  `expRuns`, `HashMult`, the annex instance).
- VCV-io `1527575` by import (`Rewinding.fixedTape`, `Rewinding.collectChildren`,
  `IdenSchemeWithAbort`, `measureETVDist`, `IsQueryBoundP`, `UniformAnswerMeasure`).
- `../agm` is not imported; its group-level BBS vocabulary is restated in `Socket/Group.lean`.

## Build and check

    CAP="<memory-cap wrapper> 14" FRESH=1 scripts/check-socket.sh

`.lake/packages` must hold the pinned packages, for example as a symlink to an existing checkout's
`.lake/packages`; `../star/.lake/build` and `../star-sharp/.lake/build` hold their outputs.
`GIT_ALLOW_PROTOCOL=file` keeps Lake offline. The gate checks headers and the 250-line cap, scans
for escape hatches, builds each module within 60 s and runs the axiom audit. It exits 0 when every top is proved, 3 when tops are pending, and
1 on any failure.
