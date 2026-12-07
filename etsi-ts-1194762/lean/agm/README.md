# lean/agm: Theorem B, straight-line joint extraction in AGM+ROM

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

This is a Lean 4 development of **Theorem B**, on VCV-io's algebraic group model
(`GroupModel.Interaction`) with a random oracle. It concerns `m` compact Fiat–Shamir proofs of
one output whose verifiers are G1 group equations (pairings against fixed G2 elements allowed).
An algebraic prover with at most `q` hash queries is turned, by **one run** (no rewinding), into
witnesses for all `m` proofs or into an explicit relation among the G1 elements it received. The
relation gives a discrete logarithm (R1) or the issuer key (R2). The witnesses give Theorem A's
`StarPairs`, so the annex corollaries of `../star` (`annexEntryPairs`, `annexValidityPairs`) apply
unchanged.

In plain words:

- **Generic.** One run loses at most `(q·ℓ_max + m)/N`, and `ℓ_max = 1` for every linear form.
  Apart from that loss, the accepted output comes with witnesses for all `m` proofs or with an
  explicit relation.
- **Annex.** One BBS proof and `k` range proofs. The loss is `(q + k + 1)/N`, and the accepted
  output comes with the BBS transcript pair and every range transcript pair (A3b for every entry,
  with the shared BBS pair), or with an explicit relation.
- **R1.** A relation whose translation over the base point and the uniform challenge elements is
  nonzero gives a discrete logarithm, with loss `1/N`.
- **R2.** A relation whose translation vanishes, or `x = −e` from the BBS witness, gives the
  issuer key, with loss `q_s²/N`.
- **End to end** (`annexConcrete`): acceptance minus `(q + k + 2 + q_s²)/N`, minus the DL
  advantage of R1's named reduction, minus the key-recovery advantage of R2's named reduction,
  is at most the probability of an accepted output with `ok`, the BBS pair and A3b for every
  entry.

**Status: proved (P0–P6).** Every top theorem is proved, and `scripts/check-agm.sh` exits 0:
- no `sorry` and no `axiom`;
- the only axioms used are `propext`, `Classical.choice` and `Quot.sound`;
- 53 modules, each built in under 4 s (60 s is the limit).

The definition and statement files were approved at revision 2 (`1c5e33e`) and revised once,
for R2, at revision 3 (`5f1d875`). The original P0–P6 definitions are frozen at revision 3 (`5f1d875`). Every file of `../star` is byte-identical to
`a42cb58`.

## What it proves

The notation:
- `N = |F|`, the size of the challenge space (the scalar field);
- `q` bounds the prover's hash requests and `m` is the number of proofs;
- `ℓ_max = A.ell` bounds the bad challenges per hash input;
- `ε = Pr[acc]` is the probability that the run is accepted;
- probabilities are in `ℝ≥0∞`, where subtraction truncates at 0.

**Theorem B, generic** (`Agm/Statements.lean`), for any `AlgStarSetting A`: Theorem A's
`StarSetting`, unchanged, with one algebraic extraction instance per proof.
- `theoremB`: for every environment, every algebraic prover with at most `q` hash requests and
  every list of honest generators, if every instance is `Sound` and the setting's bad sets have
  at most `ℓ_max` elements, then
  `ε − (q·ℓ_max + m)/N ≤ Pr[accepted ∧ (witnesses for all m proofs ∨ an explicit relation)]`,
  from one run (`algRun`).
- `witnessPairs`, `theoremBPairs`: witnesses give `StarPairs` through second transcripts
  `z + (c′ − c)·w`; Theorem B with the conclusion `ok ∧ (StarPairs ∨ relation)`.
- `linFormSound` (Lemma L1–L2): every linear form (Maurer's form, with prover-chosen bases) whose
  verifier, responses, rows, explanation vectors and second challenges behave is a sound
  instance with `ℓ = 1`. Stacking all rows of a proof into one linear system leaves at most one
  bad challenge per query.

**The instances** (`Agm/Bbs/Lin.lean`, `Agm/Range/Lin.lean`, `Agm/Link.lean`):
- `bbsLinForm`, `rangeLinForm`: the BBS presentation proof (Annex A CoreProofVerify, with
  committed disclosures) and the range proof (A.7.3) are linear forms (`N ≥ 2^66` for BBS).
- `bbsMeaning` (Lemma L3): with `W = x·BP2` and a nondegenerate pairing, a BBS witness opens every
  commitment to the signed message at its index, and gives (i) a BBS signature
  `A = (r3/r1)·Ā ≠ 0` with `(x + e)·A = B(m)`, or (ii) `x = −e`, or (iii) `B(m) = 0`.
- `rangeMeaning` (Lemma L4): a range witness has every digit a bit, `v ≤ hi − lo` (no wraparound)
  and `D = Y_0·(lo + v) + Y_1·s′`, or gives the explicit nonzero relation `bitRel` between `Y_0`
  and `Y_1`.
- `pedersenBinding`, `link`: the signed `m_j` committed in `C_b` is `lo + v` with
  `v ≤ hi − lo`, or `linkRel` is an explicit nonzero relation between `Y_0` and `Y_1` (DR-TOP (B)
  in straight-line form).

**The annex instance** (`Agm/Annex.lean`), on Theorem A's `annexSetting` (one BBS proof, `k`
range proofs, tagged hash inputs):
- `annexBadBound`: one bad set per tagged hash input, `ℓ_max = max ℓ_B ℓ_R`.
- `annexTheoremB`, `annexAgm`: `ε − (q·ℓ_max + k + 1)/N ≤ Pr[accepted ∧ ok ∧ (the BBS pair ∧ A3b
  for every entry, with the shared BBS pair ∨ an explicit relation)]`, for any instances and for
  the BBS and range instances of this folder (`ℓ_max = 1`, so the loss is `(q + k + 1)/N`).

**The two reductions** (`Agm/RelDL.lean`, `Agm/Bbs/Reductions.lean`), with the reductions named
in the statements:
- `relDL`, `annexRelDL` (R1): `Pr[a relation whose translation is nonzero] ≤
  Pr[DL experiment of affReduction (relFinder …)] + 1/N`. `affReduction` is the affine form of
  Jaeger and Tessaro's Lemma 3 (the base point in the basis). Its hypothesis
  `honestEnvFaithful` (the honest environment's rows are right) is proved.
- `annexKeyRec` (R2): `Pr[a relation whose translation vanishes ∨ bbsE = −x] ≤
  Pr[key-recovery experiment of annexKeyRecReduction …] + q_s²/N`, given `g ≠ 0`, `BP2 ≠ 0`,
  well-formed issuer parameters and the issuance and hash-to-curve budgets.

**The composition** (`Agm/Top.lean`):
- `annexConcrete`: for the annex game with a uniform issuer key `x`, the prover on input `W =
  x·BP2`, the base point `g` first among its received elements and uniform challenge elements:
  `Pr[acc] − (q + k + 1 + 1 + q_s²)/N − Adv_DL(R1) − Adv_keyrec(R2) ≤
  Pr[acc ∧ ok ∧ the BBS pair ∧ A3b for every entry]`, given `g ≠ 0`, `BP2 ≠ 0`, well-formed
  issuer parameters, `N ≥ 2^66`, and the hash, issuance and hash-to-curve bounds.

## Full issuance history

`annexIssuanceGame` runs the same prover, verifier and honest environment and records the
message vector and actual reply to every issuance request throughout the run.
`signedVectors` retains every successful vector in chronological order, including cached
successes, and omits failed replies. The list records requests even when their cached reply
adds no element to the algebraic basis.

`signedVectors_recordIssue` proves the per-request update, and
`annexIssuanceGame_signedVectors` proves exact membership on the support of the complete game.
`loggedAnnexRun_erase` proves equality with the original `relRun` after projection.
This game retains the original issuer's list interface. Its full history is available independently
of any fixed schema or freshness predicate.

## Presentation unforgeability with issuance throughout

`annexPresentationUnforgeability` covers one issuer/schema with any chosen width `L`, one
BBS proof and `k` linked range proofs. Here `L` is the number of signed BBS message scalars
in the schema (A.7.1.4). One attribute can occupy several scalar positions. The original
algebraic prover can query issuance throughout its run. A winning presentation passes the
annex verifier, uses the issuer's actual generators and domain, wires each range proof to a
committed BBS position, and has no successful issuance vector compatible with all the scalar
disclosures and wired range claims, with openings of the range commitments.

The game's ingress guards the chosen width and records a failed reply for a rejected request.
The theorem uses the fixed-width interface: `admitsArity` requires each issuance request to
have the chosen width. `algRunSt_rejectWrongArity_eq` proves that this interface embeds into
the original logged game with the same prover, issuer replies, and extraction.
`presentationSignature_bound` couples it to an independent chosen-message challenger with
the same admitted signer. For each distinct requested vector the signer samples `e` uniformly
and caches it, modelling the signing random oracle keyed by the issuer. Cached successes stay
in the full log for every request. Cached failures (`x + e = 0`) contribute no successful vector.
A reduction can reuse an already received signature; the machine-checked cache correspondence
preserves the set of successfully signed vectors.

With `N = |F|`, hash budget `q` and issuance-attempt budget `q_s`, the result is

```text
Pr[win] ≤ Adv_signature + Adv_basis-DL + Adv_key-recovery + Adv_meaning-DL
          + (q + k + 3 + q_s²) / N
```

- `presentationSignatureReduction` forwards issuance and emits the BBS witness's signature
  candidate. The fixed-width challenger checks a nonidentity signature point, the original
  signature equation, and freshness among its successful signing replies.
- The original `affReduction (relFinder …)` handles a nonzero translation of an extracted
  basis relation. `annexKeyRecReduction` handles a zero translation or a key candidate from
  the BBS witness.
- `affReduction (presentationMeaningRelFinder …)` handles a zero BBS message commitment
  or a conflicting range opening. Its coefficient vectors use the issuer commitment's `P1`
  position or the two distinct Pedersen generator positions.
- Both DL reductions use the original affine programming of the `n0 + nh` independent
  challenge elements as `a_i·g + b_i·Z` for uniform independent masks. The base point
  remains the unprogrammed first basis element. The first `n0` challenge elements supply
  the fixed-position issuer generators, and the next `nh` supply hash-to-curve answers.
  Each reduction loses at most `1/N`. The joint extractor contributes `(q + k + 1)/N`
  and signing-scalar collisions contribute at most `q_s²/N`.

The group-level hypotheses are AGM explanations in G1, including G1 elements in challenge
inputs, uniform lazy scalar challenges, the original honest issuer, distinct initial Pedersen
slots, well-formed issuer positions, the stated hash/issuance/hash-to-curve query bounds, and
`N ≥ 2^66`. The core uses the public key in G2 with a nonzero `BP2` and a bilinear pairing
nondegenerate at `BP2`. The byte-level context and policy checks enter through the existing
statement projections and `ok`, and this theorem's message compatibility is at the scalar
layer.

## Modelling choices and assumptions

The approved text, with its precedents and sources, is `PLAN.md` §4. In summary:

**Modelling choices**
- **M1. The explained (algebraic) adversary over G1.** Every G1 element the prover sends,
  including those in hash inputs, carries coefficients over the G1 elements it has received
  (VCV-io's certified `Adversary`). This is the AGM of Fuchsbauer, Kiltz and Loss, with
  Fuchsbauer, Plouviez and Seurin's rule for group elements in random-oracle inputs. Efficiency is
  not formalized.
- **M2. Type 3, no ψ.** G2 and GT values are plain data: the prover gets `W = x·BP2` as plain
  input, explanations never use G2 elements, and the pairing appears only in the verifier's
  checks. BLS12-381 has no efficient homomorphism from G2 to G1.
- **M3. BP1 and hash-to-curve outputs are in the basis.** The received elements start with the
  base point BP1, then the `n0` honest generators (uniform challenge elements). The generators'
  hash-to-curve labels are registered; a new label gets the next fresh uniform element and a
  repeated label returns its first position.
- **M4. Issued `A_j` are in the basis, with an honest issuer.** For a requested scalar vector the
  issuer returns `A = (x + e)⁻¹·B(m)` with `e` uniform per distinct vector; a repeated vector
  returns the same `e`; `x + e = 0` gives `none`. Unlike CoreSign, any scalar vector is signed,
  `x` and `e` range over all of `F`, and `B(m) = 0` is signed too; all harmless (negligible, or in
  R1's bucket).
- **M5. A non-programmed ROM.** Challenges are sampled lazily and uniformly; explanations are
  recorded at the first well-formed query. The oracle is keyed by the hash input together with its
  group arguments: our modelling rule (C3), harmless, and the real oracle for well-formed
  requests. No programming is needed, since there are no simulated proofs.
- **M6. Group-level verifier models.** `Bbs.fs` is CoreProofVerify after parsing, `Range.fs` is
  range_proof_verify with the instance's bounds. Octet encodings, challenge inputs and context
  binding stay in the ACL2 model (CD-5, CD-6, CD-7, NP-4, RP-7) and enter only as C2. Omitted
  statement-level BBS checks: `valid_generators`, the validity of `W`, the disclosed-index
  bookkeeping, and `domain` as a hash (a free scalar here). The Lean–ACL2 link is by matching
  statements.
- **M7. The statements' generators are the verifier's own** (derived from `api_id`). This is not
  a Lean hypothesis: no statement ties `ao.stmtB`'s generators and `domain` to the game's. `A3b`
  does not need the tie; the DR-TOP reading does, so it is a matching obligation.

**The conditions C1–C5**
- **C1. Strong Fiat–Shamir:** every G1 element of the statement and of the first message is in
  the hash input (`groups`, `groupsOf_hashIn`; BBS `c_arr` and `ctx`, A.5.7.5; `range_challenge`,
  A.7.3.5).
- **C2. Injective hash inputs** (Theorem A's `hashIn_inj`: CD-6, RP-7 (a)). Collision resistance
  is used through C2 and discharged in ACL2. Per-input bad sets use the tags (domain separation,
  MM-4).
- **C3. AGM over G1, including the points inside octet hash inputs:** our modelling rule.
- **C4. Honest issuer** (M4). R1's reduction plays the issuer with the key; R2's uses the
  signing oracle.
- **C5. Uniform challenges on the scalar field** (M5): `hash_to_scalar` is a random oracle onto
  `F`.

**Statement-level hypotheses**
- Field size: `2^66 ≤ |F|` (BBS second challenges, the composition), `2^7 ≤ |F|` (range); they
  follow from b)'s prime order `r ≈ 2^255`.
- `ip.WF n0`: `P1`, `Q_1` and the `H_j` at distinct positions among the generators (b), NP-6). R2
  needs it.
- Budgets: the hash bound `q`; the hash-to-curve budget `nh` (beyond it the model answers 0,
  which R2 excludes); the issuance bound `q_s`, with the birthday term `q_s²/N`.
- The link's ties `D = C_b`, the same `Y_0`, `Y_1` (DR-TOP's tie, EV-3′).
- The prover's plain data carries no G1 elements (VCV-io's caveat); `honestEnv` complies, and the
  AGM reading (NEW-1) assumes it of the input `Inp`.
- Efficiency is not formalized: the reductions use `Classical.choose`, running times are paper
  arguments (R2 adds `O(q_s)` group and `O(q_s²)` field operations).

**Annex assumptions (A.9.3)**
- **a)** "BBS signatures cannot be forged and the secret key cannot be recovered": only the key
  half is used, as `keyRecExperiment` (R2's right-hand side, the composition's `Adv_keyrec`). The
  forgery half enters downstream, in ACL2 (DR-TOP).
- **b)** "discrete logarithms are hard … no relation among the generators … can be found": the DL
  clause is `dlogExperiment` with the base point BP1 (R1, the composition's `Adv_DL`); for uniform
  generators the relation clause follows from it (affine JT20 Lemma 3). Prime order: `F` is a
  field and G1 an `F`-module. Bilinear: the type of `pair`. Nondegenerate: L3's hypothesis. G2
  cyclic: `W = x·BP2`. `g ≠ 0`, `BP2 ≠ 0`: R1, R2, the composition.
- **c)** "hash_to_scalar, hash_to_curve_g1 and expand_message behave as random oracles": the
  challenge oracle (`handler`, `verifyAt`), hash-to-curve (M3) and the derivation of `e` (M4).
  c)'s Fiat–Shamir clause is not used (Theorem B replaces it). Collision resistance: through C2,
  in ACL2.
- **d)** "the issuer is honest": M4 and C4.

**New assumptions (flagged, approved)**
- **NEW-1. The algebraic group model itself** (M1, C3); A.9.3 has no counterpart and Theorem A
  does not need it. Oblivious sampling is readmitted through an oracle whose outputs join the
  received elements (our hash-to-curve). Excluded: G1 points obtained other than through a
  modelled oracle, and unexplained points inside hash inputs. Caveats: the AGM's instantiability
  is open; knowledge-of-exponent holds by definition; producing explanations has a cost; games
  must not hide G1 elements in plain data.
- **NEW-2. Reading of a)'s key half.** The key-recovery adversary gets the base point, uniform
  multiples of it, `W` and a chosen-message signing oracle; A.9.3 a) does not state its
  resources. This is a weaker goal than SUF-CMA, and key recovery needs no AGM (a `q_s`-DL
  simulation).
- **Revision 3 (R2).** `keyRecExperiment` hands the adversary `n0 + nh` uniform multiples of the
  base point: the first `n0` are the generators, from which the signing oracle is built, and the
  reduction reads its hash-to-curve answers from the further `nh` by slot, as `honestEnv` does.
  The further `nh` are independent of the key and of the signing oracle, so an adversary given
  only the `n0` generators samples its own multiples and runs the `n0 + nh` version unchanged:
  the two experiments are equivalent with no loss. `HState` carries a ghost record of the issued
  `(position, e)`, which no reply reads.
- **NEW-3. Type 3** (M2) is a property of BLS12-381 that A.9.3 b) does not state.

## How

1. **Linear forms (P1).** If the target `X̂` is outside the span of the explained columns, at most
   one challenge puts `T̂ + c·X̂` in it (`inSpan_of_two`). Otherwise a solution of `M̂ w = X̂` is a
   witness, or the nonzero residual of the representation-level verifier equation is a relation
   (`extractSound`).
2. **One run (P2).** The handler keeps an invariant over the certified run (explanations valid at
   the query, the first entry kept). Each hash request is bad with probability at most `ℓ/N`
   (`simulate_bad`), and the verifier's fresh queries add `m/N` (`loop_bad`). Outside both events
   every accepted proof yields its witness or a relation (`run_sound`).
3. **The instances (P3).** Index bookkeeping for the row sums, the explanation vectors and the
   second challenge (BBS: `c′` avoids `c`, `0` and one root per response). L3 from the pairing
   check, L4 from the bit rows and `range_bases` summing to `hi − lo`.
4. **The annex (P4).** By cases on the tagged inputs, with Theorem A's `annexStarPairs_iff` and
   `annexEntryPairs`.
5. **R1 (P5).** The tracked rows describe the received elements through a whole run, so a
   relation with a nonzero translation is an affine relation over `(g, t)`; the affine
   Jaeger–Tessaro argument (adapted from VCV-io's `experiment_le`) gives DL plus `1/N`.
6. **R2 (P5).** The signing oracle's simulation moves inside the reduction's run
   (`simulateQ_nest`); transparent copies of the two environments and VCV-io's state projection
   couple the honest run with the reduction's run (`annex_couple`). On the honest run's support,
   with distinct issued `e`, a relation whose translation vanishes puts the key among the roots of
   `keyPoly` (`keyrec_alg`: the `P1` coordinate is `v_P1 + Σ v_Aj/(x + e_j)`, and `keyPoly` is
   nonzero unless all its coefficients vanish, which would make the relation zero); colliding `e`
   cost `q_s²/N`.
7. **The composition (P6).** Per key and challenge vector, acceptance is at most the good event,
   R1's and R2's events and Theorem B's loss (`run_point`); integrating over both draws and
   applying R1 and R2 gives the bound.

## Layout

| Module | Contents |
| --- | --- |
| `Agm/Basis.lean` | explanations (`ExplainsAll`), `evalV`, explicit relations (`IsRelation`) (frozen) |
| `Agm/Interface.lean` | `AlgInst`, `AlgStarSetting` (frozen) |
| `Agm/Linear.lean` | `LinForm`, the generic instance `toAlgInst` with `ℓ = 1` (frozen) |
| `Agm/Game.lean` | requests, `AlgProver`, `Env`, the non-programmed oracle, `algRunSt`/`algRun`, `AllWitnesses`, `HasRelation` (frozen) |
| `Agm/Statements.lean` | Theorem B, Lemma L1–L2, the StarPairs corollary (frozen) |
| `Agm/RelDL.lean` | `ExplEnv`, `relFinder`, the affine rel-DL experiment and `affReduction`, R1 (frozen) |
| `Agm/Bbs/Model.lean`, `Agm/Bbs/Lin.lean` | the BBS presentation at the group level, its linear form, Lemma L3 (frozen) |
| `Agm/Range/Model.lean`, `Agm/Range/Lin.lean` | the range proof at the group level, its linear form, Lemma L4 (frozen) |
| `Agm/Link.lean` | Pedersen binding and the shared-commitment link (frozen) |
| `Agm/Annex.lean` | the instances on Theorem A's `annexSetting` (frozen) |
| `Agm/Bbs/Env.lean`, `Agm/Bbs/KeyRec.lean`, `Agm/Bbs/Reductions.lean` | the honest environment, the key-recovery experiment, R1 and R2 for the annex game (frozen, revision 3) |
| `Agm/Top.lean` | the annex composition (frozen, revision 3) |
| `Agm/Proofs/EvalV.lean`, `LinearSound.lean` (P1) | `evalVLin`, `evaluate_toList`, `isRelation_toList`; `badBound`, `inSpan_of_two`, `extractSound`, `secondSound`, **`linFormSound`** |
| `Agm/Proofs/GameInv.lean`, `Handler.lean`, `Simulate.lean`, `Verify.lean`, `RunSound.lean` (P2) | `Inv`, `StBad`, `handler_step`, `handler_bad`, `simulate_inv`, `simulate_bad`, `loop_spec`, `loop_bad`, `extract_ok`, `run_sound` |
| `Agm/Proofs/TheoremB.lean`, `Pairs.lean` (P2) | `algRun_loss`, **`theoremB`**, **`witnessPairs`**, `algRun_acc`, **`theoremBPairs`** |
| `Agm/Proofs/InstCommon.lean` (P3) | list and `Finset` bookkeeping; `explainsAll_eval`, `explainsAll_zero` |
| `Agm/Proofs/RangeLin.lean`, `RangeRep.lean`, `RangeMeaning.lean` (P3) | the range linear form, **`rangeLinForm`**; `bit_rel`, `bases_sum`, **`rangeMeaning`** |
| `Agm/Proofs/BbsLin.lean`, `BbsIndex.lean`, `BbsRep.lean`, `BbsMeaning.lean` (P3) | the BBS linear form, **`bbsLinForm`**; `bm_split`, `pair_x`, **`bbsMeaning`** |
| `Agm/Proofs/LinkProof.lean` (P3) | **`pedersenBinding`**, **`link`** |
| `Agm/Proofs/AnnexProof.lean` (P4) | **`annexBadBound`**, `annexInst_sound`, **`annexTheoremB`**, **`annexAgm`**, `Bbs.instSound`, `Range.instSound` |
| `Agm/Proofs/EnvFaithful.lean` (P5) | `rowEvalLin`, `issuerB_map`, **`honestEnvFaithful`** |
| `Agm/Proofs/AffDL.lean` (P5, adapted from VCV-io, see NOTICE) | `aff_programmed_eq`, `affExperiment_le` |
| `Agm/Proofs/Track.lean`, `RelDLProof.lean` (P5) | `TrackInv`, `track_algRunSt`; `rowEval_translate`, `relOf_isRelation`, **`relDL`**, **`annexRelDL`** |
| `Agm/Proofs/Nest.lean`, `R2Lift.lean`, `R2Step.lean` (P5) | `simulateQ_nest`, `loop_sim`, `loop_mapEnv`, `algRunSt_couple`, `algRunSt_map` |
| `Agm/Proofs/R2Annex.lean` (P5) | `envH`, `envS`, `track_eq`, `sign_eq`, `toRState`, `env_couple`, `annex_couple` |
| `Agm/Proofs/R2Poly.lean`, `R2Inv.lean`, `R2Psum.lean`, `R2Coord.lean` (P5) | `keyPoly_eval`, `keyPoly_zero`; `HInv`, `algRunSt_inv`; positional sums, `issuerB` coefficients; `keyrec_alg` |
| `Agm/Proofs/R2Slot.lean`, `R2Coll.lean` (P5) | `algRunSt_slot`, `algRunSt_coll` |
| `Agm/Proofs/BindBound.lean`, `R2Proof.lean` (P5) | integration over a draw; `keyRec_point`, **`annexKeyRec`** |
| `Agm/Proofs/Concrete.lean` (P6) | `annex_good`, `run_point`, `prEvent_sample_congr`, **`annexConcrete`** |
| `scripts/check-agm.sh`, `scripts/AxiomAuditAgm.lean`, `scripts/tops-agm.txt` | the gate, the axiom audit, the top theorems |
| `PLAN.md`, `NOTICE` | plan, statements, modelling choices and assumptions, phase record; reuse of VCV-io |

## Decisions

- **A sibling Lake project.** It requires `../star` by path, so every file of `../star` stays
  byte-identical. The modules are `Agm.*`.
- **Size limits.** Each Lean file has at most 250 lines and elaborates in at most 60 s.
- **No escape hatches.** No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
  `extern`, `unsafe` or `opaque`.
- **Reuse.** VCV-io by import, except `Agm/Proofs/AffDL.lean`, adapted from
  `DiscreteLogRelation.experiment_le` with VCV-io's header kept (`NOTICE`).
- **Local only.** Commits are local and never pushed.

## Pins

The pins are those of `../star`, through the path dependency: Lean `v4.36.0`, VCV-io `main` at
`1527575657c5805f3cbe75c5ebd9e177825f90bb`. `lake-manifest.json` lists the same revisions as
`../star/lake-manifest.json`, plus `star` itself (by path). Do not run `lake update`.

## Build and check

    CAP="<scratchpad>/capped 12" scripts/check-agm.sh    # FRESH=1 to rebuild Agm

`.lake/packages` must hold the pinned packages, for example as a symlink to an existing checkout's
`.lake/packages`. `GIT_ALLOW_PROTOCOL=file` keeps Lake offline.

The gate checks:
- headers and the 250-line cap;
- the escape-hatch scan;
- one `lake build` per `Agm` module, each within 60 s, with `LEAN_NUM_THREADS=2`;
- the axiom audit over every `Agm.*` declaration, plus `#print axioms` of
  `scripts/tops-agm.txt`.

Exit 0: all proved. Exit 3: passed with tops pending. Exit 1: failure.

Result of one run at the final commit (the module timings vary slightly from run to run):

    == 0. headers and size (max 250 lines)
    == 1. scan
    == 2. per-module build (limit 60s, LEAN_NUM_THREADS=2)
       53 modules; slowest: 3.3 Agm.Proofs.BbsLin ok
    == 3. axiom audit
       axiom audit: 965 declarations, none depends on an axiom other than propext, Classical.choice, Quot.sound
    OK: Theorem B (agm) check

In `.build/axioms.log`, every top theorem of `scripts/tops-agm.txt` prints
`[propext, Classical.choice, Quot.sound]`, or a subset of it for a few intermediate lemmas.

`rawAnnexPresentationUnforgeability` lets an algebraic prover request typed credential vectors throughout the BBS-plus-date presentation. It records every issuer reply. If no single successfully issued raw vector explains all accepted disclosures and ranges, the scalar security bound applies with one additional event: the reduction finds an unequal issued and disclosed attribute at the same schema index with the same encoding. The public disclosure to scalar correspondence is explicit. The signer here is the cached-scalar AGM issuer.

`publicHashSigningTrial_keyRecovery` covers an adaptive client that can request signatures and query the public ideal scalar hash on arbitrary field lists. It bounds the shared-table experiment by the independent signing/public tables plus the success of an explicit reduction in the existing issuer-key recovery game. The reduction tests candidate scalars against the public key and forwards signing requests to its challenger.

`coreSignTypedTrial_keyRecovery` applies the signing-hash comparison to CoreSign at a fixed message count. It rejects a zero signing key, a length mismatch, a zero hash scalar, a zero denominator, and an identity signature numerator. The ideal hash accepts typed scalar lists and returns uniform field elements.

`keyedAnnexPresentationUnforgeability` proves the typed full-log presentation bound with an external signing oracle that reads its ideal scalar at the secret-prefixed signing fields. It charges an actual raw/disclosed encoding collision alongside the four published AGM reductions. The signature acceptance rule in this theorem is the cached AGM rule. The stronger rejection rules of CoreSign and the public signing-hash port have their own comparison in `coreSignTypedTrial_keyRecovery`.
