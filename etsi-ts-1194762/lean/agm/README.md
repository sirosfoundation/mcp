# lean/agm: Theorem B, straight-line joint extraction in AGM+ROM

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

A Lean 4 development, on VCV-io's algebraic group model (`GroupModel.Interaction`), of
**Theorem B**: for `m` compact Fiat–Shamir proofs of one output whose verifiers are G1 group
equations (pairings against fixed G2 elements allowed), an algebraic prover with at most `q`
hash queries, accepted with probability `ε`, is turned by **one run** (no rewinding) into
witnesses for all `m` proofs, or an explicit relation among the G1 elements it received, except
with probability `(q·ℓ + m)/N` (`ℓ = 1` for every linear form). The relation gives a discrete
logarithm (affine rel-DL) or the issuer key.
The witnesses give Theorem A's `StarPairs`, so the annex corollaries of `../star`
(`annexEntryPairs`, `annexValidityPairs`) apply unchanged.

**Status: statements approved (Phase 0, revision 2); P1 proved.** Every statement is a
`…Statement : Prop` that type-checks. Proved so far: `linFormSound` (Lemma L1–L2 for every
linear form, P1); `theoremB`, `witnessPairs`, `theoremBPairs` (P2). `scripts/check-agm.sh` exits 3 (passes; top theorems pending). The plan,
the modelling choices and the assumptions are in `PLAN.md`.

## Layout

| Module | Contents |
| --- | --- |
| `Agm/Basis.lean` | explanations (`ExplainsAll`, VCV-io's validity), `evalV`, explicit relations (`IsRelation`) |
| `Agm/Interface.lean` | `AlgInst` (one proof type: C1 groups, witnesses, relation, `ℓ`, bad sets, extraction, second proofs; `Sound`), `AlgStarSetting` (Theorem A's `StarSetting` plus one instance per proof, C1, per-input bad sets) |
| `Agm/Linear.lean` | `LinForm`: Maurer's linear form with prover-chosen bases; the generic instance `toAlgInst` with `ℓ = 1` |
| `Agm/Game.lean` | requests, `AlgProver`, `Env`, the non-programmed random oracle with explanation records, `algRunSt`/`algRun` (one run), `AllWitnesses`, `HasRelation` |
| `Agm/Statements.lean` | Theorem B, Lemma L1–L2 for linear forms, the StarPairs corollary |
| `Agm/RelDL.lean` | `ExplEnv` (rows over BP1 and the challenge elements), `relFinder`, the affine rel-DL experiment and `affReduction`, R1 (relation → DL, reduction named) |
| `Agm/Bbs/Model.lean`, `Agm/Bbs/Lin.lean` | the BBS presentation (Annex A CoreProofVerify) at the group level, its linear form, Lemma L3 |
| `Agm/Range/Model.lean`, `Agm/Range/Lin.lean` | the range proof (A.7.3) at the group level, its linear form, Lemma L4 |
| `Agm/Link.lean` | Pedersen binding and the shared-commitment link |
| `Agm/Annex.lean` | the instances on Theorem A's `annexSetting`; Theorem B with A3b |
| `Agm/Bbs/Env.lean`, `Agm/Bbs/KeyRec.lean`, `Agm/Bbs/Reductions.lean` | the honest environment, the key-recovery experiment (annex assumption a)), R1 and R2 for the annex game |
| `Agm/Top.lean` | the annex composition: Theorem B, R1 and R2 in one bound |
| `Agm/Proofs/EvalV.lean` (P1.1) | `evalV` is linear (`evalVLin`), `evalV_congr`, `evaluate_toList`, `isRelation_toList` |
| `Agm/Proofs/LinearSound.lean` (P1.2) | `badBound`, `inSpan_of_two`, `extractSound`, `secondSound`, **`linFormSound`** (Lemma L1–L2) |
| `Agm/Proofs/GameInv.lean`, `Handler.lean`, `Simulate.lean` (P2.1–P2.3) | the prover phase: `Inv`, `StBad`, `handler_step`, `handler_bad`, `simulate_inv`, `simulate_bad` (`q·ℓ/N`) |
| `Agm/Proofs/Verify.lean` (P2.4) | the verifier's queries: `verifyAt_spec`, `loop_spec`, `loop_bad` (`m/N`) |
| `Agm/Proofs/RunSound.lean` (P2.5) | `VBad`, `accepts_proof`, `vBad_of_uncached`, `extract_ok`, `run_sound` |
| `Agm/Proofs/TheoremB.lean`, `Pairs.lean` (P2.6–P2.7) | `algRun_loss`, **`theoremB`**, **`witnessPairs`**, `algRun_acc`, **`theoremBPairs`** |
| `Agm/Proofs/InstCommon.lean` (P3.0) | list and `Finset` bookkeeping; `explainsAll_eval`, `explainsAll_zero` |
| `Agm/Proofs/RangeLin.lean`, `RangeRep.lean` (P3.1–P3.2) | the range linear form: `verifier`, `respond`, `rowAssemble`, `repSound`, `secondExists`, **`rangeLinForm`** |
| `Agm/Proofs/RangeMeaning.lean` (P3.3) | `rel_rows`, `bit_rel`, `bitRel_some`, `bases_sum`, `bitRel_none_spec`, **`rangeMeaning`** (Lemma L4) |
| `Agm/Proofs/BbsLin.lean`, `BbsIndex.lean`, `BbsRep.lean` (P3.4–P3.5) | the BBS linear form: row sums, `verifier`, `respond`, `rowAssemble`, `groups_getD`, `repSound`, `secondExists`, **`bbsLinForm`** |
| `Agm/Proofs/BbsMeaning.lean` (P3.6) | `rel_rows`, `bm_split`, `msgs_cidx`, `pair_x`, **`bbsMeaning`** (Lemma L3) |
| `Agm/Proofs/LinkProof.lean` (P3.7) | **`pedersenBinding`**, **`link`** |
| `Agm/Proofs/AnnexProof.lean` (P4) | **`annexBadBound`**, `annexInst_sound`, **`annexTheoremB`**, **`annexAgm`**, `annexAgm_ell`, `Bbs.instSound`, `Range.instSound` |
| `Agm/Proofs/EnvFaithful.lean` (P5.1) | `rowEvalLin`, `rowEval_unitRow`, `issuerB_map`, `honestEnv_step_rows`, **`honestEnvFaithful`** |
| `Agm/Proofs/AffDL.lean` (P5.2, adapted from VCV-io, see NOTICE) | `aff_programmed_eq`, `affExperiment_le` (Jaeger–Tessaro Lemma 3, affine form) |
| `Agm/Proofs/Track.lean` (P5.3) | `TrackInv`, `handler_track`, `simulate_track`, `loop_keep`, `track_algRunSt` |
| `Agm/Proofs/RelDLProof.lean` (P5.4) | `rowEval_translate`, `relOf_isRelation`, **`relDL`**, **`annexRelDL`** |
| `Agm/Proofs/Nest.lean`, `R2Lift.lean`, `R2Step.lean` (P5.5–P5.7) | nested simulation (`simulateQ_nest`), the loop under the signing oracle (`loop_sim`, `loop_mapEnv`), `algRunSt_couple`, `algRunSt_map` |
| `Agm/Proofs/R2Annex.lean` (P5.8) | transparent copies `envH`, `envS` (`track_eq`, `sign_eq`), `toRState`, `issuerB_gen`, `env_couple`, `annex_couple` |
| `Agm/Proofs/R2Poly.lean` (P5.9) | `keyPoly_cons`, `keyPoly_eval`, `keyPoly_zero`, `mem_roots_keyPoly` |
| `Agm/Proofs/R2Inv.lean`, `R2Psum.lean`, `R2Coord.lean` (P5.10–P5.12) | the honest run's structure (`HInv`, `algRunSt_inv`), positional sums, `issuerB` coefficients, `keyrec_alg` |
| `Agm/Proofs/R2Slot.lean`, `R2Coll.lean` (P5.13–P5.14) | the hash-to-curve budget (`algRunSt_slot`), colliding `e` (`algRunSt_coll`, `q_s²/N`) |
| `Agm/Proofs/BindBound.lean`, `R2Proof.lean` (P5.15–P5.16) | integration over a draw; `keyRec_point`, **`annexKeyRec`** (R2) |
| `scripts/check-agm.sh`, `scripts/AxiomAuditAgm.lean`, `scripts/tops-agm.txt` | the gate, the axiom audit, the top theorems |

## Pins and build

`../star` is required by path; the pins are its own (Lean 4.36, VCV-io `main` at `1527575`), and
`lake-manifest.json` lists the same package revisions. `.lake/packages` is a local symlink to the
already-fetched packages folder that `../star` uses; the gate exports `GIT_ALLOW_PROTOCOL=file`,
so Lake cannot fetch. Run `CAP="<memory cap wrapper>" scripts/check-agm.sh`.
