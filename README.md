# jx-joint-extraction, branch `star`: the star extractor (B3)

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

A Lean 4 development, on VCV-io's rewinding framework, of the **star extractor**: a generic
theorem that extracts, for `m = 1 + k` compact Fiat–Shamir proofs carried by one prover output
(one BBS proof and `k` range proofs of one presentation), a transcript pair for every proof, with
expected-time rewinding. For `k = 2` (the validity period) one extraction gives both A3b
hypotheses of `dr-top-validity` (PT-7, `acl2/a7/date/top.lisp:1849`).

This branch has its own pin (Lean 4.36, VCV-io `main` at a fixed commit). **Jx**, the proved joint
extraction of two proofs on VCV-io `v4.31.0`, stays on branch `main` (commit `96fc847`, unchanged);
its sources (`Jx/`, `Jx.lean`, `check-jx.sh`, `scripts/AxiomAudit.lean`, `scripts/tops.txt`) are
deleted from this branch's tree, because Jx's fork modules use VCV-io APIs that `main` renamed.
The plain definitions B3 needs (`CompactFS`, the setting, the honest experiment) are copied into
namespace `Star`.

**Status: proved (Phases 0–5).** Every top theorem is proved: (F) `posRunFaithful`, (T)
`starTable`, the generic star extractor's (X) `starExtraction`, (C) `starExtractorCost` and (S)
`starExtractorSound`, and the annex instance `annexStarExtraction` with its corollaries.
`scripts/check-star.sh` exits 0 (no `sorry`, no `axiom`; axioms only `propext`,
`Classical.choice`, `Quot.sound`). The optional (Q) is deferred and (J) is skipped.

## What it proves

For a prover `P` with at most `q` random-oracle queries whose output is accepted with probability
`ε` (the honest experiment `starVerifyRun`), with `N = |Chal|` (`Star/Statements.lean`):

- (X) `ε − m(q+m)/N ≤ Pr[starExtractor returns (o, π₂) with ok o ∧ StarPairs S o π₂]`;
- (C) expected complete runs of `starExtractor` `≤ 1 + m(q+m)`;
- (S) every output of `starExtractor` has `ok o ∧ StarPairs S o π₂`;
- (F) the positional run on a uniform vector is accepted with probability `ε`;
- (T) the star lemma on a table: the oracle-free probability lemma behind (X) and (C).

## Layout

| Module | Contents |
| --- | --- |
| `Star/Setting.lean` (0.1) | `CompactFS`, `TranscriptPair` (copied from Jx), `StarSetting`, `hashOf`, `accepts`, `StarPairs` |
| `Star/Oracle.lean` (0.2) | `seqFin`, `ProverSpec`, `VSpec`, `liftProver`, `proveVerify`, `liveRun`, `starVerifyRun` (defines `ε`) |
| `Star/PosRun.lean` (0.3) | `RunOut`, `posAnswer`, `posImpl`, `posIdx`, `runOut`, `posRun`, `goodAt`, `accRun` |
| `Star/Table.lean` (0.4a) | the star algorithm written once: `LookupSpec`, `untilFail`, `pool`, `look`, `child`, `poolRound`, `roundAt`, `starCore`; `tableStar` |
| `Star/Extractor.lean` (0.4b) | `starAlg`, `starExtractor`, `expRuns` |
| `Star/Statements.lean` (0.5) | (T) `starTableStatement`, (F) `posRunFaithfulStatement`, (X) `starExtractionStatement`, (C) `starExtractorCostStatement`, (S) `starExtractorSoundStatement` |
| `Star/PosRun/Fused.lean` (2.1) | `FState`, `fusedImpl` (roImpl and positional answers as one handler), `posImpl_roImpl_bridge`, `run_posImpl_liveRun`, `posRun_eq` |
| `Star/PosRun/Inv.lean` (2.2) | `PosInv` (counter = log length; log position `k` cached with `posAnswer c k`; cached ⇒ logged), `fusedImpl_preservesInv`, `cached_persists`, `logPrefix_persists`, `verify_cached`, `proveVerify_facts` |
| `Star/PosRun/Bound.lean` (2.3) | `proveVerify_isQueryBoundP`, `liveRun_isQueryBoundP` (≤ q + m challenge queries), `fused_log_length_le`, `posIdx_eq_some`, `posIdx_of_mem`, `runOut_idx`, `accRun_eq_accepts` |
| `Star/PosRun/Uniform.lean` (2.4) | `posImpl_cons_run`, `posImpl_uniform` (positional answers from a uniform vector =ᵈ uniform answers), `uniformSample_evalDistEq_answerTape` |
| `Star/PosRun/Faithful.lean` (2.5) | **`posRunFaithful`** (F) |
| `Star/PosRun/Tape.lean` (2.6) | `tapeFusedImpl` (coins on the fixed tape), `tapeFused_compose`, step and invariant lemmas |
| `Star/PosRun/Prefix.lean` (2.7) | `lockstep`, `eagerTable_run_facts`, `eagerTable_hashOf_eq`, `eagerTable_stmt_firstMsg_eq` (Prefix, for Phase 4's soundness) |
| `Star/Table/Counted.lean` (3.1) | `keyChild`, `collectChildren_counted_table` (adapted from VCV-io, `NOTICE`) |
| `Star/Table/Round.lean` (3.2) | `witness`, `goodX`, `poolRound_counted`, `mem_pool`, `length_pool_add_one`, `countP_pool`, `poolRound_sound`, `poolRound_isSome`, `expectedCalls_poolRound_le` |
| `Star/Table/Until.lean` (3.3) | `run_untilFail_succ`, `untilFail_sound`, `untilFail_isSome`, `expectedCalls_shift`, `expectedCalls_bind_le`, `expectedCalls_untilFail_le` |
| `Star/Table/Count.lean` (3.4) | `sum_sum_update` (resampling a coordinate), `sum_fail_le`, `sum_cost_le`, `avg_fail_le`, `avg_cost_le` |
| `Star/Table/Core.lean` (3.5) | `expRuns_eq_expectedCalls`, `run_starCore`, `roundOk`, `roundAt_isSome`, `roundAt_sound`, `goodSet`, `goodSet_update`, `countP_pool_add_one`, `goodX_centre`, `expectedCalls_roundAt_le` |
| `Star/Table/Success.lean` (3.6) | `tableStar_shape`, `prEvent_tableStar_isSome`, `tableStar_success` |
| `Star/Table/Cost.lean` (3.7) | `expectedCalls_cont_le`, `tableStar_cost` |
| `Star/Table/Star.lean` (3.8) | **`starTable`** (T) |
| `Star/Lift.lean` (4.1) | `verRun`, `tableRun`, `algOut`, `outMap`, `starAlg_run`, `tableStar_eq`, `starExtractor_evalDistEq` (the lift, `attempt_eagerTable`), `accRun_hT`, `accRun_ok`, `run_starCore_shape`, `eagerTable_entry` |
| `Star/Cost.lean` (4.2) | `expectedCalls_tableRun_le`, **`starExtractorCost`** (C) |
| `Star/Sound.lean` (4.3) | **`starExtractorSound`** (S) |
| `Star/Main.lean` (4.4) | `lintegral_sub_le`, `eagerTable_centre_evalDistEq`, `avg_acc_eq`, `tableRun_success`, **`starExtraction`** (X) |
| `Star/Instance.lean` (0.6) | `HashIn` (copied from Jx), `annexFam`, `AnnexData`, `annexHashIn`, `annexHashIn_inj`, `annexSetting` |
| `Star/Instance/Statements.lean` (5.0) | `A3b`, `annexStarPairsIffStatement`, `annexEntryPairsStatement`, `annexValidityPairsStatement`, `annexStarExtractionStatement`, `annexStarExtractorCostStatement`, `annexStarExtractorSoundStatement` |
| `Star/Instance/Annex.lean` (5.1) | `annexStarPairs_iff`, `annexEntryPairs`, `annexValidityPairs`, **`annexStarExtraction`**, `annexStarExtractorCost`, `annexStarExtractorSound` |
| `scripts/check-star.sh`, `scripts/AxiomAuditStar.lean`, `scripts/tops-star.txt` | the gate, the axiom audit, the top theorems |
| `API-CHECK.md` | every VCV-io name the drafts use or the plan reuses, checked against the pin |

## Decisions

- Plan and phases: `~/jx-star-plan/PLAN.md` (P0 statements, P1 pin and gate, P2 positional run,
  P3 the table lemma, P4 lift and assembly, P5 instance). Adjustments to the relayed spec (agreed
  with Peter): no Jx port first; reruns draw without replacement and change only the forked
  position; the bound uses `q + m` positions; the ACL2 validity work is withdrawn
  (`dr-top-validity` exists).
- The statements were approved by the annex session on Peter's delegation, 2026-11-30, with
  changes 1–5 (`m'` in (T); the instance section 0.6; `ok` exactly the rest of
  verify_presentation). Their text here differs from the draft only by VCV-io renamings
  (`API-CHECK.md`) and the instance arguments listed under "Pins and API".
- The optional (Q) (`starQueryCostStatement`) is deferred; (J) (k = 1 is Jx's `A3bPairs`) is
  skipped.
- Each Lean file at most 250 lines, elaborating in at most 60 s (`scripts/check-star.sh`).
- No sorry, admit, axiom, native_decide, implemented_by, extern, unsafe, opaque.
- Never pushed; local commits only.

## Pins and API

`lean-toolchain`: `leanprover/lean4:v4.36.0`. `lake-manifest.json` was created by one `lake update`
from `lakefile.toml`; all revisions below are VCV-io's own pins (do not run `lake update` again):

| Package | Revision | Note |
| --- | --- | --- |
| VCVio | `1527575657c5805f3cbe75c5ebd9e177825f90bb` | `main`, 2026-11-29 (#1252) |
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | tag `v4.36.0` |
| PolyFun | `7f64d8b21a0e52d5f84b1a9477e9e65e44edf429` | |
| QuantumFoundations | `5ecbeec205ce3e9e4a5b7cb900c181884856ba19` | new VCV-io dependency (not in our imports) |
| cslib | `22b39634cb3dc80d829683ad1f65c5680b722309` | `v4.36.0` |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` | |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` | |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` | |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` | |
| proofwidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` | |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` | |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` | |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` | `v4.36.0` |

loom2 is no longer a VCV-io dependency, so Jx's loom2 mirror (`~/mirrors/loom2.git`) is not
needed on this branch.

Built VCV-io modules: the import closure of `FiatShamir.Sigma.Fork`, `Rewinding.{Eager, FixedTape,
ThresholdRound}` and `SampleableType` (282 VCV-io, PolyFun and cslib modules, 1023 s one at a
time), plus `EvalDist.Kernel`, `EvalDist.IndepProductMeasure`, `ProbComp.IndepProductEvents` for
`answerTape` (Phase 2).

Renamings forced by VCV-io `main` (meaning unchanged; details and file:line in `API-CHECK.md`):
`FiatShamir.Fork.unifFwd` → `unifForward`; `simSt` → `SimState`; `IsUniformSpec.ofFintypeInhabited`
→ `UniformAnswerMeasure.ofFiniteNonempty`; the removed notations `Pr[p | mx]` and `Pr[= a | mx]`
→ `Pr{let x ← mx}[p x]` and `Pr{let x ← mx}[x = a]`.

Instance arguments added to definitions (every statement already assumes them):
`[Inhabited Chal]` on `posRun` and `starExtractor` (the answer beyond `q + m` fresh queries, which
the query bound excludes); `[SampleableType Chal]` on `starAlg` and `starExtractor` (the centre is
drawn with `$ᵗ`, as in (T)).

## Build and check

    lake exe cache get           # Mathlib oleans, only if .lake/packages lacks them
    LEAN_NUM_THREADS=2 lake build
    CAP="<scratchpad>/capped 22" scripts/check-star.sh    # FRESH=1 to rebuild the Star modules

`scripts/check-star.sh` (adapted from `check-jx.sh`): (0) every `.lean` file has a copyright and an
SPDX line, every Star file at most 250 lines; (1) no escape hatch; (2) one `lake build` per
module in import order, each within 60 s; (3) axiom audit: only `propext`, `Classical.choice`,
`Quot.sound`, and `#print axioms` of the top theorems of `scripts/tops-star.txt`. Exit 0: all
proved; 3: passed with top theorems pending; 1: failure.

## Final theorems and the correspondence with DR-TOP

All proved on VCV-io main `1527575` (Lean 4.36), with axioms only `propext`, `Classical.choice`,
`Quot.sound` (`scripts/check-star.sh` exits 0).

**The generic star extractor.** For any `StarSetting S` with `m` proofs over one random oracle, a
prover `P` with at most `q` random-oracle queries, `N = |Chal|`, and `ε` the probability that the
honest verifier accepts `P`'s output (`starVerifyRun`):
- `starExtraction` (X): `ε − m(q+m)/N ≤ Pr[the extractor returns (o, π₂) with ok o and, for every
  proof i, a transcript pair (proof i o, π₂ i) for stmt i o]`.
- `starExtractorCost` (C): the extractor's expected number of complete runs (the prover and the
  `m` verifier queries) is at most `1 + m(q+m)`.
- `starExtractorSound` (S): for any prover, every output `(o, π₂)` of the extractor has `ok o`
  and the transcript pairs.
- `posRunFaithful` (F): answering the fresh random-oracle queries by position from a uniform
  vector of `q + m` challenges is accepted with probability `ε`.
- `starTable` (T): the star lemma on a table of run outputs: success at least
  `Pr[acc] − m'·P/N`, at most `1 + m'·P` look-ups in expectation, and every output has an
  accepted centre and, per proof, a good rerun at the base position with a new challenge.

**The annex instance** `annexSetting A`: one BBS proof (proof `0`) and `k` range proofs (proof
`e + 1` for entry `e`), so `m = k + 1`; `ε_A` is the honest acceptance probability.
- `annexStarExtraction`: `ε_A − (k+1)(q+k+1)/N ≤ Pr[the extractor returns o with ok o, a BBS
  transcript pair (proofB o, π₂ 0) and, for every entry e, a range transcript pair
  (proofR e o, π₂ (e+1))]`.
- `annexStarExtractorCost`: at most `1 + (k+1)(q+k+1)` expected complete runs.
- `annexStarExtractorSound`: every output has `ok o`, the BBS pair and every range pair.
- `annexStarPairs_iff`: the star pairs of the annex setting are exactly the BBS pair and every
  range pair.
- `annexEntryPairs`: one extraction gives `A3b A o (π₂ 0) e (π₂ (e+1))` for every entry `e`: the
  BBS pair and entry `e`'s range pair, with the shared BBS pair.
- `annexValidityPairs` (V, `k = 2`): both A3b hypotheses of `dr-top-validity`.

**Correspondence.** As for Jx, the link to DR-TOP and `dr-top-validity` is by matching
statements: no mechanized bridge instantiates the Lean setting with the ACL2 functions.
`A3b A o b₂ e r₂` is `a3b-transcript-pairs-p` (`proofs/acl2/a7/envelope/verifier.lisp`) for entry
`e` of the presentation `o`, with the conjuncts of Jx's README (branch `main`, "Correspondence with
the ACL2 hypothesis", rows 1–10), and Jx's representation differences 1–7 apply.

`dr-top-validity` (PT-7, `acl2/a7/date/top.lisp:1849`), hypotheses at `top.lisp:1915–1916`, by
`annexValidityPairs` (`k = 2`; Lean entries `0` and `1` are the ACL2 entries `p1` and `p2`):

| ACL2 | Lean |
| --- | --- |
| `bbs1` | `A.proofB o` |
| `bbs2` | `π₂ 0` |
| `rp1` | `A.proofR 0 o` |
| `rp2` | `π₂ 1` |
| `rp3` | `A.proofR 1 o` |
| `rp4` | `π₂ 2` |
| `(a3b-transcript-pairs-p … p1 bbs1 bbs2 rp1 rp2)` | `A3b A o (π₂ 0) 0 (π₂ 1)` |
| `(a3b-transcript-pairs-p … p2 bbs1 bbs2 rp3 rp4)` | `A3b A o (π₂ 0) 1 (π₂ 2)` |

For general `k`, DR-TOP (`top.lisp:809`) applies to each entry: entry `e` ↦
`(A.proofR e o, π₂ e.succ)`, with the shared BBS pair `(A.proofB o, π₂ 0)` (`annexEntryPairs`).

`ok o` is the rest of verify_presentation's acceptance, as Jx's `Setting.ok`. DR-TOP's request,
registry and issuer conditions (the registry has the date-range plugin; each entry is a
date-range entry of the request; for the validity period both entries name credential `k₀` with
encode_date_params params) are not Lean hypotheses: they stay on the ACL2 side, and the Lean
theorems quantify over every `A`.

## Licences

This repository: Apache License 2.0 (`LICENSE`), copyright The SIROS Foundation. Every source
file carries `Copyright (c) 2026 The SIROS Foundation` and `SPDX-License-Identifier: Apache-2.0`.

Dependencies: VCV-io, PolyFun, cslib, Mathlib, batteries, aesop, Qq, plausible, ProofWidgets4,
import-graph, LeanSearchClient: Apache-2.0; QuantumFoundations: MIT or Apache-2.0 (dual);
lean4-cli (Cli): MIT. A
file copied or adapted from VCV-io keeps its original copyright and Apache-2.0 header, adds the
note "Modified by The SIROS Foundation, 2026: …", and is listed in `NOTICE` (on this branch:
`Star/Table/Counted.lean`).
