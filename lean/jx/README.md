# lean/jx: joint extraction of two proofs (Jx)

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

A Lean 4 proof, on VCV-io's Fiat–Shamir forking infrastructure, of the **joint extraction** of
two Fiat–Shamir proofs carried by one prover output: the hypothesis A3b of the ETSI proofs
(the ACL2 predicate `a3b-transcript-pairs-p` in
`acl2/a7/envelope/verifier.lisp`, the hypothesis of DR-TOP). Statement JX of the annex now
cites the star extractor in `../star`, which covers the BBS proof and every range proof of one
presentation with a better bound; Jx is kept as the first, two-proof result.

**Status: proved.** The main theorem `Jx.jointExtraction_composed : jointExtractionStatement S`
and the other three top theorems (`forkB_bound`, `forkBR_bound`, `jointExtractor_sound`) are
proved; `check-jx.sh` exits 0 (no top theorem pending; axioms only `propext`,
`Classical.choice`, `Quot.sound`). The statements were approved on
2026-11-30, with changes (1)–(3) (below, "Approval"); they are unchanged since.
Phases: 0 statements; 1 one wrapped run (`Jx/Run/`); 2 the first fork (`Jx/ForkB/`); 3 the second
fork (`Jx/Log/`, `Jx/ForkBR/`); 4 assembly (`Jx/Arith/`, `Jx/Main.lean`).

## What it proves

For a prover `P` with at most `q` random-oracle queries whose output `o` is accepted (`ok o`, the
rest of verify_presentation's acceptance and the entry conditions, and both verifiers: BBS
`ProofVerify` and `range_proof_verify` of one presentation entry) with probability `ε`, with
`Q = q + 2`, `h = |Chal|` and `δ = ε (ε/Q − 1/h)`:

    δ (δ/Q − 1/h) ≤ Pr[jointExtractor returns (o, b₂, r₂) with ok o ∧ A3bPairs o (proofB o) b₂ (proofR o) r₂]

and every output of the extractor satisfies `ok o` and `A3bPairs` (`Jx/Statements.lean`:
`jointExtractionStatement`, `jointExtractorSoundStatement`). The extractor is the *composed*
variant: a replay fork of the run at the BBS verifier query (`forkB`), then a replay fork of that
whole fork at the range verifier query (`forkBR`).

## Layout

| Module | Contents |
| --- | --- |
| `Jx/Setting.lean` (0.1) | `CompactFS` (`checks`, `firstMsg`, `chal`), `TranscriptPair`, `HashIn`, `Setting`, `hashB`, `hashR`, `accepts`, `A3bPairs` |
| `Jx/Oracle.lean` (0.2) | `ProverSpec`, `VSpec`, `liftProver`, `jointVerifyRun` (the experiment defining `ε`) |
| `Jx/Encoding.lean` (0.3) | `jointSigma`, `unitRel`, `jointAdv`, `qb`, `JTrace`, `jForkPoint`, `runJ` |
| `Jx/Extractor.lean` (0.4) | `forkB`, `rIndex`, `forkBR`, `jointExtractor` |
| `Jx/Statements.lean` (0.5) | `fb` and every statement (top and intermediate) |
| `Jx/Run/LiftBound.lean` (1.1) | `liftBound`, `jPre`, `jPre_bound`, `advBound` |
| `Jx/Run/CacheLog.lean` (1.2) | the lazily sampled oracle: step lemmas, `MissInv`, `run_inv`, `cache_mem_log` (adapted from VCV-io, `NOTICE`) |
| `Jx/Run/Split.lean` (1.3) | `preRun`, `finishJ`, `runJ_eq` (the run split at its last query), `jointVerifyRun_eq` |
| `Jx/Run/Verified.lean` (1.4) | `runJ_facts`, `runJ_length`, `verified_iff`, `hashB_mem_log`, `hashR_mem_log`, `forkPoint_isSome_eq`, `rIndex_isSome`, `acceptance` |
| `Jx/ForkB/AccBound.lean` (2.2a) | `forkBAccBound` (VCV-io's `replayForkingBound` at our types) |
| `Jx/ForkB/Bound.lean` (2.2b) | `fbMonotone`, `forkB_bound` (top) |
| `Jx/ForkB/Sound.lean` (2.3) | `mem_support_runJ_of_replayFirstRun`, `cached_target_eq_logged`, `forkBSound` |
| `Jx/Log/Bind.lean` (3.1) | logged runs of a bind (`withQueryLog_bind`, `withQueryLog_self_log_eq`); log helpers |
| `Jx/Log/ForkReplay.lean` (3.2) | `forkReplay_success_split`, `replayFirstRun_forkReplay_prefix`, `sum_probOutput_some_eq` (adapted from VCV-io, `NOTICE`) |
| `Jx/ForkBR/Reach.lean` (3.3) | `rIndex_eq_some`, `forkBRReachable`, `forkB_fst_facts` |
| `Jx/ForkBR/Acc.lean` (3.4) | `probEvent_rIndex_isSome`, `acc_forkBR_eq` |
| `Jx/ForkBR/Bound.lean` (3.5) | `forkBR_bound` (top) |
| `Jx/ForkBR/Prefix.lean` (3.6) | `forkB_log_split`, `forkBR_prefix` (the forked first runs share their live log up to the `R` fork point) |
| `Jx/ForkBR/TargetEq.lean` (3.7) | `rChal_eq_logged`, `forkBR_target` |
| `Jx/ForkBR/Sound.lean` (3.8) | `forkBRSound`, `jointExtractor_sound` (top) |
| `Jx/Arith/Mono.lean` (4.1) | `fb_eq`, `fb_fb_le` (two forks compose) |
| `Jx/Main.lean` (4.2) | `probEvent_forkBR_le_extractor`, `jointExtraction_composed` (the main theorem) |
| `scripts/AxiomAudit.lean`, `scripts/tops.txt` | axiom audit; the top theorems |
| `check-jx.sh` | the gate |

## Decisions (owner)

- VCV-io at tag `v4.31.0` (Lean 4.31.0); no move to Lean 4.36.
- The loom2 fork (`quangvdao/loom2`, a VCV-io dependency) pinned by SHA `0e11dcf`, with a local
  mirror (below).
- Composed variant first (phases 0–4); the parallel variant is decided later.
- Fallback (d2), `ε` defined as the forkable acceptance of the wrapped run, only if the link from
  `ε` to the original joint acceptance gets stuck, and only after reporting. Phase 0 states `ε`
  as the original joint acceptance (`jointVerifyRun`).
- Each Lean file at most about 250 lines, elaborating in at most 60 s (`check-jx.sh`).
- No sorry, admit, axiom, native_decide, implemented_by, extern, unsafe, opaque.

## Pins

`lean-toolchain`: `leanprover/lean4:v4.31.0`. `lake-manifest.json` (do not run `lake update`):

| Package | Revision | Note |
| --- | --- | --- |
| VCVio | `cbd4144b51d92da00dd50f05e068b2348fa6e529` | tag `v4.31.0` |
| loom2 | `0e11dcf85dd5fbb362bf6a6cafaba5c476ed9333` | fork `github.com/quangvdao/loom2`, branch `lean-4.31` |
| PolyFun | `04a12b67fa2048c9412fdd26ed9e446f25919d37` | |
| mathlib | `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` | tag `v4.31.0` |
| batteries | `fa08db58b30eb033edcdab331bba000827f9f785` | |
| aesop | `e3cb2f741431ce31bf73549fb52316a57368b06f` | |
| Qq | `f46324995fca5f0483b742e4eb4daec7f4ee50d2` | |
| plausible | `63045536fe95024e6c18fc7b48e03f506701c5bc` | |
| proofwidgets | `24b0d9dc081c5423f8eec7e866c441e5184f29d9` | |
| importGraph | `5c7542ed018c78194f1e2b903eaf6a792b74c03d` | |
| LeanSearchClient | `c5d5b8fe6e5158def25cd28eb94e4141ad97c843` | |
| Cli | `92564e5770e4d09f2d86dfbf8ada1e9c715b384c` | `v4.31.0` |

**loom2 mirror.** `~/mirrors/loom2.git` is a `git clone --mirror` of
`https://github.com/quangvdao/loom2` (it contains `0e11dcf`). The manifest keeps the GitHub URL and
the SHA; if that repository disappears, fetch from the mirror instead with
`git config --global url."$HOME/mirrors/loom2.git".insteadOf https://github.com/quangvdao/loom2`.
Refresh it with `git -C ~/mirrors/loom2.git remote update`.

## Build and check

    lake exe cache get           # Mathlib oleans, only if .lake/packages lacks them
    LEAN_NUM_THREADS=2 lake build
    CAP="<scratchpad>/capped 22" ./check-jx.sh    # FRESH=1 to rebuild the Jx modules

`check-jx.sh`: (0) every `.lean` file has a copyright and an SPDX line, every Jx file at most
250 lines; (1) no escape hatch; (2) one `lake build` per module in import order, each within 60 s;
(3) axiom audit: only `propext`, `Classical.choice`, `Quot.sound`, and `#print axioms` of the top
theorems. Exit 0: all proved; 3: passed with top theorems pending; 1: failure.

## Correspondence with the ACL2 hypothesis

The link to ACL2 is by matching statements: the Lean `Setting` is abstract and no mechanized
bridge instantiates it with the ACL2 functions. Instantiation: `o` carries `(issuers, request,
presentation, p)` (or the presentation, with the others fixed by the setting); `parsed =
parse_presentation(…)`, `pe = request.plugins[p]`, `k = pe.credential`, `pc = parsed[0][k]`.

- `stmtB o` = ProofVerify's inputs for credential `k`: `(pk, credential_header(issuers[k]),
  presentation_header(request), pc.disclosed, pc.commitments, schema_message_types(schema),
  disclosure_states(request, k, schema))`; `proofB o` = `pc.bbs_proof`.
- `fsB.checks` = `cd10-checks-and-pairing`; `fsB.firstMsg` = `cd10-init-res` (`A_bar`, `B_bar`,
  `D`, `T1`, `T2`, `domain`, `C̃`); `fsB.chal s π` = `(nth 10 (octets-to-proof π))`.
- `stmtR o` = DateRangeVerify's statement for entry `p`: the binding `range_challenge` hashes
  (plugin index, attribute name, params, SHA-256(env), nonce, `lo`, `hi`, `D`) with
  `C′ = D − Y0·lo`, `n = hi − lo` (`D` = `view.commitments[0]` of `views[p]`); `proofR o` =
  `parsed[1][p]`.
- `fsR.checks s π` = `(rp-checks-but-challenge C′ n π)`; with `t = (rp-parse-proof π kk)`,
  `kk = (len (rp-range-bases n))`: `fsR.firstMsg s π` = `((nth 1 t), (rp-recompute-a …),
  (rp-recompute-b …))` (`D_i`, `A_i`, `B_i`); `fsR.chal s π` = `(nth 0 t)`.

| # | ACL2 conjunct of `a3b-transcript-pairs-p` | Lean (`A3bPairs S o b₁ b₂ r₁ r₂`, `b₁ = proofB o`, `r₁ = proofR o`) |
| --- | --- | --- |
| 1 | `(cd10-checks-and-pairing pk bbs1 header ph values commitments types states)` | `S.fsB.checks (S.stmtB o) b₁ = true` |
| 2 | the same for `bbs2` | `S.fsB.checks (S.stmtB o) b₂ = true` |
| 3 | `(equal (cd10-init-res pk bbs1 …) (cd10-init-res pk bbs2 …))` | `S.fsB.firstMsg (S.stmtB o) b₁ = S.fsB.firstMsg (S.stmtB o) b₂` |
| 4 | `(not (equal (nth 10 (octets-to-proof bbs1)) (nth 10 (octets-to-proof bbs2))))` | `S.fsB.chal (S.stmtB o) b₁ ≠ S.fsB.chal (S.stmtB o) b₂` |
| 5 | `(rp-checks-but-challenge c-prime n rp1)` | `S.fsR.checks (S.stmtR o) r₁ = true` |
| 6 | the same for `rp2` | `S.fsR.checks (S.stmtR o) r₂ = true` |
| 7 | `(equal (nth 1 t1) (nth 1 t2))` | first component of `S.fsR.firstMsg (S.stmtR o) r₁ = S.fsR.firstMsg (S.stmtR o) r₂` |
| 8 | `(equal (rp-recompute-a … t1 …) (rp-recompute-a … t2 …))` | second component of the same equation |
| 9 | `(equal (rp-recompute-b … t1 …) (rp-recompute-b … t2 …))` | third component of the same equation |
| 10 | `(not (equal (nth 0 t1) (nth 0 t2)))` | `S.fsR.chal (S.stmtR o) r₁ ≠ S.fsR.chal (S.stmtR o) r₂` |
| — | DR-TOP's other hypotheses on the presentation: `(member-equal *dr-plugin-id* registry)`, `(not (mm-failp (a7-verify-presentation registry issuers request presentation)))`, `(natp p)`, `(< p (len (a7-req-plugins request)))`, `(equal (a7-pe-plugin-id (nth p (a7-req-plugins request))) *dr-plugin-id*)` | `S.ok o = true` (every check of verify_presentation except the `B` and `R` challenge equations, and the entry conditions); with the two challenge equations, `S.accepts o ωB ωR` |
| — | the `let*` bindings (`parsed`, `pe`, `k`, …, `view`, `setup`, `d`, `c-prime`, `n`, `kk`) | `S.stmtB o`, `S.stmtR o`; `gens`, `y0`, `y1`, `kk`, `t1`, `t2` inside `fsR.firstMsg`, `fsR.chal` |

Representation differences:

1. **One tagged oracle.** The text hashes the two challenges with `hash_to_scalar` under distinct
   DSTs (`proof_challenge_dst`, `DST_CHALLENGE_H2S`; MM-4, RP-7 (c)); as random oracles (A3a)
   these are one random oracle on tagged inputs (`HashIn`: `inl` for BBS, `inr` for range).
   Other proofs of the presentation use these oracles (other credentials: `inl`; other date
   entries: `inr`) or independent oracles that the prover simulates with its own uniform
   randomness (`unifSpec`). `q` counts the prover's queries to both tags.
2. **Structured hash inputs.** The oracle hashes `(statement, first message)` directly; the text
   hashes an octet encoding (`c_octs`, `tr`). That the encoding is injective is CD-6 and RP-7 (a);
   values that enter only through an inner hash (`PK`, `header`, the generators through `domain`;
   `env` through SHA-256) are bound only up to collisions: assumed on paper (A3a), not in Lean.
3. **Compact proofs.** The proofs carry the challenge and the responses; the verifier recomputes
   the first message. `CompactFS` models exactly that, and "the same first message" is the
   equality of the recomputations, as in CD-10 and RP-4. `chal` takes the statement because the
   range proof is parsed with `kk` digits, a function of `n`.
4. **Challenges.** ACL2 challenges are integers; Lean's `Chal` is the abstract challenge type
   (`Z_r`, the range of `hash_to_scalar`, uniform under A3a; `h = r`). Where `checks` holds the
   parse succeeded and the scalars are canonical, so integer inequality is inequality in `Z_r`;
   elsewhere `chal` is irrelevant (every pair has `checks`).
5. **One base output.** Both pairs are relative to the statements of the one output `o` (one
   presentation and entry `p`), as the ACL2 hypothesis is relative to one presentation; the forked
   runs' statements equal `o`'s because their hash inputs are equal. `b₁`, `r₁` are `o`'s own
   proofs (the ACL2 hypothesis allows any proofs; this is a special case).
6. **ε and the wrapped prover.** In the instantiation the prover is wrapped: `P′` runs `P`,
   then verifies every other proof of the presentation (the other credentials' BBS proofs, the
   other plugin proofs) against the same oracle and records the result in `o`; `ok o` reads that
   flag, the checks of verify_presentation that query no hash, and the entry conditions
   (`"date-range/1"` in the registry, `p` in range, entry `p`'s plugin id `"date-range/1"`); `q`
   counts the wrapper's queries too. So `ε = Pr[verify_presentation accepts and the entry
   conditions hold]` (with the random oracle in place of `hash_to_scalar`, A3a), and the
   extractor's `o` meets every hypothesis of DR-TOP: `ok o` and the two transcript pairs.
7. **Zero challenges.** `hash_to_scalar` can return 0, while a BBS proof's challenge must be
   nonzero (A.5.3.4.2: `octets_to_proof` rejects a zero scalar). Such an oracle answer only makes
   acceptance fail (no proof's challenge equals it), so `ε` is unaffected; no statement changes.

## Approval

The Phase-0 statements were approved on 2026-11-30,
with changes (1)–(3):

1. `Setting.ok : Out → Bool` (the rest of the acceptance: every check of verify_presentation on
   `o` except the `B` and `R` challenge equations, including the entry conditions);
   `Setting.accepts o ωB ωR := S.ok o && fsB.accepts … && fsR.accepts …`; the conclusions of
   `jointExtractionStatement` and `jointExtractorSoundStatement` are
   `S.ok o = true ∧ A3bPairs S o (S.proofB o) b₂ (S.proofR o) r₂`; `forkBSoundStatement` also
   gives `S.ok` of the first trace's output.
2. `jointVerifyRun` makes the verifier queries in `jointAdv`'s order (`R`, then `B`), so the
   acceptance statement needs no exchange argument.
3. The remark on zero challenges (representation difference 7).

## Licences

This repository: Apache License 2.0 (`LICENSE`, the text of
`https://www.apache.org/licenses/LICENSE-2.0.txt`), copyright The SIROS Foundation. Every source
file carries `Copyright (c) 2026 The SIROS Foundation` and `SPDX-License-Identifier: Apache-2.0`.

Dependencies: VCV-io, loom2, PolyFun, Mathlib, batteries, aesop, Qq, plausible, ProofWidgets4,
import-graph, LeanSearchClient: Apache-2.0; lean4-cli (Cli): MIT. A file copied or adapted from
VCV-io keeps its original copyright and Apache-2.0 header, adds the note "Modified by The SIROS
Foundation, 2026: …", and is listed in `NOTICE` (so far `Jx/Run/CacheLog.lean`,
`Jx/Log/ForkReplay.lean`).
