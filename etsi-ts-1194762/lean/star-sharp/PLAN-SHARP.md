# PLAN-SHARP: the sharper analysis of the star extractor

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

Status: **proved (P0–P6).** The statements were approved as drafted at `12c86bc` (Phase 0) and
are frozen. P1–P5 proved every top theorem, and P6 added `README.md`. The gate
`scripts/check-star-sharp.sh` exits 0. The plan below is the Phase 0 plan, kept as approved.

## 1. The claim

`../star` proves, for `m` proofs, a `q`-query prover, `N = |Chal|` and `ε` the acceptance
probability (`starVerifyRun`):

- (X) `ε − m(q+m)/N ≤ Pr[success]`;
- (C) expected complete runs `≤ 1 + m(q+m)`.

**Multiplicity.** `d` bounds the number of proofs that can share one hash input:
`|{i : ∃ o, hashOf i o = h}| ≤ d` for every `h` (`HashMult S d`). So `d ≤ m` always, and `d = 1`
when distinct proofs never share a hash input.

**Sharper claim.** With multiplicity `d`:

- (X′) `ε − d(q+m)/N ≤ Pr[success]`;
- (C′) expected complete runs `≤ 1 + d(q+m)`.

The extractor (`starExtractor`), `ε` and the `q + m` positions are unchanged; only the analysis is
sharper. In the annex instance the BBS input is tagged `.inl` and the range inputs `.inr`. With
range statements that carry their entry (RP-7), `d = 1`. The loss is then `(q+k+1)/N` and the cost
at most `1 + (q+k+1)` runs, in place of `(k+1)(q+k+1)/N` and `1 + (k+1)(q+k+1)`.

## 2. Structure: a sibling Lake project

`lean/star-sharp` is a separate Lake project (`starSharp`, library `StarSharp`). It requires
`../star` by path, as `lean/agm` does on branch `agm`. Its `lake-manifest.json` is agm's, with
the package renamed, so it has the same pins: Lean 4.36 and VCV-io `1527575`.

Why:

- Registering new modules inside `lean/star` would change its root `Star.lean`; a separate library
  there would change its `lakefile.toml`. Its gate files (`check-star.sh`, `tops-star.txt`) would
  change too. With the sibling project, **every file of `lean/star` stays byte-identical**, and
  another branch's `../star` dependency (agm) stays valid.
- The reviewer prefers this layout.
- Its own gate (`scripts/check-star-sharp.sh`), audit (`scripts/AxiomAuditStarSharp.lean`) and
  tops file (`scripts/tops-star-sharp.txt`) give the new work its own entry. The gate is
  check-agm.sh with the library renamed.
- Module names cannot be `Star.Sharp.*`. `../star`'s library `Star` would claim every module under
  the `Star` prefix and look for it in `../star/Star/`. So the modules are `StarSharp.*`.
  Declarations stay in namespace `Star`, so the theorem names read like `../star`'s
  (`Star.starExtractionSharp`).

`.lake/packages` is a symlink to `~/jx-star/.lake/packages`, which is not committed (`.gitignore`).
`../star/.lake/build` was seeded by a local copy of the agm worktree's `lean/star` build
outputs, which come from identical sources. Lake replays them.

## 3. The statements (Phase 0)

| Module | Contents |
| --- | --- |
| `StarSharp/Defs.lean` (S.0) | `HashMult S d`, `PosMult T idx d`, `AnnexData.RangeStmtEntryInj A` |
| `StarSharp/Statements.lean` (S.1) | (T′) `starTableSharpStatement`, (P₂) `eagerTablePrefixStatement`, (B) `eagerTablePosMultStatement`, (M) `hashMultCardStatement`, (X′) `starExtractionSharpStatement`, (C′) `starExtractorCostSharpStatement` |
| `StarSharp/Instance/Statements.lean` (S.2) | `annexHashMultStatement`, `annexStarExtractionSharpStatement`, `annexStarExtractorCostSharpStatement` |

- (T′) is (T) with one more hypothesis, `PosMult T idx d`, and with `d` in place of `m'`. The
  shape clause is (T)'s, verbatim.
- (X′) and (C′) are (X) and (C) under `HashMult S d`, with `d` in place of `m`. They have the same
  instance arguments, the same `starExtractor`, the same `ε` and the same `expRuns`.
- (P₂) and (B) are intermediate statements, listed so that the reviewer sees the one new
  ingredient on the oracle side.
- (M) shows that `d = m` recovers (X) and (C).

Scratch sanity checks, not committed, type-check:

- `HashMult S m` and `PosMult T idx m'` hold, by `Set.ncard_le_card`;
- `starTableSharpStatement → starTableStatement` (take `d = m'`);
- `RangeStmtEntryInj` holds for `k = 1`.

## 4. Check of the hand proof

**Verdict: correct.** It needs two formal ingredients that `../star` does not export as such
(a, b), plus one small change in the lift (c). None is a mathematical gap.

**(a) `|I_j| ≤ d` from Prefix, for every table in the eagerTable support.**

- Fix a table `F` in the support of `fixedTape.eagerTable (posRun S P q)`, a position `j` and a
  centre `c`. Let `I_j(c) = {i : ∃ x, (F (update c j x)).idx i = some j}`. This set depends on `c`
  only off `j`, and on the frozen tape through `F`.
- For `i, i' ∈ I_j(c)` with witnesses `x, x'`, the vectors `update c j x` and `update c j x'` agree
  below `j`. `lockstep` gives equal log entries at `j`, because `F` is settled in one tape
  (`eagerTable_run_facts`). By `posIdx_eq_some`, those entries are `hashOf i o` and `hashOf i' o'`.
- So every `i ∈ I_j(c)` has hash input `h_j` (that of any fixed `i₀ ∈ I_j(c)`). Then
  `I_j(c) ⊆ {i : ∃ o, hashOf i o = h_j}`, and `HashMult S d` gives `|I_j(c)| ≤ d`. An empty
  `I_j(c)` is trivial.
- **Formal gap:** `eagerTable_hashOf_eq` has the **same** proof `i` on both sides. The bound needs
  two **different** proofs `i, i'` at `j`. `lockstep` itself does not depend on the proof. So the
  cross-proof form (P₂) has the same proof, with `i'` in the second hypothesis. It is a new
  lemma with no new idea.
- The query bound is not needed.
- The bound holds only for tables in the support, not for every `F`, so the lift changes (c).

**(b) How the per-position bound feeds the counting.**

- `avg_fail_le` and `avg_cost_le` bound one pair `(i, j)`, averaged over all centres. Summing them
  over `i` gives `m'`, so they cannot be reused as black boxes. The sum over `i` has to move
  inside the fibre `{update c j x : x}`.
- For each `j`, apply `sum_sum_update j` to `f = ∑ i, f_ij`. On the fibre of `c`, the function
  `f_ij(update c j x)` vanishes unless `i ∈ I_j(c)`: it needs `idx i (T (update c j x)) = some j`.
  The good set `goodSet T idx ver i j` is constant on the fibre (`goodSet_update`).
- Per `i ∈ I_j(c)` the fibre sum is at most `1` for failure (`G = {x}` for at most one `x`) and at
  most `N` for cost (`|G| · N/|G| ≤ N`). These are the inner arguments of `sum_fail_le` and
  `sum_cost_le`. They are inline there, so they are re-proved.
- So the fibre sum over `i` is at most `|I_j(c)| ≤ d` (failure) or `d · N` (cost). Averaged, that
  is at most `d/N` or `d` per position. Summed over the `P = q + m` positions, it is `dP/N` and
  `dP`.
- The pointwise union bound of `tableStar_success` (each failing accepted centre is charged to
  one pair `(i, j)` with `j` the failing proof's position) is unchanged.

**(c) The lift.**

- `starExtraction` and `starExtractorCost` bound the integrand for every table
  (`lintegral_mono`). With `PosMult` they bound it for every table in the support:
  `lintegral_mono_ae` with VCV-io's `ae_evalDist_of_forall_mem_support`
  (`OracleComp/EvalDist/Measure.lean:480`), under the `⊤` measurable space already used.

## 5. Phases, modules, effort

Each module has at most 250 lines and elaborates in at most 60 s.

| Phase | Module | Contents | Effort |
| --- | --- | --- | --- |
| P0 | `Defs`, `Statements`, `Instance/Statements` | this plan, the statement drafts, the gate | done |
| P1 | `StarSharp/Bridge.lean` | `eagerTablePrefix` (P₂), `hashMultCard` (M), `eagerTablePosMult` (B) | 2 h |
| P2 | `StarSharp/Count.lean` | fibre counting: `sum_fail_mult_le`, `avg_fail_mult_le`, `sum_cost_mult_le`, `avg_cost_mult_le` | 2–3 h |
| P3 | `StarSharp/Success.lean`, `StarSharp/Cost.lean`, `StarSharp/Table.lean` | `tableStar_success_sharp`, `tableStar_cost_sharp`, `starTableSharp` (T′) | 3 h |
| P4 | `StarSharp/Main.lean` | `tableRun_success_sharp`, `expectedCalls_tableRun_le_sharp`, `starExtractionSharp` (X′), `starExtractorCostSharp` (C′) | 2 h |
| P5 | `StarSharp/Instance/Annex.lean` | `annexHashMult`, `annexStarExtractionSharp`, `annexStarExtractorCostSharp` | 1–2 h |
| P6 | `README.md` | final theorems; gate exit 0 | 0.5 h |

In total, about one working day.

P2's fibre lemmas have this shape:

- Fix `j` and families `G i` constant along `j`.
- For failure, assume `B i c → G i c = {c j}`; for cost, assume `J i c → c j ∈ G i c`.
- Assume `∀ c, {i | ∃ x, B i (update c j x)}.ncard ≤ d`, and the same with `J` for cost.
- Then `∑ c, w * ∑ i, [B i c] ≤ d / N`, and `∑ c, w * ∑ i, [J i c] · N/|G i c| ≤ d`.

P3 instantiates them with `B i := B i j`, `J i := (acc ∧ idx i = some j)` and
`G i := goodSet T idx ver i j`. The multiplicity hypothesis comes from `PosMult`, because
`B i j (update c j x)` and `J` imply `idx i (T (update c j x)) = some j`.

## 6. Reuse by import, and what is new

**Reused, unchanged, by import from `../star`:**

- Definitions: `StarSetting`, `hashOf`, `StarPairs`, `RunOut`, `posRun`, `accRun`, `tableStar`,
  `starCore`, `starExtractor`, `expRuns`, `starVerifyRun`, `AnnexData`, `annexSetting`, `HashIn`.
- Prefix: `lockstep`, `eagerTable_run_facts`, `posIdx_eq_some`, `eagerTable_hashOf_eq` (the
  pattern for P₂).
- Counting: `sum_sum_update`, `avg_le_of_mul_le`.
- Table: `goodSet`, `goodSet_update`, `goodX_centre`, `goodSet_eq_singleton_of_not_roundOk`,
  `roundOk`, `prEvent_acc_eq`, `prEvent_tableStar_isSome`, `expectedCalls_cont_le`,
  `expRuns_eq_expectedCalls`, `run_starCore`, `tableStar_shape`.
- Lift: `tableStar_eq`, `accRun_hT`, `outMap`, `tableRun`, `starExtractor_evalDistEq`,
  `avg_acc_eq`, `lintegral_sub_le`.
- Theorems: `posRunFaithful` (F), `starExtractorSound` (S), `annexStarPairs_iff`.
- From VCV-io: `ae_evalDist_of_forall_mem_support`, `expectedCalls_bind`,
  `expectedCalls_map_output`, `prEvent_bind_eq_lintegral_of_discrete`.
- `runOut_idx` is not needed. `posIdx_eq_some` reads the position from the log directly.

**New:**

- The definitions `HashMult`, `PosMult` and `RangeStmtEntryInj`.
- P₂, the cross-proof Prefix. It has the same proof as `eagerTable_hashOf_eq`.
- The bridge B.
- The fibre counting lemmas of P2.
- The regrouped final sums of success and cost. These are copies of the end of `tableStar_success`
  and `tableStar_cost`, whose inner `have`s are not exported.
- The a.e. lift.
- The annex `d = 1` lemma.

## 7. Risks

1. **Fibre lemmas (P2):** ENNReal sums over `Fin m'` inside fibres, and the conversion from
   `Set.ncard` to `Finset.card` (`Set.ncard_eq_toFinset_card'`, `Set.ncard_le_ncard`). Medium-low.
2. **Copied proof fragments (P3):** the union bound `hpt` and the regrouping in
   `tableStar_success` and `tableStar_cost` are not exported, so they are re-proved by copying
   (about 40 lines each). `../star` is not touched. Low.
3. **Lift (P4):** `lintegral_mono_ae` under `let : MeasurableSpace … := ⊤`, as in `Star/Main.lean`.
   Low.
4. **Annex (P5):** dependent matching on `Fin (k + 1)` and `annexFam` inside `hashOf` (`.inl` and
   `.inr` with dependent component types). `annexStarPairs_iff` already does such matches.
   Low-medium.
5. **Builds:** `../star`'s modules are built (seeded) in this worktree, and only `StarSharp.*`
   elaborates anew. A rerun of `../star`'s own gate would rebuild only its root `Star`.
6. **The hypothesis is too strong for some instance:** `HashMult` quantifies over all outputs. If
   an instance has proofs whose hash inputs collide only for unreachable outputs, it has to use a
   larger `d`. Not a risk for the annex (§8).

## 8. New hypotheses and modelling choices

1. **`HashMult S d`**, a hypothesis of (X′), (C′) and (B): at most `d` proofs share any hash input.
   It is a structural property of the setting (the encoding of hash inputs), not a cryptographic
   assumption. It holds for `d = m` (M), so (X′) and (C′) generalize (X) and (C).
2. **It quantifies over all outputs `o`** (`∃ o : Out`), not only outputs a run can reach. That is
   stronger than the proof needs, but it is checkable from the encoding alone, with no
   probability.
3. **`PosMult T idx d`**, a hypothesis of (T′): the table form, counted over the fibre
   `{update c j x : x}`. This is exactly what the fibre counting uses. (B) derives it from
   `HashMult` for every eager table, so it is not a hypothesis of (X′) or (C′).
4. **`AnnexData.RangeStmtEntryInj A`** (new, annex only): `A.stmtR e o = A.stmtR e' o' → e = e'`.
   - It is a structural property of the annex encoding, not a cryptographic assumption. It
     belongs with the matching-statements link, alongside `hashIn_inj` (CD-6, RP-7): the range
     statement includes the plugin index, and RP-7 proves the range challenge input injective in
     it.
   - A weaker form would suffice: distinct entries never share a range hash input
     `(stmtR e o, firstMsg …)`. The statement-level form is chosen because RP-7 gives it, and it
     does not mention first messages.
5. **Counting with `Set.ncard`:** no decidability instance enters the statements, so proofs cannot
   meet instance mismatches.
6. **`d` is a parameter, not computed:** any upper bound works. The best `d` is the maximum over
   `h`.
7. **(C′) keeps (C)'s query-bound hypothesis.** It is not used, as in (C): neither (B) nor the
   counting needs it.
8. **Nothing in `../star` changes:** extractor, `ε`, positions `q + m`, `(S)` and `(F)`.

## 9. Build and gate

    CAP="<scratchpad>/capped 12" scripts/check-star-sharp.sh    # FRESH=1 to rebuild StarSharp

The gate is `check-agm.sh` with the library renamed:

- headers and the 250-line cap;
- the escape-hatch scan;
- one `lake build` per `StarSharp` module, each within 60 s, with `LEAN_NUM_THREADS=2`;
- the axiom audit (only `propext`, `Classical.choice`, `Quot.sound`, over every `StarSharp.*`
  declaration);
- `#print axioms` of `scripts/tops-star-sharp.txt`.

Exit 0: all proved; 3: passed with tops pending (Phase 0); 1: failure.
