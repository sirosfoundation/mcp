# lean/star-sharp: the star extractor with hash-input multiplicity d

Copyright (c) 2026 The SIROS Foundation. SPDX-License-Identifier: Apache-2.0.

This is a sharper analysis of the star extractor of `../star`. The extractor is
**unchanged**: `starExtractor`, the acceptance probability `ε` and the `q + m` positions are
`../star`'s, imported as they are. Only the analysis changes: the number of proofs `m` in the
loss and in the cost becomes the **hash-input multiplicity** `d`. That is the largest number of
proofs that can share one hash input, so `d ≤ m`.

In plain words:

- **Generic.** With multiplicity `d`, the unchanged extractor succeeds with probability at least
  `ε − d(q+m)/N`, and its expected number of complete runs is at most `1 + d(q+m)`.
  `../star` proves `ε − m(q+m)/N` and `1 + m(q+m)`.
- **Annex.** One BBS proof and `k` range proofs, under the structural hypothesis
  `RangeStmtEntryInj` (see "New hypotheses"). Then `d = 1`: the loss is `(q+k+1)/N`, and there
  are at most `1 + q + k + 1` expected complete runs. `../star` proves `(k+1)(q+k+1)/N` and
  `1 + (k+1)(q+k+1)`.

**Status: proved (P0–P6).** Every top theorem is proved, and `scripts/check-star-sharp.sh` exits
0:
- no `sorry` and no `axiom`;
- the only axioms used are `propext`, `Classical.choice` and `Quot.sound`;
- 11 modules, each built in under 4 s (60 s is the limit).

The statements were approved as drafted at `12c86bc` (Phase 0) and are frozen:
`StarSharp/{Defs, Statements, Instance/Statements}.lean`. Every file of `../star` is
byte-identical to `a42cb58`.

## What it proves

The notation is that of `../star`:
- `m` proofs;
- a prover `P` with at most `q` random-oracle queries;
- `N = |Chal|`;
- `ε` = the probability that the honest verifier accepts `P`'s output (`starVerifyRun`).

**Multiplicity.** `HashMult S d` says that for every hash input `h`, at most `d` proofs `i` have
`hashOf i o = h` for some output `o`. It always holds for `d = m` (`hashMultCard`).

**The generic star extractor**, for any `StarSetting S` with `HashMult S d`
(`StarSharp/Statements.lean`):
- `starExtractionSharp` (X′): `ε − d(q+m)/N ≤ Pr[starExtractor returns (o, π₂) with ok o ∧
  StarPairs S o π₂]`.
- `starExtractorCostSharp` (C′): the expected number of complete runs of `starExtractor` is at
  most `1 + d(q+m)`.

At `d = m` these are `../star`'s (X) and (C).

**The annex instance**, for `A : AnnexData k …` with `RangeStmtEntryInj A`
(`StarSharp/Instance/Statements.lean`). `RangeStmtEntryInj A` says that range statements carry
their entry: `stmtR e o = stmtR e' o' → e = e'` (RP-7).
- `annexHashMult`: `HashMult (annexSetting A) 1`. The tags keep the BBS input (`.inl`) apart from
  the range inputs (`.inr`), and the hypothesis keeps the range entries apart from each other.
- `annexStarExtractionSharp`: `ε_A − (q+k+1)/N ≤ Pr[the extractor returns o with ok o, the BBS
  pair and every range pair]`. `../star` has `(k+1)(q+k+1)/N`.
- `annexStarExtractorCostSharp`: at most `1 + (q+k+1)` expected complete runs. `../star` has
  `1 + (k+1)(q+k+1)`.

**Intermediate results:**
- (T′) `starTableSharp`: the star lemma on a table under `PosMult T idx d`, with loss `d·P/N`,
  cost `1 + d·P`, and (T)'s shape.
- (P₂) `eagerTablePrefix`: Prefix across proofs. In every eager table, two reruns that agree
  below `j` have the same hash input at `j`, whichever proofs sit there.
- (B) `eagerTablePosMult`: `HashMult S d` gives `PosMult` for every table in the eager table's
  support.

## New hypotheses

All three are defined in `StarSharp/Defs.lean`. The full list of modelling choices is in
`PLAN-SHARP.md` §8.

1. **`HashMult S d`: the multiplicity.** It is the hypothesis of (X′) and (C′): for every hash
   input `h`, `{i | ∃ o, hashOf i o = h}` has at most `d` elements.
   - It is a property of how the setting encodes hash inputs, not a cryptographic assumption.
   - It quantifies over all outputs `o`, so it can be checked from the encoding alone.
   - It always holds for `d = m` (`hashMultCard`), so (X′) and (C′) generalize (X) and (C).
2. **`PosMult T idx d`: the table form.** It is the hypothesis of (T′) only. The bridge
   `eagerTablePosMult` derives it from `HashMult` for every table in the eager table's support, so
   it is not a hypothesis of any top theorem about the extractor.
3. **`AnnexData.RangeStmtEntryInj A`: new, annex only, STRUCTURAL.** It states
   `A.stmtR e o = A.stmtR e' o' → e = e'`: two range statements, of any outputs, are equal only
   for the same entry.
   - It is a property of the annex encoding, not a cryptographic assumption.
   - It belongs to the matching-statements link, alongside `hashIn_inj` (CD-6, RP-7).
   - **Justification (RP-7):** the range statement includes the plugin index, and RP-7 proves
     the range challenge input injective in it.
   - A weaker form would suffice: distinct entries never share a range hash input
     `(stmtR e o, firstMsg …)`. The statement-level form is the one RP-7 gives.

## How

The proof follows the hand proof in `PLAN-SHARP.md` §4.

1. **The bridge (P1).** Fix a position `j`, a centre `c` and a table `F` of the eager table. Every
   proof that sits at `j` in some rerun `F (update c j x)` has the same hash input, namely the
   `j`-th fresh input. This holds by `lockstep`, the Prefix argument of `../star`, applied across
   two proofs. So by `HashMult` at most `d` proofs sit at `j` (`PosMult`).
2. **The counting (P2).** `../star`'s `avg_fail_le` and `avg_cost_le` are per proof and position.
   Here the sum over the proofs moves inside the fibre `{update c j x : x}`, using
   `sum_sum_update`. Only the at most `d` proofs of `PosMult` contribute there, so each position
   costs at most `d/N` in success and `d` in expected look-ups.
3. **The table lemma (P3).** The union bound and the per-centre cost bound of `../star`'s
   `tableStar_success` and `tableStar_cost` are regrouped by position.
4. **The lift (P4).** This is `../star`'s assembly, with one change. The bridge gives `PosMult`
   only on the support of the eager table, so the per-table bounds are integrated almost
   everywhere (`lintegral_mono_ae` with `ae_evalDist_of_forall_mem_support`).
5. **The annex (P5).** It follows from the tagged hash inputs and `RangeStmtEntryInj`.

## Layout

| Module | Contents |
| --- | --- |
| `StarSharp/Defs.lean` (S.0) | `HashMult`, `PosMult`, `AnnexData.RangeStmtEntryInj` (frozen) |
| `StarSharp/Statements.lean` (S.1) | (T′), (P₂), (B), (M), (X′), (C′) statements (frozen) |
| `StarSharp/Instance/Statements.lean` (S.2) | the annex statements (frozen) |
| `StarSharp/Bridge.lean` (S.3, P1) | `hashMultCard` (M), `eagerTablePrefix` (P₂), `eagerTablePosMult` (B) |
| `StarSharp/Count.lean` (S.4, P2) | `card_filter_univ_eq_ncard`, `fibre_fail_le`, `fibre_cost_le`, `sum_fail_mult_le`, `sum_cost_mult_le`, `avg_fail_mult_le`, `avg_cost_mult_le` |
| `StarSharp/Success.lean` (S.5, P3) | `tableStar_success_sharp` |
| `StarSharp/Cost.lean` (S.6, P3) | `tableStar_cost_sharp` |
| `StarSharp/Table.lean` (S.7, P3) | **`starTableSharp`** (T′) |
| `StarSharp/Main.lean` (S.8, P4) | `tableRun_success_sharp`, `expectedCalls_tableRun_le_sharp`, **`starExtractionSharp`** (X′), **`starExtractorCostSharp`** (C′) |
| `StarSharp/Instance/Annex.lean` (S.9, P5) | `annex_hashOf_zero`, `annex_hashOf_succ`, **`annexHashMult`**, **`annexStarExtractionSharp`**, **`annexStarExtractorCostSharp`** |
| `scripts/check-star-sharp.sh`, `scripts/AxiomAuditStarSharp.lean`, `scripts/tops-star-sharp.txt` | the gate, the axiom audit, the top theorems |
| `PLAN-SHARP.md` | plan, check of the hand proof, reuse, risks, new hypotheses and modelling choices |

## Decisions

- **A sibling Lake project.** It requires `../star` by path, as `lean/agm` does, so every file of
  `../star` stays byte-identical. The modules are `StarSharp.*`; the declarations are in namespace
  `Star`.
- **One new hypothesis, in the annex only.** It is `RangeStmtEntryInj`: a structural property of
  the encoding, next to `hashIn_inj` (CD-6, RP-7), not a cryptographic assumption. `HashMult` is
  the generic hypothesis of (X′) and (C′); it holds for `d = m`. See `PLAN-SHARP.md` §8.
- **Size limits.** Each Lean file has at most 250 lines and elaborates in at most 60 s.
- **No escape hatches.** No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe` or `opaque`.
- **Local only.** Commits are local and never pushed.

## Pins

The pins are those of `../star`, through the path dependency: Lean `v4.36.0`, VCV-io `main` at
`1527575657c5805f3cbe75c5ebd9e177825f90bb`, mathlib `v4.36.0`. `lake-manifest.json` lists the same
revisions as `../star/lake-manifest.json`, plus `star` itself (by path). Do not run `lake update`.

## Build and check

    CAP="<scratchpad>/capped 12" scripts/check-star-sharp.sh    # FRESH=1 to rebuild StarSharp

`.lake/packages` must hold the pinned packages, for example as a symlink to an existing checkout's
`.lake/packages`. `GIT_ALLOW_PROTOCOL=file` keeps Lake offline.

The gate checks:
- headers and the 250-line cap;
- the escape-hatch scan;
- one `lake build` per `StarSharp` module, each within 60 s, with `LEAN_NUM_THREADS=2`;
- the axiom audit over every `StarSharp.*` declaration, plus `#print axioms` of
  `scripts/tops-star-sharp.txt`.

Exit 0: all proved. Exit 3: passed with tops pending. Exit 1: failure.

Result of one run at the final commit (the module timings vary slightly from run to run):

    == 0. headers and size (max 250 lines)
    == 1. scan
    == 2. per-module build (limit 60s, LEAN_NUM_THREADS=2)
       11 modules; slowest: 2.9 StarSharp.Main ok
    == 3. axiom audit
       axiom audit: 37 declarations, none depends on an axiom other than propext, Classical.choice, Quot.sound
    OK: star-sharp check

Every top theorem of `scripts/tops-star-sharp.txt` prints
`[propext, Classical.choice, Quot.sound]` in `.build/axioms.log`.
