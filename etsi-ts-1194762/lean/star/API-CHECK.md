# API check against the pinned VCV-io commit

VCV-io `main` at `1527575657c5805f3cbe75c5ebd9e177825f90bb` (2026-11-29, "docs(simsemantics):
explain writer invariants on accumulated logs (#1252)"), Lean `v4.36.0`, Mathlib `fc4f59e`
(`v4.36.0`). Paths are relative to the VCV-io checkout (`.lake/packages/VCVio`). Every name below
was read in that source; the definitions of `Star/` that use them type-check against it.

Status: **confirmed** (same name, same shape), **renamed** (the draft's name no longer exists;
the replacement has the same meaning), or **used** (a further name the bodies use).

## Rewinding

| Name (draft / plan) | Status | Where | Note |
|---|---|---|---|
| `Rewinding.ResetPolicy` | confirmed | `VCVio/CryptoFoundations/Rewinding/Basic.lean:44` | `ResetPolicy init impl`, with `World`, `Cursor`, `answer` and the laws `faithful_coins`, `grows`, `frozen`, `commute` |
| `Rewinding.ResetPolicy.attempt` | confirmed | `Rewinding/Basic.lean:113` | `(run : Q → OracleComp spec α) (alg : OracleComp (unifSpec + rerunSpec Q α) β) : ProbComp (β × ℕ)` |
| `Rewinding.rerunSpec` | confirmed | `Rewinding/Basic.lean:91` | `abbrev rerunSpec (Q α) := Q →ₒ α` |
| `Rewinding.ResetPolicy.rerun` | used | `Rewinding/Basic.lean:104` | a rerun query `q` runs `simulateQ P.answer (run q)` from `(world, P.begin)`: the world is kept, the cursor restarts, the count goes up by one |
| `Rewinding.coins`, `Rewinding.counted` | used | `Rewinding/Basic.lean:32`, `:94` | the algorithm's own fresh coins; a table answered with a run counter (used by `tableStar`) |
| `Rewinding.expectedCalls` | used (Phase 3/4) | `Rewinding/Basic.lean:122` | VCV-io's expected counter; `expRuns` is our approved `tsum` form of the same quantity |
| `Rewinding.fixedTape` | confirmed | `Rewinding/FixedTape.lean:144` | `ResetPolicy (pure ()) (coins (S := Unit))`, so `spec = unifSpec`: per-size tape streams, cursor `fun _ => 0` at each rerun |
| `Rewinding.ResetPolicy.eagerTable` | confirmed | `Rewinding/Eager.lean:239` | `[Finite Q] : ProbComp (Q → α)` |
| `Rewinding.ResetPolicy.attempt_eagerTable` | confirmed | `Rewinding/Eager.lean:260` | `P.attempt run alg =ᵈ do let f ← P.eagerTable run; (simulateQ (coins (S := ℕ) + counted f) alg).run 0` |
| `Rewinding.ResetPolicy.eagerTable_proj_eq_of_key_eq` | confirmed | `Rewinding/Eager.lean:289` | needs `run q = pre (key q) >>= post` syntactically, see the Phase 2 risks in the report |
| `Rewinding.ResetPolicy.eagerTable_settled` | used (Phase 4) | `Rewinding/Eager.lean:274` | each table in the support is one settled world |
| `Rewinding.thresholdChildren` | confirmed | `Rewinding/ThresholdRound.lean:46` | generic over a monad; aborts after a failing first child |
| `Rewinding.collectChildren` | used | `Rewinding/ThresholdRound.lean:31` | the without-replacement loop; `starCore`'s pool round is `collectChildren` with target `1` |
| threshold lemmas | confirmed | `Rewinding/ThresholdRound.lean`: `length_collectChildren_le` :94, `sound_collectChildren` :147, `collectChildren_counted` :253, `thresholdRound_counted` :298, `prEvent_drawUntil_enough` :343, `prEvent_thresholdRound` :356, `thresholdRound_success` :414, `expectedCalls_thresholdRound` :430; `Rewinding/ThresholdFinder.lean`: `expectedCalls_thresholdFinder` :96, `thresholdFinder_success_scaled` :118, `isTreeFinder_thresholdFinder` :190; `Rewinding/BlockRound.lean`: `thresholdChildren_eq_blockChildren` :51 | `collectChildren_counted` and the `thresholdRound_*` lemmas are stated for VCV-io's Boolean `acceptanceChild` on `rerunSpec C Bool`, not for a general child |
| `Rewinding.ResetPolicy.chargedAttempt` | confirmed | `Rewinding/Cost.lean:262` | for the deferred (Q) |
| `WorstCaseCostBound` | confirmed | `VCVio/OracleComp/QueryTracking/CostModel.lean:102` | root namespace, `OracleComp` section |

## Oracle and Fiat–Shamir

| Name (draft / plan) | Status | Where | Note |
|---|---|---|---|
| `FiatShamir.Fork.wrappedSpec` | confirmed | `VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean:129` | `unifSpec + (Unit →ₒ Chal)` |
| `FiatShamir.Fork.unifFwd` | **renamed** → `FiatShamir.Fork.unifForward` | `FiatShamir/Sigma/Fork.lean:183` | same handler: forwards a uniform query to `Sum.inl`, state unchanged |
| `FiatShamir.Fork.simSt` (Jx) | **renamed** → `FiatShamir.Fork.SimState` | `FiatShamir/Sigma/Fork.lean:133` | `(M × Commit →ₒ Chal).QueryCache × List (M × Commit)` |
| `FiatShamir.Fork.roImpl` | confirmed | `FiatShamir/Sigma/Fork.lean:190` | hit: cached answer; miss: one `Sum.inr ()` query, cached, input appended to the log |
| `IsUniformSpec`, `IsUniformSpec.ofFintypeInhabited` | **renamed** → `OracleSpec.UniformAnswerMeasure`, `UniformAnswerMeasure.ofFiniteNonempty` | `VCVio/OracleComp/EvalDist/AnswerMeasure.lean:83`, `:110` | uniform answers on finite nonempty ranges; the sum gets its instance from `UniformAnswerMeasure.add` (`:186`). Migration table: `docs/agents/probability-migration.md` |
| `Pr[p \| mx]`, `Pr[= x \| mx]` | **renamed** (notation removed) → `Pr{let x ← mx}[p x]`, `Pr{let y ← mx}[y = x]` | `VCVio/EvalDist/ProbabilityNotation.lean:36` | same value (`prEvent`); `docs/agents/probability-migration.md` |
| `IsQueryBoundP` | confirmed | `VCVio/OracleComp/QueryTracking/QueryBound/Basic.lean:230` | `(oa) (p : ι → Prop) [DecidablePred p] (n)` |
| `SampleableType`, `$ᵗ` | confirmed | `VCVio/OracleComp/Constructions/SampleableType/Basic.lean:51`, `:65` | `$ᵗ (Fin n → α)` by `instSampleableTypeFinFunc` (`:279`) |
| `FiatShamir.challengeSpaceInv` | confirmed | `VCVio/CryptoFoundations/FiatShamir/QueryBounds.lean:133` | not used by the drafts |
| `OracleSpec.seededOracle`, `QuerySeed`, `generateSeed` | confirmed | `VCVio/OracleComp/QueryTracking/SeededOracle.lean:167`; `QueryTracking/Structures.lean:924`; `Constructions/GenerateSeed.lean:31` | `evalDist_liftComp_generateSeed_bind_simulateQ_run'` (`SeededOracle.lean:263`): a uniformly generated seed answers like fresh queries; `IsQueryBoundP.simulateQ_run_withPregen` (`:127`). Candidate route for (F) |
| `OracleComp.liftComp` | used | `VCVio/OracleComp/Coercions/SubSpec/Basic.lean:181` | lifts the centre draw into `unifSpec + rerunSpec …` |

## Uniform choice from a finite set, without replacement

- `$ s` (`HasUniformSelect`, `VCVio/OracleComp/ProbComp/Basic.lean:139`) selects from a collection
  in `OptionT ProbComp`, failing on an empty one; `prEvent_uniformSelectFinset`
  (`Constructions/UniformSelectMeasure.lean:72`) gives its law on a `Finset`.
- Without replacement, VCV-io draws an *index* `$[0..n]` into a `List` and erases it: `ProbComp.drawUntil`
  (`Constructions/WithoutReplacement/Basic.lean:94`) and `Rewinding.collectChildren` (above), with
  the draw-count law `lintegral_evalDist_length_drawUntil` (`:302`), `countP_of_mem_support_drawUntil`
  (`:234`) and the bound `NegHypergeom.expectedDraws_resample_le`
  (`ToMathlib/Probability/NegativeHypergeometric.lean:233`): with `l` accepting values among `N`
  and one in hand, collecting `r` more takes at most `r·N/l` draws in expectation, including when the
  pool runs out. At `r = 1` this is the `N/a` bound of the plan's Pool lemma.
- Our pool is `(Finset.univ.erase (c j)).toList` (duplicate-free, `N − 1` values), drawn by
  `collectChildren` with target `1`.

## The rerun oracle under `fixedTape`

`ResetPolicy.attempt P run alg` answers `alg`'s `rerunSpec Q α` query `q` by
`P.rerun run q`: `(simulateQ P.answer (run q)).run (world, P.begin)`, keeping the new world and
adding one to the run count. For `fixedTape`, `spec = unifSpec`, so `run : Q → OracleComp unifSpec α`
and every coin of `run q` is read from the frozen tape (one stream per coin size, cursor reset at
each rerun). `posRun S P q : (Fin (q + m) → Chal) → OracleComp unifSpec (RunOut m q Out)` has
exactly this type: its coins are the prover's coins, answered from the tape, and the challenge
answers come from the vector, not from an oracle. `alg`'s own `unifSpec` coins (the centre and the
pool draws) come from `coins`, fresh and not frozen.
