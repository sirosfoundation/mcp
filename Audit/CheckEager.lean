-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.BbsScore
import Verify.Example
import DeviceBinding.PSMultiUnfiltered
import DeviceBinding.PSMultiRecording
import DeviceBinding.BbsShowResources
import DeviceBinding.BbsFamilyRecovery
import DeviceBinding.PSFamilyRecovery
import DeviceBinding.PSMultiFixedNonce

/-! Inspect the proof dependencies and the client interfaces separately.
The dependency walk covers types and bodies. The checks concern the
named constants. They complement review of the public inputs. -/
open Lean Elab Command DeviceBinding Socket.Credential
set_option maxHeartbeats 120000000
set_option maxRecDepth 8192

private partial def walk (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | return
  for x in c.getUsedConstantsAsSet do walk env x

private def transitiveConstants (env : Environment) (roots : List Name) : CommandElabM NameSet := do
  let reached := ((roots.forM (walk env)).run {}).2
  for n in reached do
    unless (env.find? n).isSome do throwError "absent entry {n}"
    if n == ``sorryAx then throwError "unproved dependency"
  return reached

private def requireReach (reached : NameSet) (names : List Name) : CommandElabM Unit := do
  for n in names do
    unless reached.contains n do throwError "absent dependency {n}"
    logInfo m!"required {n}"

private def forbid (reached : NameSet) (names : List Name) : CommandElabM Unit := do
  for n in names do
    if reached.contains n then throwError "unexpected dependency {n}"
    logInfo m!"excluded {n}"

open Socket


open DeviceBinding.SharpVec.WithPm.Mixed
open HonestShows.Multi
open DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open Socket.Credential.MultiUser

private def checkAxioms (env : Environment) : CommandElabM Unit := do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[idx.toNat]!
    unless (`Holders).isPrefixOf md || (`Verify).isPrefixOf md do continue
    modules := modules.insert md
    count := count + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "disallowed axiom {ax} in {name}"
  if modules.toList.length != 23 then throwError "expected twenty-three modules, saw {modules.toList}"
  if count == 0 then throwError "empty audit"
  logInfo m!"PASS {count} declarations in {modules.toList.length} refinement modules with {allowed}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  checkAxioms env
  for root in [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.afterInterleavedSampled, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.afterInterleavedSampledSplit,
       ``DateComparison.Six.Sharp.Group.Eager.afterInterleavedSixSampled, ``DateComparison.Six.Sharp.Group.Eager.afterInterleavedSixSampledSplit] do
    let keyed ← transitiveConstants env [root]
    logInfo m!"checking {root} over {keyed.toList.length} declarations"
    requireReach keyed [``DatePm.qualified, ``MultiUser.Port.checkedAct, ``MultiUser.Port.World.roomAct,
      ``MultiUser.Tree.comparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure,
      ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled,
      ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.WithPm.credential,
      ``DeviceBinding.SharpVec.WithPm.family, ``DeviceBinding.SharpVec.WithPm.OnePass.simulate]
    requireReach keyed [``DeviceBinding.SharpVec.WithPm.Mixed.Group.prepare, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.packet, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.startBatch, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.commit,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.comparison, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.transfer, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.projection,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.act_law, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.lower, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.plan,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.check, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.check_size, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.compile_safe, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Code.run,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Instruction.compare, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Instruction.resources, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Instruction.restrictRead]
    forbid keyed [``DeviceBinding.SharpVec.WithPm.Mixed.Group.afterInterleaved, ``DeviceBinding.SharpVec.WithPm.Mixed.afterInterleaved,
      ``BbsShows.Mixed.afterInterleaved, ``HonestShows.Multi.afterInterleaved256, ``PSDate.Config.signer,
      ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.Online.Registration.sampled]
    requireReach keyed [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.afterInterleaved,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.sampled, ``DeviceBinding.SharpVec.Honest.Online.keys,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.program, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.same_trial,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.bundled_law, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.average_bound,
      ``IssuerDraw.original, ``IssuerDraw.timed_le, ``IssuerDraw.observed_le, ``IssuerDraw.runs]
    if root == ``DateComparison.Six.Sharp.Group.Eager.afterInterleavedSixSampledSplit ||
       root == ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.afterInterleavedSampledSplit then
      requireReach keyed [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.provider_le, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.separate_law,
        ``provider_iff, ``five_tests, ``PairForgery, ``OpeningConflict, ``DateException, ``IssuerException,
        ``NumeratorException]
    if root == ``DateComparison.Six.Sharp.Group.Eager.afterInterleavedSixSampledSplit ||
       root == ``DateComparison.Six.Sharp.Group.Eager.afterInterleavedSixSampled then
      requireReach keyed [``DateComparison.Six.Sharp.Group.Eager.fromPublic, ``DateComparison.Six.Sharp.registration,
        ``DeviceBinding.SharpVec.Honest.Online.Registration.setup, ``DateComparison.Six.Sharp.seeds,
        ``DateComparison.Six.Sharp.Group.Eager.same_reporter]
  let fixture ← transitiveConstants env [``DateComparison.Six.Sharp.Group.Eager.sampled_feasible]
  requireReach fixture [``DateComparison.Six.Sharp.Group.twoFeasible, ``DatePm.Ordered.twoFeasible,
    ``DateComparison.Six.Sharp.Group.both_registered, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.registration, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.same_key,
    ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.supported_check, ``DeviceBinding.SharpVec.WithPm.Show.release_exact,
    ``DeviceBinding.SharpVec.WithPm.Show.display_support, ``DeviceBinding.SharpVec.WithPm.Mixed.live,
    ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.check, ``WordReader.collect_run_cached,
    ``DeviceBinding.SharpVec.WithPm.decision]
  let tests ← transitiveConstants env [``exercise_law, ``check_support, ``exercise_budget,
      ``DateComparison.Six.Sharp.Group.twoSlots]
  requireReach tests [``WordReader.collect_run_support, ``WordReader.collect_run_cached,
    ``DeviceBinding.SharpVec.WithPm.decision, ``DeviceBinding.SharpVec.WithPm.key,
    ``DeviceBinding.SharpVec.keyedCheck, ``Code.run, ``Socket.roStep,
    ``DeviceBinding.SharpVec.WithPm.Mixed.Group.atomic, ``MultiUser.Port.first]
  logInfo "PASS two registered records with live displays and verification, atomic release and repeat tests"
  for root in [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.reporter, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.publicPlan, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.program,
      ``DateComparison.Six.Sharp.Group.Eager.fromPublic, ``DateComparison.Six.Sharp.Group.Eager.sampleReporter] do
    let actual ← transitiveConstants env [root]
    logInfo m!"checking public {root} over {actual.toList.length} declarations"
    requireReach actual [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.reporter, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.compile, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.act,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Code.verify, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Code.sign, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.lower,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.prepare, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.commit]
    forbid actual [``MultiUser.Vault, ``MultiUser.latent, ``MultiUser.pending, ``MultiUser.entitled,
      ``MultiUser.Tree.reply, ``MultiUser.Tree.play, ``Pair.onlineTrial, ``PSDate.Config.signer,
      ``PS.sign, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue,
      ``DeviceBinding.SharpVec.Honest.Online.signer, ``DeviceBinding.SharpVec.Honest.Online.challenge,
      ``DeviceBinding.SharpVec.Honest.Online.keys, ``DeviceBinding.SharpVec.Honest.Online.Registration.sampled,
      ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x,
      ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey,
      ``DeviceBinding.AcceptedTranscript.ConfiguredBbsSigningKey.scalar,
      ``BbsShows.Mixed.install, ``DateComparison.Six.Sharp.install,
      ``DeviceBinding.SharpVec.WithPm.Mixed.sign, ``BbsShows.Mixed.sign,
      ``DeviceBinding.SharpVec.keyedCheck, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.check, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.answer,
      ``DeviceBinding.SharpVec.Honest.Online.publicStep]

    forbid actual [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.trial, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Code.run, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.plan,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Instruction.render, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.sampled, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.reporter,
      ``DeviceBinding.SharpVec.WithPm.Mixed.client, ``DeviceBinding.SharpVec.WithPm.OnePass.simulate]
  logInfo "PASS eager verification, provider projection, sampled attribution and public-client exclusions"

#check DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.afterInterleavedSampled
#check DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.Drawn.afterInterleavedSampledSplit
#check DateComparison.Six.Sharp.Group.Eager.afterInterleavedSixSampled
#check DateComparison.Six.Sharp.Group.Eager.afterInterleavedSixSampledSplit
#check DateComparison.Six.Sharp.Group.Eager.same_sampled
#check DateComparison.Six.Sharp.Group.Eager.sampled_feasible
