-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.BbsScore
import Holders.Six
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
open Socket.Credential.MultiUser

private def checkAxioms (env : Environment) : CommandElabM Unit := do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[idx.toNat]!
    unless (`Holders).isPrefixOf md do continue
    modules := modules.insert md
    count := count + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "disallowed axiom {ax} in {name}"
  if modules.toList.length != 11 then throwError "expected eleven modules, saw {modules.toList}"
  if count == 0 then throwError "empty audit"
  logInfo m!"PASS {count} declarations in {modules.toList.length} refinement modules with {allowed}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  checkAxioms env
  for root in [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.afterInterleavedSampled, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.afterInterleavedSampledSplit,
       ``DateComparison.Six.Sharp.Group.afterInterleavedSixSampled,
       ``DateComparison.Six.Sharp.Group.afterInterleavedSixSampledSplit] do
    let keyed ← transitiveConstants env [root]
    logInfo m!"checking {root} over {keyed.toList.length} declarations"
    requireReach keyed [``DatePm.qualified, ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure, ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.comparison, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.transfer, ``DeviceBinding.SharpVec.WithPm.credential, ``DeviceBinding.SharpVec.WithPm.family]
    requireReach keyed [``DeviceBinding.SharpVec.WithPm.Mixed.Group.prepare, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.plan, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.startBatch, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.commit,
       ``DeviceBinding.SharpVec.WithPm.OnePass.simulate]
    forbid keyed [``DeviceBinding.SharpVec.WithPm.Mixed.afterInterleaved, ``BbsShows.Mixed.afterInterleaved, ``HonestShows.Multi.afterInterleaved256, ``PSDate.Config.signer, ``BbsDraw.signer]
    requireReach keyed [``DeviceBinding.SharpVec.WithPm.Mixed.Group.afterInterleaved,
      ``DeviceBinding.SharpVec.Honest.Online.Registration.sampled,
      ``DeviceBinding.SharpVec.Honest.Online.keys, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.program, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.same_trial,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.bundled_law, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.average_bound, ``IssuerDraw.original, ``IssuerDraw.timed_le,
      ``IssuerDraw.observed_le, ``IssuerDraw.runs]
    if root == ``DateComparison.Six.Sharp.Group.afterInterleavedSixSampledSplit ||
       root == ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.afterInterleavedSampledSplit then
      requireReach keyed [``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.provider_le, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.separate_law, ``provider_iff, ``five_tests,
        ``PairForgery, ``OpeningConflict, ``DateException, ``IssuerException, ``NumeratorException]
    if root == ``DateComparison.Six.Sharp.Group.afterInterleavedSixSampledSplit ||
       root == ``DateComparison.Six.Sharp.Group.afterInterleavedSixSampled then
      requireReach keyed [``DateComparison.Six.Sharp.Group.fromPublic, ``DateComparison.Six.Sharp.registration,
        ``DeviceBinding.SharpVec.Honest.Online.Registration.setup, ``DateComparison.Six.Sharp.seeds,
        ``DateComparison.Six.Sharp.Group.same_reporter]
  let fixture ← transitiveConstants env [``DateComparison.Six.Sharp.Group.sampled_feasible, ``DateComparison.Six.Sharp.Group.twoSlots]
  requireReach fixture [``DateComparison.Six.Sharp.Group.twoFeasible, ``DatePm.Ordered.twoFeasible, ``DateComparison.Six.Sharp.Group.both_registered,
    ``DeviceBinding.SharpVec.WithPm.Mixed.Group.registration, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.same_key, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.atomic, ``MultiUser.Port.first]
  logInfo "PASS registered pair and atomic compiled play"
  for root in [``DeviceBinding.SharpVec.WithPm.Mixed.Group.reporter, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.program,
      ``DateComparison.Six.Sharp.Group.fromPublic,``DateComparison.Six.Sharp.Group.sampleReporter] do
    let actual ← transitiveConstants env [root]
    logInfo m!"checking public {root} over {actual.toList.length} declarations"
    requireReach actual [``DeviceBinding.SharpVec.WithPm.Mixed.client,``DeviceBinding.SharpVec.WithPm.Mixed.Group.reporter,
      ``DeviceBinding.SharpVec.WithPm.Mixed.Group.prepare,``DeviceBinding.SharpVec.WithPm.Mixed.Group.commit,``DeviceBinding.SharpVec.WithPm.OnePass.simulate]
    forbid actual [``MultiUser.Vault, ``MultiUser.latent, ``MultiUser.pending, ``MultiUser.entitled,
      ``MultiUser.Tree.reply, ``MultiUser.Tree.play, ``Pair.onlineTrial, ``PSDate.Config.signer,
      ``PS.sign, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue,
      ``DeviceBinding.SharpVec.Honest.Online.signer, ``DeviceBinding.SharpVec.Honest.Online.challenge,
      ``DeviceBinding.SharpVec.Honest.Online.keys, ``DeviceBinding.SharpVec.Honest.Online.Registration.sampled,
      ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x,
      ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey,
      ``DeviceBinding.AcceptedTranscript.ConfiguredBbsSigningKey.scalar,
      ``BbsShows.Mixed.install, ``DateComparison.Six.Sharp.install,
      ``DeviceBinding.SharpVec.WithPm.Mixed.sign, ``BbsShows.Mixed.sign]
  logInfo "PASS grouped keyed dependency and public-client exclusions"

#check DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.afterInterleavedSampled
#check DeviceBinding.SharpVec.WithPm.Mixed.Group.Drawn.afterInterleavedSampledSplit
#check DateComparison.Six.Sharp.Group.afterInterleavedSixSampled
#check DateComparison.Six.Sharp.Group.afterInterleavedSixSampledSplit
#check DateComparison.Six.Sharp.Group.same_sampled
#check DateComparison.Six.Sharp.Group.sampled_feasible
#check DateComparison.Six.Sharp.Group.twoSlots
