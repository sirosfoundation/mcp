-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.BbsScore
import Attribution.KeyedSix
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
    unless (`Attribution).isPrefixOf md do continue
    modules := modules.insert md
    count := count + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "disallowed axiom {ax} in {name}"
  if count == 0 then throwError "empty audit"
  logInfo m!"PASS {count} declarations in {modules.toList.length} refinement modules with {allowed}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  checkAxioms env
  for root in [``afterInterleavedSplit, ``DateComparison.Six.Sharp.afterInterleavedSixSplit] do
    let keyed ← transitiveConstants env [root]
    logInfo m!"checking {root} over {keyed.toList.length} declarations"
    requireReach keyed [``provider_iff, ``five_tests, ``PairForgery, ``OpeningConflict, ``DateException,
      ``IssuerException, ``NumeratorException, ``DeviceBinding.SharpVec.Keyed.FreshPair,
      ``DeviceBinding.SharpVec.Keyed.PedTest, ``Frame.Conflict, ``DatePm.qualified,
      ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred,
      ``DeviceBinding.SharpVec.WithPm.Mixed.afterInterleaved, ``DeviceBinding.SharpVec.Honest.issue]
    forbid keyed [``BbsShows.Mixed.afterInterleaved, ``HonestShows.Multi.afterInterleaved256,
      ``PSDate.Config.signer, ``PS.sign, ``BbsDraw.signer]
    if root == ``DateComparison.Six.Sharp.afterInterleavedSixSplit then
      requireReach keyed [``DateComparison.Six.Sharp.fromPublic]
  let live ← transitiveConstants env [``DateComparison.Six.Sharp.split_feasible]
  requireReach live [``DateComparison.Six.Sharp.liveDraw, ``DeviceBinding.SharpVec.WithPm.Mixed.prepare,
    ``DeviceBinding.SharpVec.WithPm.Mixed.sign, ``DeviceBinding.SharpVec.Honest.issue]
  logInfo "PASS separated keyed bound and live draw"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let pub ← transitiveConstants env [``issuerClient]
  logInfo m!"public client: {pub.toList.length} constants"
  requireReach pub [``MultiUser.Tree.client, ``MultiUser.Port.compile, ``MultiUser.Port.act,
    ``HonestShows.Multi.finish, ``HonestShowGate.auxiliary, ``PSDatePm.Config.boundAfter,
    ``TripleReplay.replay, ``Pair.Service.late, ``TripleAttribution.ByIssuer.setting,
    ``FirstAccepting.extract, ``phase2Prover, ``Pair.authOut]
  forbid pub [``HonestShowGate.enroll, ``HonestShows.service, ``HonestShows.realCall,
    ``Pair.onlineStart, ``Pair.onlineTrial, ``Pair.Service.scored, ``FreshSigner.onlinePhase,
    ``PSDate.Config.signer, ``PSDate.Config.issuedHolder, ``PS.sign, ``TripleProfile.Swap.Held.holder,
    ``BbsVectorPrivacy.IssuerSample, ``BbsVectorPrivacy.rawLocalSim,
    ``HonestShows.exposureCost, ``HonestShows.fee, ``Session.Held.ledger,
    ``HonestShows.Multi.exposure, ``HonestShows.Multi.display, ``HonestShows.Multi.start,
    ``HonestShows.Multi.execute, ``HonestShows.Multi.world, ``MultiUser.Tree.reply,
    ``MultiUser.Tree.play, ``MultiUser.entitled, ``UnfAdv.phase1]
  forbid pub [``MultiUser.pending, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue,
    ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x,
    ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey]
  let bbs ← transitiveConstants env [``BbsShows.Mixed.Installation.sampledProgram]
  logInfo m!"checked bbs {bbs.toList.length} constants"
  requireReach bbs [``BbsShows.Mixed.Installation.program, ``BbsShows.Mixed.Installation.rekey, ``BbsShows.Mixed.Installation.eligible, ``BbsShows.Mixed.Installation.packet, ``BbsShows.Mixed.reporter, ``BbsShows.simulate, ``MultiUser.Tree.client]
  forbid bbs [``PS.sign, ``PSDate.Config.signer, ``Pair.onlineTrial, ``MultiUser.Tree.reply, ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x, ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.Honest.Online.signer, ``MultiUser.Tree.play, ``MultiUser.pending, ``MultiUser.entitled, ``BbsShows.Mixed.data, ``BbsShows.Mixed.front, ``BbsShows.Mixed.good, ``BbsShows.Mixed.world, ``BbsShows.Mixed.sign]
  let sharp ← transitiveConstants env [``DateComparison.Six.Sharp.fromPublic]
  logInfo m!"checked sharp {sharp.toList.length} constants"
  requireReach sharp [``DateComparison.Six.Sharp.publicHash, ``DeviceBinding.SharpVec.WithPm.Mixed.reporter, ``DeviceBinding.SharpVec.WithPm.Mixed.prepare, ``DeviceBinding.SharpVec.WithPm.OnePass.simulate]
  forbid sharp [``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x, ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.Honest.Online.signer, ``MultiUser.Tree.play, ``MultiUser.pending, ``MultiUser.entitled, ``DateComparison.Six.Sharp.install, ``DateComparison.Six.Sharp.holder, ``DeviceBinding.SharpVec.WithPm.Mixed.sign, ``DeviceBinding.SharpVec.WithPm.Mixed.world]
  logInfo "PASS three public reporter audits"

#check DeviceBinding.SharpVec.WithPm.Mixed.provider_iff
#check DeviceBinding.SharpVec.WithPm.Mixed.afterInterleavedSplit
#check DateComparison.Six.Sharp.afterInterleavedSixSplit
#check DateComparison.Six.Sharp.split_feasible

open DeviceBinding.BbsShows.Mixed
#eval show CommandElabM Unit from do
  let env ← getEnv
  let bbs ← transitiveConstants env [``DeviceBinding.BbsShows.Mixed.afterInterleavedSampled]
  logInfo m!"checking BBS afterInterleavedSampled over {bbs.toList.length} declarations"
  requireReach bbs [``DatePm.qualified, ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure, ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled, ``BbsDraw.signer, ``BbsShows.Mixed.comparison, ``BbsShows.Mixed.transfer, ``BbsDatePm.Config.familyPart, ``BbsDatePm.Config.credentialPart]
  forbid bbs [``HonestShows.Multi.afterInterleaved256, ``DateComparison.Six.Sharp.afterInterleavedSix, ``PSDate.Config.signer, ``DeviceBinding.SharpVec.Honest.issue]
  requireReach bbs [``DeviceBinding.BbsShows.Mixed.afterInterleaved, ``afterInterleavedDraw,
    ``Installation.sampledProgram, ``Installation.program, ``Installation.rekey,
    ``AcceptedTranscript.FourWallet.Parameters.replaceIssuer,
    ``AcceptedTranscript.G9.Sampled.uniformIssuer, ``AcceptedTranscript.G9.Sampled.uniform_scalar,
    ``BbsShows.Mixed.price, ``correction, ``BbsShows.Mixed.reportTrial, ``Pair.onlineTrial,
    ``IssuerDraw.original, ``IssuerDraw.runs, ``IssuerDraw.observed_le, ``IssuerDraw.retained_le]
  let score ← transitiveConstants env [``sampledCost_eq, ``one_public_trial]
  requireReach score [``IssuerDraw.scored, ``providerScore, ``BbsShows.Mixed.reportTrial,
    ``Installation.sampledProgram, ``Pair.onlineTrial, ``BbsShows.Mixed.dateCost, ``BbsShows.Mixed.openingCost]
  let test ← transitiveConstants env [``sampled_live]
  requireReach test [``BbsShows.Mixed.liveDraw, ``BbsShows.Mixed.sign]
  logInfo "PASS BBS sampled issuer, client score and live draw"

#check DeviceBinding.BbsShows.Mixed.afterInterleavedSampled
#check BbsShows.Mixed.rebuild
#check BbsShows.Mixed.sampled_live
#check BbsShows.Mixed.example_domain
#check BbsShows.Mixed.sampledCost_eq
#check BbsShows.Mixed.one_public_trial
