-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiUnfiltered
import DeviceBinding.PSMultiFixedNonce
import DeviceBinding.PSMultiRecording
import DeviceBinding.BbsShowResources
import DeviceBinding.BbsFamilyRecovery
import DeviceBinding.PSFamilyRecovery

/-! Inspect the proof dependencies and the client interfaces separately.
The dependency walk covers types and bodies. The checks concern the
named constants. They complement review of the public inputs. -/
open Lean Elab Command DeviceBinding Socket.Credential
set_option maxHeartbeats 35000000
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

open HonestShows.Multi
open Socket.Credential.MultiUser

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
  let real ← transitiveConstants env [``HonestShows.Multi.original]
  requireReach real [``HonestShows.Multi.start, ``HonestShows.Multi.execute, ``MultiUser.Tree.play,
    ``MultiUser.Tree.reply, ``PS.sign, ``TripleProfile.Swap.Held.holder, ``TripleReplay.replay,
    ``MultiUser.Port.act, ``MultiUser.entitled, ``Pair.Service.ordinary, ``UnfAdv.phase2]
  forbid real [``UnfAdv.phase1, ``HonestShowGate.auxiliary, ``HonestShows.Multi.issuerClient,
    ``FirstAccepting.extract, ``HonestShows.Multi.exposure]
  logInfo "PASS separate client and unfiltered execution"
#print DeviceBinding.HonestShows.Multi.issuerClient
#print DeviceBinding.HonestShows.Multi.simulate
#print DeviceBinding.HonestShows.Multi.finish
