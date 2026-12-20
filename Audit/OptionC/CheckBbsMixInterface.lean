-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixPrice
import DeviceBinding.SharpMixClaims

/-! Inspect the proof dependencies and the client interfaces separately.
The dependency walk covers types and bodies. The checks concern the
named constants. They complement review of the public inputs. -/
open Lean Elab Command DeviceBinding Socket.Credential
set_option maxHeartbeats 52000000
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


#eval show CommandElabM Unit from do
  let env ← getEnv
  let client ← transitiveConstants env [``BbsShows.Mixed.reporter]
  logInfo m!"checked client {client.toList.length} constants"
  requireReach client [``BbsShows.Mixed.proceed, ``BbsShows.Mixed.publicShow, ``BbsShows.Mixed.finish, ``BbsShows.simulate, ``BbsShows.fromReply, ``BbsShows.auxiliary, ``BbsShows.read, ``MultiUser.Tree.client, ``MultiUser.Tree.extra, ``MultiUser.Port.act, ``UnfAdv.phase2, ``FirstAccepting.extract]
  forbid client [``BbsShows.Mixed.sign, ``BbsShows.Mixed.execute, ``BbsShows.Mixed.resume, ``BbsShows.Mixed.world, ``BbsShows.Mixed.before, ``BbsShows.attempt, ``BbsShows.enroll, ``BbsDraw.signer, ``MultiUser.pending, ``MultiUser.Tree.play, ``MultiUser.entitled, ``UnfAdv.phase1, ``Pair.onlineTrial, ``BbsVectorPrivacy.rawLocalSim]
  let ordinary ← transitiveConstants env [``BbsShows.Mixed.submitted]
  logInfo m!"checked ordinary {ordinary.toList.length} constants"
  requireReach ordinary [``BbsShows.Mixed.execute, ``BbsShows.Mixed.sign, ``BbsShows.attempt, ``MultiUser.Tree.play, ``MultiUser.entitled, ``MultiUser.Port.act, ``UnfAdv.phase2, ``Pair.Service.ordinary]
  forbid ordinary [``BbsShows.Mixed.reporter, ``MultiUser.pending, ``BbsShows.simulate, ``BbsShows.auxiliary, ``UnfAdv.phase1, ``FirstAccepting.extract, ``BbsShows.Mixed.before]
  logInfo "PASS dependency audit"
#print BbsShows.Mixed.reporter
#print BbsShows.Mixed.proceed
#print BbsShows.Mixed.publicShow
#print BbsShows.Mixed.finish
