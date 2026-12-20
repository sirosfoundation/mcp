-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixClaims
import DeviceBinding.SharpMixEnrollment
import DeviceBinding.BbsMixPrice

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
  let client ← transitiveConstants env [``DeviceBinding.SharpVec.WithPm.Mixed.reporter]
  logInfo m!"checked client {client.toList.length} constants"
  requireReach client [``DeviceBinding.SharpVec.WithPm.Mixed.client, ``DeviceBinding.SharpVec.WithPm.Mixed.sim, ``DeviceBinding.SharpVec.WithPm.Mixed.prepare, ``DeviceBinding.SharpVec.WithPm.Mixed.observe, ``DeviceBinding.SharpVec.WithPm.OnePass.simulate, ``DeviceBinding.SharpVec.WithPm.afterClient, ``MultiUser.Port.act, ``Socket.Credential.Blocks.attempts]
  forbid client [``DeviceBinding.SharpVec.WithPm.Mixed.sign, ``DeviceBinding.SharpVec.WithPm.Mixed.live, ``DeviceBinding.SharpVec.WithPm.Mixed.execute, ``DeviceBinding.SharpVec.WithPm.Mixed.world, ``DeviceBinding.SharpVec.WithPm.Mixed.rows, ``DeviceBinding.SharpVec.WithPm.Mixed.before, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.Honest.Online.signer, ``DeviceBinding.SharpVec.Honest.Online.challenge, ``DeviceBinding.SharpVec.WithPm.Exposure.actual, ``MultiUser.Tree.play, ``MultiUser.pending, ``MultiUser.entitled, ``DateComparison.Six.Sharp.holder, ``BbsDraw.signer]
  let ordinary ← transitiveConstants env [``DeviceBinding.SharpVec.WithPm.Mixed.original]
  logInfo m!"checked ordinary {ordinary.toList.length} constants"
  requireReach ordinary [``DeviceBinding.SharpVec.WithPm.Mixed.execute, ``DeviceBinding.SharpVec.WithPm.Mixed.prepare, ``DeviceBinding.SharpVec.WithPm.Mixed.observe, ``DeviceBinding.SharpVec.WithPm.Mixed.rows, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.WithPm.Exposure.actual, ``MultiUser.Tree.play, ``MultiUser.Port.act, ``Socket.Credential.Blocks.original]
  forbid ordinary [``DeviceBinding.SharpVec.WithPm.Mixed.reporter, ``MultiUser.pending, ``DeviceBinding.SharpVec.WithPm.OnePass.simulate, ``Socket.Credential.Blocks.attempts, ``DateComparison.Six.Sharp.holder]
  logInfo "PASS dependency audit"
#print DeviceBinding.SharpVec.WithPm.Mixed.reporter
#print DeviceBinding.SharpVec.WithPm.Mixed.sim
#print DeviceBinding.SharpVec.WithPm.Mixed.prepare
#print DeviceBinding.SharpVec.WithPm.Mixed.observe
