-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixInstall
import DeviceBinding.SharpMixInstall
import DeviceBinding.PSMultiFixedNonce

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
  let bbs ← transitiveConstants env [``BbsShows.Mixed.Installation.program]
  logInfo m!"checked bbs {bbs.toList.length} constants"
  requireReach bbs [``BbsShows.Mixed.Installation.eligible, ``BbsShows.Mixed.Installation.packet, ``BbsShows.Mixed.reporter, ``BbsShows.simulate, ``MultiUser.Tree.client]
  forbid bbs [``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x, ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.Honest.Online.signer, ``MultiUser.Tree.play, ``MultiUser.pending, ``MultiUser.entitled, ``BbsShows.Mixed.data, ``BbsShows.Mixed.front, ``BbsShows.Mixed.good, ``BbsShows.Mixed.world, ``BbsShows.Mixed.sign]
  let sharp ← transitiveConstants env [``DateComparison.Six.Sharp.fromPublic]
  logInfo m!"checked sharp {sharp.toList.length} constants"
  requireReach sharp [``DateComparison.Six.Sharp.publicHash, ``DeviceBinding.SharpVec.WithPm.Mixed.reporter, ``DeviceBinding.SharpVec.WithPm.Mixed.prepare, ``DeviceBinding.SharpVec.WithPm.OnePass.simulate]
  forbid sharp [``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x, ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.Honest.Online.signer, ``MultiUser.Tree.play, ``MultiUser.pending, ``MultiUser.entitled, ``DateComparison.Six.Sharp.install, ``DateComparison.Six.Sharp.holder, ``DeviceBinding.SharpVec.WithPm.Mixed.sign, ``DeviceBinding.SharpVec.WithPm.Mixed.world]
  logInfo "PASS dependency audit"
#print BbsShows.Mixed.Installation.program
#print BbsShows.Mixed.Installation.packet
#print DateComparison.Six.Sharp.fromPublic
