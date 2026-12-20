-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixSix
import DeviceBinding.SharpMixEligible
import DeviceBinding.BbsMixPrice
import DeviceBinding.BbsMixExample
import DeviceBinding.PSMultiUnfiltered
import DeviceBinding.PSMultiFixedNonce
import DeviceBinding.PSMultiRecording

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
  let ps ← transitiveConstants env [``HonestShows.Multi.afterInterleaved256]
  logInfo m!"checked ps {ps.toList.length} constants"
  requireReach ps [``DatePm.qualified, ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure, ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled, ``PSDate.Config.signer, ``HonestShows.Multi.conditional, ``HonestShows.Multi.draw_law, ``HonestShows.Multi.terminal, ``PSDatePm.Config.familyPart, ``PSDatePm.Config.credentialPart]
  forbid ps [``BbsShows.Mixed.afterInterleaved, ``DateComparison.Six.Sharp.afterInterleavedSix, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue]
  let bbs ← transitiveConstants env [``BbsShows.Mixed.afterInterleaved]
  logInfo m!"checked bbs {bbs.toList.length} constants"
  requireReach bbs [``DatePm.qualified, ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure, ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled, ``BbsDraw.signer, ``BbsShows.Mixed.comparison, ``BbsShows.Mixed.transfer, ``BbsDatePm.Config.familyPart, ``BbsDatePm.Config.credentialPart]
  forbid bbs [``HonestShows.Multi.afterInterleaved256, ``DateComparison.Six.Sharp.afterInterleavedSix, ``PSDate.Config.signer, ``DeviceBinding.SharpVec.Honest.issue]
  let keyed ← transitiveConstants env [``DateComparison.Six.Sharp.afterInterleavedSix]
  logInfo m!"checked keyed {keyed.toList.length} constants"
  requireReach keyed [``DatePm.qualified, ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure, ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.WithPm.Mixed.comparison, ``DeviceBinding.SharpVec.WithPm.Mixed.transfer, ``DeviceBinding.SharpVec.WithPm.credential, ``DeviceBinding.SharpVec.WithPm.family]
  forbid keyed [``BbsShows.Mixed.afterInterleaved, ``HonestShows.Multi.afterInterleaved256, ``PSDate.Config.signer, ``BbsDraw.signer]
  let delay ← transitiveConstants env [``HonestShows.Multi.delayed_trial]
  requireReach delay [``HonestShows.Multi.exact_delay, ``HonestShows.Multi.draw_law, ``MultiUser.Tree.deferred]
  logInfo "PASS dependency audit"
