-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixSix
import DeviceBinding.SharpMixEligible
import DeviceBinding.BbsMixPrice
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
  let keyed ← transitiveConstants env [``DateComparison.Six.Sharp.afterInterleavedSix]
  logInfo m!"checked keyed {keyed.toList.length} constants"
  requireReach keyed [``DatePm.qualified, ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure, ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled, ``MultiUser.mixture_law, ``MultiUser.model, ``MultiUser.occupied, ``DateComparison.Six.Sharp.seeds, ``DateComparison.Six.Sharp.key_context, ``DateComparison.Six.packed_injective, ``DeviceBinding.SharpVec.WithPm.Mixed.afterInterleaved, ``DeviceBinding.SharpVec.WithPm.Mixed.attribution, ``DeviceBinding.SharpVec.WithPm.Mixed.replay, ``DeviceBinding.SharpVec.WithPm.Mixed.separate, ``DeviceBinding.SharpVec.WithPm.Mixed.history, ``DeviceBinding.SharpVec.WithPm.Mixed.call_bound, ``DeviceBinding.SharpVec.WithPm.Mixed.terminal, ``DeviceBinding.SharpVec.WithPm.Mixed.project, ``DeviceBinding.SharpVec.WithPm.Mixed.reporter, ``DeviceBinding.SharpVec.WithPm.Mixed.comparison, ``DeviceBinding.SharpVec.WithPm.Mixed.transfer, ``DeviceBinding.SharpVec.WithPm.Mixed.win_iff, ``DeviceBinding.SharpVec.WithPm.Mixed.projection, ``DeviceBinding.SharpVec.WithPm.Mixed.next, ``DeviceBinding.SharpVec.WithPm.Mixed.exactRow, ``DeviceBinding.SharpVec.WithPm.Mixed.recorded, ``DeviceBinding.SharpVec.WithPm.Mixed.rowLaw, ``DeviceBinding.SharpVec.WithPm.Mixed.single, ``DeviceBinding.SharpVec.WithPm.Mixed.splitLaw, ``DeviceBinding.SharpVec.WithPm.Mixed.refusal, ``DeviceBinding.SharpVec.WithPm.Mixed.prepare, ``DeviceBinding.SharpVec.WithPm.Mixed.observe, ``DeviceBinding.SharpVec.WithPm.Mixed.convert, ``DeviceBinding.SharpVec.WithPm.Mixed.freshFinal, ``DeviceBinding.SharpVec.WithPm.Mixed.rows, ``DeviceBinding.SharpVec.WithPm.OnePass.single, ``DeviceBinding.SharpVec.WithPm.OnePass.simulate, ``DeviceBinding.SharpVec.WithPm.Exposure.growth, ``DeviceBinding.SharpVec.WithPm.Exposure.publicRefusal, ``DeviceBinding.SharpVec.WithPm.classify, ``DeviceBinding.SharpVec.WithPm.credentials, ``DeviceBinding.SharpVec.WithPm.wired, ``DeviceBinding.SharpVec.WithPm.family, ``DeviceBinding.SharpVec.WithPm.credential, ``DeviceBinding.SharpVec.WithPm.ProviderWin, ``DeviceBinding.SharpVec.WithPm.Residual, ``DeviceBinding.SharpVec.WithPm.Delivered, ``DeviceBinding.SharpVec.Honest.Online.challenge, ``DeviceBinding.SharpVec.Honest.Online.signer, ``DeviceBinding.SharpVec.Honest.issue, ``DeviceBinding.SharpVec.Honest.ready_of_issue, ``DeviceBinding.SharpVec.Honest.exact_entry, ``Blocks.prefix_law, ``Blocks.prefix_cost, ``Blocks.prefix_missing, ``Blocks.issuedForHolder, ``Frame.HolderFresh, ``Frame.holderPick, ``DatePm.certificate]
  forbid keyed [``DeviceBinding.SharpVec.WithPm.OnePass.afterShows, ``DeviceBinding.SharpVec.WithPm.Exposure.attribution, ``DeviceBinding.SharpVec.WithPm.OnePass.comparison, ``DateComparison.Six.Sharp.holder, ``DateComparison.Six.Sharp.afterFamilyShowsOnePass, ``BbsDraw.signer, ``BbsShows.Mixed.afterInterleaved, ``PSDate.Config.signer, ``HonestShows.Multi.afterInterleaved]
  logInfo "PASS dependency audit"
