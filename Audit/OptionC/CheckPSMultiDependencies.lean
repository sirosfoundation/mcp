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
  for root in [``HonestShows.Multi.afterInterleaved, ``HonestShows.Multi.afterInterleaved256, ``HonestShows.Multi.unsupported_all, ``HonestShows.Multi.recorded] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``HonestShows.Multi.afterInterleaved, ``HonestShows.Multi.original_law, ``HonestShows.Multi.recover, ``HonestShows.Multi.miss, ``HonestShows.Multi.unsupported,
      ``HonestShows.Multi.separate, ``HonestShows.Multi.exposure, ``HonestShows.Multi.calls,
      ``HonestShows.Multi.executions, ``HonestShows.Multi.terminal,
      ``HonestShows.Multi.reports_eq, ``Pair.pedAdv_eq_messageBinding,
      ``HonestShows.family, ``PSDatePm.Config.familyPart, ``DatePm.qualified,
      ``HonestShows.credential, ``PSDatePm.Config.credentialPart, ``PSDatePm.Config.wiringPart,
      ``PSDatePm.Family.core_sound, ``TripleAttribution.ByIssuer.setting,
      ``TripleAttribution.Slot.issued, ``PSDatePm.Config.decoded,
      ``Pair.Service.recovery, ``Pair.Service.to_ordinary, ``Pair.Service.cost,
      ``Pair.ReplayRecord.of_explanation, ``Pair.phase2_missing, ``Pair.onlineForge,
      ``Pair.onlineTrial, ``Pair.IsForgery, ``PSDate.Config.signer, ``PS.sign,
      ``HonestShowGate.single, ``PSDatePm.Config.bound_prior,
      ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.exposure,
      ``MultiUser.Tree.deferred, ``MultiUser.Tree.projection, ``MultiUser.Tree.calls,
      ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Tree.history,
      ``MultiUser.project, ``HonestShows.Multi.conditional, ``HonestShows.Multi.real_score]
    forbid proof [``HonestShows.afterShows, ``HonestShows.afterShows256, ``HonestShows.entitled,
      ``Pair.Service.attribution, ``Pair.cut_law, ``Pair.Service.signature, ``Pair.onlineJointPublic,
      ``BbsShows.afterShows, ``BbsDatePm.Config.qualifiedRecovery, ``BbsDraw.signer,
      ``Socket.Credential.Bbs.coreOnly, ``PSDatePm.Config.qualifiedRecovery,
      ``BbsVectorPrivacy.rawLocalSim]
  let concrete ← transitiveConstants env [``HonestShows.Multi.afterInterleaved256]
  requireReach concrete [``HonestShows.Multi.price256_le, ``DateComparison.Six.packed_injective]
  let deferred ← transitiveConstants env [``HonestShows.Multi.delayed_trial]
  requireReach deferred [``HonestShows.Multi.exact_delay, ``MultiUser.Tree.deferred, ``MultiUser.Tree.projection,
    ``HonestShows.Multi.draw_law, ``MultiUser.revealSlot]
  forbid deferred [``HonestShowGate.single, ``HonestShows.afterShows]
  logInfo "PASS mixed PS recovery, reader, real trajectory and exact deferral"
