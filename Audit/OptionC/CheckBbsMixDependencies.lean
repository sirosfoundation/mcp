-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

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
  let bbs ← transitiveConstants env [``BbsShows.Mixed.afterInterleaved]
  logInfo m!"checked bbs {bbs.toList.length} constants"
  requireReach bbs [``DatePm.qualified, ``MultiUser.Port.checked, ``MultiUser.Port.World.resources, ``MultiUser.Port.World.publicComparison, ``MultiUser.Tree.deferred, ``MultiUser.Tree.exposure, ``MultiUser.Tree.history, ``MultiUser.Port.act, ``MultiUser.Tree.play, ``MultiUser.entitled, ``MultiUser.mixture_law, ``MultiUser.model, ``MultiUser.occupied, ``BbsShows.Mixed.issued, ``BbsShows.Mixed.recover, ``BbsShows.Mixed.separate, ``BbsShows.Mixed.unsupported, ``BbsShows.Mixed.terminal, ``BbsShows.Mixed.calls, ``BbsShows.Mixed.reports_eq, ``BbsShows.Mixed.transfer, ``BbsShows.Mixed.comparison, ``BbsShows.Mixed.risk_eq, ``BbsShows.Mixed.reporter, ``BbsShows.Mixed.suffix, ``BbsShows.Mixed.refusal, ``BbsShows.Mixed.splitLaw, ``BbsShows.single, ``BbsShows.growth, ``BbsShows.publicRefusal, ``BbsShows.sample_of_success, ``BbsShows.supplied, ``BbsShows.atom, ``BbsDatePm.Config.familyPart, ``BbsDatePm.Config.wiringPart, ``BbsDatePm.Config.credentialPart, ``BbsDatePm.Config.decoded, ``BbsDraw.signer, ``Pair.Service.Report.recovery, ``Pair.Service.Report.event, ``Pair.Service.Report.split, ``Pair.ReplayRecord.of_explanation, ``Pair.Service.to_ordinary, ``Pair.Service.cost, ``Pair.pedAdv_eq_messageBinding, ``Pair.IsFailure, ``Pair.IsForgery, ``Pair.Service.Supplement.Variable.independent, ``Pair.Service.Supplement.Variable.retainLast, ``MultiUser.Tree.extra_law, ``MultiUser.Tree.projection, ``MultiUser.Tree.suffix, ``MultiUser.projectedRisk]
  forbid bbs [``BbsShows.afterShows, ``BbsShows.switch, ``BbsShows.afterExposure, ``HonestShows.Multi.afterInterleaved, ``PSDate.Config.signer]
  logInfo "PASS dependency audit"
