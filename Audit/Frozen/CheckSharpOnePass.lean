-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeSix
import DeviceBinding.SharpMergeHistory
import DeviceBinding.SharpMergeState
import DeviceBinding.SharpMergeFresh
import DeviceBinding.SharpMergeAllowance

/-! Inspect the proof dependencies and the client interfaces separately.
The dependency walk covers types and bodies. The checks concern the
named constants. They complement review of the public inputs. -/
open Lean Elab Command DeviceBinding Socket.Credential
set_option maxHeartbeats 8000000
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
    unless reached.contains n do logError "absent dependency {n}"
    logInfo m!"required {n}"

private def forbid (reached : NameSet) (names : List Name) : CommandElabM Unit := do
  for n in names do
    if reached.contains n then logError "unexpected dependency {n}"
    logInfo m!"excluded {n}"

open Socket

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DeviceBinding.SharpVec.WithPm.OnePass.afterShows,
      ``DateComparison.Six.Sharp.afterFamilyShowsOnePass] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DeviceBinding.SharpVec.WithPm.OnePass.comparison,
      ``DeviceBinding.SharpVec.WithPm.OnePass.recordBound,
      ``DeviceBinding.SharpVec.WithPm.OnePass.single,
      ``DeviceBinding.SharpVec.WithPm.OnePass.blockLaw,
      ``DeviceBinding.SharpVec.WithPm.OnePass.prefixLaw,
      ``DeviceBinding.SharpVec.WithPm.OnePass.lastLaw,
      ``DeviceBinding.SharpVec.WithPm.OnePass.restore_combine,
      ``DeviceBinding.SharpVec.WithPm.OnePass.installPrefix,
      ``DeviceBinding.SharpVec.WithPm.OnePass.sameBlinding,
      ``DeviceBinding.SharpVec.WithPm.OnePass.samePrefix,
      ``DeviceBinding.SharpVec.WithPm.OnePass.marginal,
      ``DeviceBinding.SharpVec.WithPm.OnePass.oneCell,
      ``DeviceBinding.SharpVec.WithPm.OnePass.charge,
      ``DeviceBinding.SharpVec.WithPm.OnePass.offEvent,
      ``DeviceBinding.SharpVec.WithPm.OnePass.measured,
      ``DeviceBinding.SharpVec.WithPm.OnePass.fresh,
      ``DeviceBinding.SharpVec.WithPm.OnePass.simulate,
      ``DeviceBinding.SharpVec.WithPm.OnePass.restore,
      ``DeviceBinding.SharpVec.WithPm.Exposure.attribution,
      ``DeviceBinding.SharpVec.WithPm.Exposure.reportLaw,
      ``DeviceBinding.SharpVec.WithPm.Exposure.history,
      ``DeviceBinding.SharpVec.WithPm.Exposure.replay,
      ``DeviceBinding.SharpVec.WithPm.Exposure.afterComparison,
      ``DeviceBinding.SharpVec.WithPm.Exposure.publicRefusal,
      ``DeviceBinding.SharpVec.WithPm.classify,
      ``DeviceBinding.SharpVec.WithPm.ProviderWin,
      ``DeviceBinding.SharpVec.Tagged.report_law,
      ``Blocks.prefix_law,
      ``Blocks.prefix_missing,
      ``Blocks.prefix_cost,
      ``DatePm.qualified,
      ``Socket.Credential.Exposure.continuation,
      ``Session.oracle_bound,
      ``Session.observer_effect,
      ``DeviceBinding.SharpVec.WithPm.Show.clear,
      ``DeviceBinding.SharpVec.WithPm.Show.score_law]
    forbid proof [``DeviceBinding.SharpVec.WithPm.Show.tryOnce,
      ``DeviceBinding.SharpVec.WithPm.Show.prior_cost,
      ``DeviceBinding.SharpVec.WithPm.Exposure.book,
      ``DeviceBinding.SharpVec.WithPm.Exposure.simulate,
      ``DeviceBinding.SharpVec.WithPm.Exposure.resumption,
      ``DeviceBinding.SharpVec.WithPm.Exposure.single,
      ``DeviceBinding.SharpVec.WithPm.Exposure.comparison,
      ``DeviceBinding.SharpVec.WithPm.Exposure.loss,
      ``DeviceBinding.SharpVec.WithPm.Exposure.afterShows,
      ``DeviceBinding.cappedDeviceSignature,
      ``DeviceBinding.SharpVec.WithPm.qualifiedRecovery]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DateComparison.Six.Sharp.afterFamilyShowsOnePass] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DeviceBinding.SharpVec.WithPm.OnePass.afterShows,
      ``DateComparison.Six.Sharp.ready,
      ``DateComparison.Six.Sharp.seeds,
      ``DateComparison.Six.packed_injective]
    forbid proof [``DeviceBinding.SharpVec.WithPm.Show.tryOnce,
      ``DeviceBinding.SharpVec.WithPm.Show.prior_cost,
      ``DeviceBinding.SharpVec.WithPm.Exposure.book,
      ``DeviceBinding.SharpVec.WithPm.Exposure.simulate,
      ``DeviceBinding.SharpVec.WithPm.Exposure.resumption,
      ``DeviceBinding.SharpVec.WithPm.Exposure.single,
      ``DeviceBinding.SharpVec.WithPm.Exposure.comparison,
      ``DeviceBinding.SharpVec.WithPm.Exposure.loss,
      ``DeviceBinding.SharpVec.WithPm.Exposure.afterShows,
      ``DeviceBinding.cappedDeviceSignature]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DeviceBinding.SharpVec.WithPm.OnePass.adaptive] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DeviceBinding.SharpVec.WithPm.OnePass.single,
      ``DeviceBinding.SharpVec.WithPm.OnePass.recordBound,
      ``Session.oracle_bound,
      ``Session.observer_effect]
    forbid proof [``DeviceBinding.SharpVec.WithPm.Show.tryOnce,
      ``DeviceBinding.SharpVec.WithPm.Show.prior_cost,
      ``DeviceBinding.SharpVec.WithPm.Exposure.book,
      ``DeviceBinding.SharpVec.WithPm.Exposure.simulate,
      ``DeviceBinding.SharpVec.WithPm.Exposure.resumption,
      ``DeviceBinding.SharpVec.WithPm.Exposure.single,
      ``DeviceBinding.SharpVec.WithPm.Exposure.comparison,
      ``DeviceBinding.SharpVec.WithPm.Exposure.loss,
      ``DeviceBinding.SharpVec.WithPm.Exposure.afterShows,
      ``DeviceBinding.cappedDeviceSignature]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DeviceBinding.SharpVec.WithPm.OnePass.send] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DeviceBinding.SharpVec.WithPm.OnePass.simulate,
      ``DeviceBinding.SharpVec.WithPm.OnePass.emit,
      ``DeviceBinding.SharpVec.WithPm.OnePass.restore,
      ``DeviceBinding.SharpVec.WithPm.OnePass.firstThree,
      ``DeviceBinding.SharpVec.WithPm.OnePass.last,
      ``DeviceBinding.SharpVec.WithPm.OnePass.priorThree,
      ``DeviceBinding.SharpVec.WithPm.Show.simulator,
      ``DeviceBinding.SharpVec.WithPm.Show.visible,
      ``DeviceBinding.SharpVec.Privacy.simulateFront,
      ``DeviceBinding.DatePm.Last.simulate,
      ``DeviceBinding.SharpVec.WithPm.OnePass.resume,
      ``DeviceBinding.SharpVec.Tagged.report,
      ``Session.run,
      ``Blocks.attempts,
      ``DeviceBinding.SharpVec.WithPm.Exposure.reporter]
    forbid proof [``DeviceBinding.SharpVec.WithPm.Show.tryOnce,
      ``DeviceBinding.SharpVec.WithPm.Show.prior_cost,
      ``DeviceBinding.SharpVec.WithPm.Exposure.book,
      ``DeviceBinding.SharpVec.WithPm.Exposure.simulate,
      ``DeviceBinding.SharpVec.WithPm.Exposure.resumption,
      ``DeviceBinding.SharpVec.WithPm.Exposure.single,
      ``DeviceBinding.SharpVec.WithPm.Exposure.comparison,
      ``DeviceBinding.SharpVec.WithPm.Exposure.loss,
      ``DeviceBinding.SharpVec.WithPm.Exposure.afterShows,
      ``DeviceBinding.cappedDeviceSignature,
      ``DeviceBinding.SharpVec.WithPm.Exposure.actual,
      ``DeviceBinding.SharpVec.WithPm.Exposure.enroll,
      ``DeviceBinding.SharpVec.WithPm.Exposure.held,
      ``DeviceBinding.SharpVec.WithPm.Show.observed,
      ``DeviceBinding.SharpVec.WithPm.Show.report,
      ``DeviceBinding.SharpVec.WithPm.Show.checked,
      ``DeviceBinding.SharpVec.WithPm.Show.display,
      ``DeviceBinding.SharpVec.Honest.issue,
      ``DeviceBinding.SharpVec.Honest.readPacket,
      ``DeviceBinding.SharpVec.Honest.Online.signer]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DeviceBinding.SharpVec.WithPm.OnePass.simulate] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DeviceBinding.SharpVec.WithPm.OnePass.simulate,
      ``DeviceBinding.SharpVec.WithPm.OnePass.emit,
      ``DeviceBinding.SharpVec.WithPm.OnePass.restore,
      ``DeviceBinding.SharpVec.WithPm.OnePass.firstThree,
      ``DeviceBinding.SharpVec.WithPm.OnePass.last,
      ``DeviceBinding.SharpVec.WithPm.OnePass.priorThree,
      ``DeviceBinding.SharpVec.WithPm.Show.simulator,
      ``DeviceBinding.SharpVec.WithPm.Show.visible,
      ``DeviceBinding.SharpVec.Privacy.simulateFront,
      ``DeviceBinding.DatePm.Last.simulate]
    forbid proof [``DeviceBinding.SharpVec.WithPm.Show.tryOnce,
      ``DeviceBinding.SharpVec.WithPm.Show.prior_cost,
      ``DeviceBinding.SharpVec.WithPm.Exposure.book,
      ``DeviceBinding.SharpVec.WithPm.Exposure.simulate,
      ``DeviceBinding.SharpVec.WithPm.Exposure.resumption,
      ``DeviceBinding.SharpVec.WithPm.Exposure.single,
      ``DeviceBinding.SharpVec.WithPm.Exposure.comparison,
      ``DeviceBinding.SharpVec.WithPm.Exposure.loss,
      ``DeviceBinding.SharpVec.WithPm.Exposure.afterShows,
      ``DeviceBinding.cappedDeviceSignature,
      ``DeviceBinding.SharpVec.WithPm.Exposure.actual,
      ``DeviceBinding.SharpVec.WithPm.Exposure.enroll,
      ``DeviceBinding.SharpVec.WithPm.Exposure.held,
      ``DeviceBinding.SharpVec.WithPm.Show.observed,
      ``DeviceBinding.SharpVec.WithPm.Show.report,
      ``DeviceBinding.SharpVec.WithPm.Show.checked,
      ``DeviceBinding.SharpVec.WithPm.Show.display,
      ``DeviceBinding.SharpVec.Honest.issue,
      ``DeviceBinding.SharpVec.Honest.readPacket,
      ``DeviceBinding.SharpVec.Honest.Online.signer]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DeviceBinding.SharpVec.WithPm.OnePass.bound_le] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DeviceBinding.SharpVec.WithPm.OnePass.resume,
      ``DeviceBinding.SharpVec.WithPm.OnePass.bound_eq,
      ``DeviceBinding.SharpVec.WithPm.OnePass.ceiling,
      ``Session.affine_schedule,
      ``DeviceBinding.SharpVec.WithPm.ProviderWin]
    forbid proof [``DeviceBinding.SharpVec.WithPm.Show.tryOnce,
      ``DeviceBinding.SharpVec.WithPm.Show.prior_cost,
      ``DeviceBinding.SharpVec.WithPm.Exposure.book,
      ``DeviceBinding.SharpVec.WithPm.Exposure.simulate,
      ``DeviceBinding.SharpVec.WithPm.Exposure.resumption,
      ``DeviceBinding.SharpVec.WithPm.Exposure.single,
      ``DeviceBinding.SharpVec.WithPm.Exposure.comparison,
      ``DeviceBinding.SharpVec.WithPm.Exposure.loss,
      ``DeviceBinding.SharpVec.WithPm.Exposure.afterShows,
      ``DeviceBinding.cappedDeviceSignature]

#eval show CommandElabM Unit from logInfo "PASS single-attempt keyed comparison, original game and public program"

#print axioms DeviceBinding.SharpVec.WithPm.OnePass.block
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.displayLaw
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.blockLaw
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.combine
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.restore
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.restore_combine
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.lateStop
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.bound
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.afterShows
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.matchesCell
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.samePrefix
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.coordinate
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.sameBlinding
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.marginal
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.oneCell
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.contact
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.charge
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.free
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.resume
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.send
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.callBudget
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.withFee
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.afterComparison
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.clearPrior
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.fromEmpty
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.publicHistory
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.adaptive
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.last
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.lastLaw
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.offEvent
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.applyThree
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.priorThree
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.firstThree
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.installPrefix
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.prefixLaw
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.bound_eq
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.bound_le
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.emit
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.simulate
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.fresh
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.measured
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.price
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.ceiling
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.zeroPrice
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.comparison
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.recordBound
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.single
#print axioms DeviceBinding.DateComparison.Six.Sharp.afterFamilyShowsOnePass
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.first_keeps
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.last_keeps
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.keeps
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.snapshots
#print axioms DeviceBinding.SharpVec.WithPm.OnePass.reporter_eq
