-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowResources
import DeviceBinding.SharpShowResources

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
  for root in [``BbsShows.afterShows,
      ``BbsShows.afterShowsExtra] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DatePm.qualified,
      ``Socket.Credential.Exposure.continuation,
      ``Socket.Credential.Exposure.adaptive,
      ``Session.oracle_bound,
      ``Session.observer_effect,
      ``BbsShows.single,
      ``BbsShows.comparison,
      ``TripleProfile.privateBbs,
      ``TripleReplay.bbs_replay,
      ``BbsDatePm.Config.decoded,
      ``Pair.Service.Report.recovery,
      ``Pair.Service.issued,
      ``Pair.ReplayRecord.of_explanation,
      ``Pair.Service.to_ordinary,
      ``Pair.cut_law,
      ``Pair.onlineTrial,
      ``BbsDraw.signer,
      ``Pair.Service.Report.event]
    forbid proof [``BbsDatePm.Config.qualifiedRecovery,
      ``Pair.onlineScans,
      `DeviceBinding.HonestShows.afterShows]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``BbsShows.afterShowsExtra] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``BbsShows.switch,
      ``BbsShows.extra_public,
      ``BbsShows.atom,
      ``BbsShows.supplied,
      ``Pair.Service.Supplement.independent,
      ``Pair.Service.Supplement.law,
      ``Pair.Service.Supplement.retain,
      ``Pair.Service.Supplement.collision,
      ``Pair.Service.Supplement.signature]
    forbid proof [``BbsShows.afterShows,
      ``BbsShows.conditional]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DeviceBinding.SharpVec.WithPm.Exposure.afterShows,
      ``DateComparison.Six.Sharp.afterFamilyShows] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DatePm.qualified,
      ``Socket.Credential.Exposure.continuation,
      ``Socket.Credential.Exposure.adaptive,
      ``Session.oracle_bound,
      ``Session.observer_effect,
      ``DeviceBinding.SharpVec.WithPm.Show.prior_cost,
      ``DeviceBinding.SharpVec.WithPm.Show.score_law,
      ``DeviceBinding.SharpVec.WithPm.classify,
      ``DeviceBinding.SharpVec.Tagged.report_law,
      ``DeviceBinding.SharpVec.WithPm.Exposure.single,
      ``DeviceBinding.SharpVec.WithPm.Exposure.replay,
      ``DeviceBinding.SharpVec.WithPm.Exposure.history,
      ``Blocks.prefix_law,
      ``Blocks.prefix_missing,
      ``Blocks.prefix_cost]
    forbid proof [``DeviceBinding.SharpVec.WithPm.qualifiedRecovery,
      ``BbsShows.afterShows,
      `DeviceBinding.HonestShows.afterShows]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``BbsShows.extraClient,
      ``BbsShows.directClient] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``BbsShows.simulate,
      ``Issuance.forward,
      ``FirstAccepting.extract,
      ``Session.run]
    forbid proof [``BbsShows.enroll,
      ``BbsShows.attempt,
      ``Pair.onlineStart,
      ``Pair.onlineTrial,
      ``BbsDraw.signer,
      ``AnonymousEnrollment.checkedBbsSign,
      ``BbsVectorPrivacy.rawLocalSim,
      ``BbsShows.fee]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``DeviceBinding.SharpVec.WithPm.Exposure.reporter] do
    let proof ← transitiveConstants env [root,
      ``DeviceBinding.SharpVec.WithPm.Exposure.resumption]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``DeviceBinding.SharpVec.Tagged.report,
      ``DeviceBinding.SharpVec.WithPm.Exposure.simulate,
      ``DeviceBinding.SharpVec.WithPm.Show.tryOnce,
      ``DeviceBinding.SharpVec.WithPm.Show.visible,
      ``Session.run,
      ``Blocks.attempts]
    forbid proof [``DeviceBinding.SharpVec.Honest.issue,
      ``DeviceBinding.SharpVec.WithPm.Show.observed,
      ``DeviceBinding.SharpVec.WithPm.Show.checked,
      ``DeviceBinding.SharpVec.WithPm.Exposure.enroll]

#eval show CommandElabM Unit from logInfo "PASS C2 dependency walk and public programs"

#print axioms DeviceBinding.BbsShows.extraBound
#print axioms DeviceBinding.BbsShows.entitledExtra
#print axioms DeviceBinding.BbsShows.afterShowsExtra
#print axioms DeviceBinding.BbsShows.Explains
#print axioms DeviceBinding.BbsShows.explains
#print axioms DeviceBinding.BbsShows.separate
#print axioms DeviceBinding.BbsShows.afterShows
#print axioms DeviceBinding.BbsShows.vector
#print axioms DeviceBinding.BbsShows.select
#print axioms DeviceBinding.BbsShows.admitted
#print axioms DeviceBinding.BbsShows.numerator
#print axioms DeviceBinding.BbsShows.auxiliary
#print axioms DeviceBinding.BbsShows.atom
#print axioms DeviceBinding.BbsShows.supplied
#print axioms DeviceBinding.BbsShows.forward
#print axioms DeviceBinding.BbsShows.read
#print axioms DeviceBinding.BbsShows.directClient
#print axioms DeviceBinding.BbsShows.added
#print axioms DeviceBinding.BbsShows.extraClient
#print axioms DeviceBinding.BbsShows.direct_public
#print axioms DeviceBinding.BbsShows.extra_public
#print axioms DeviceBinding.BbsShows.mimic
#print axioms DeviceBinding.BbsShows.supplies
#print axioms DeviceBinding.BbsShows.fee
#print axioms DeviceBinding.BbsShows.absent
#print axioms DeviceBinding.BbsShows.usingReply
#print axioms DeviceBinding.BbsShows.conditional
#print axioms DeviceBinding.BbsShows.registered
#print axioms DeviceBinding.BbsShows.Adv
#print axioms DeviceBinding.BbsShows.encode
#print axioms DeviceBinding.BbsShows.Journal
#print axioms DeviceBinding.BbsShows.Original
#print axioms DeviceBinding.BbsShows.original
#print axioms DeviceBinding.BbsShows.retained
#print axioms DeviceBinding.BbsShows.bound
#print axioms DeviceBinding.BbsShows.Fresh
#print axioms DeviceBinding.BbsShows.Recovered
#print axioms DeviceBinding.BbsShows.afterExposure
#print axioms DeviceBinding.BbsShows.rebuiltSize
#print axioms DeviceBinding.BbsShows.growth
#print axioms DeviceBinding.BbsDatePm.Config.afterCost
#print axioms DeviceBinding.BbsDatePm.Config.afterExposure
#print axioms DeviceBinding.BbsShows.openingCost
#print axioms DeviceBinding.BbsShows.dateCost
#print axioms DeviceBinding.BbsShows.reports_eq
#print axioms DeviceBinding.BbsShows.priceBound
#print axioms DeviceBinding.BbsShows.continuationCost
#print axioms DeviceBinding.BbsShows.Sample
#print axioms DeviceBinding.BbsShows.fromReply
#print axioms DeviceBinding.BbsShows.sample_of_success
#print axioms DeviceBinding.BbsShows.no_reply
#print axioms DeviceBinding.BbsShows.Entry
#print axioms DeviceBinding.BbsShows.issue
#print axioms DeviceBinding.BbsShows.held
#print axioms DeviceBinding.BbsShows.enroll
#print axioms DeviceBinding.BbsShows.resumption
#print axioms DeviceBinding.BbsShows.publicRefusal
#print axioms DeviceBinding.BbsShows.fromIssue
#print axioms DeviceBinding.BbsShows.growthOn
#print axioms DeviceBinding.BbsShows.size
#print axioms DeviceBinding.BbsShows.cost
#print axioms DeviceBinding.BbsShows.comparison
#print axioms DeviceBinding.BbsShows.Addr
#print axioms DeviceBinding.BbsShows.Packet
#print axioms DeviceBinding.BbsShows.Submitted
#print axioms DeviceBinding.BbsShows.Table
#print axioms DeviceBinding.BbsShows.Full
#print axioms DeviceBinding.BbsShows.Steps
#print axioms DeviceBinding.BbsShows.Published
#print axioms DeviceBinding.BbsShows.published
#print axioms DeviceBinding.BbsShows.attempt
#print axioms DeviceBinding.BbsShows.simulate
#print axioms DeviceBinding.BbsShows.single
#print axioms DeviceBinding.BbsShows.fixed
#print axioms DeviceBinding.BbsShows.extraRisk
#print axioms DeviceBinding.BbsShows.switch
#print axioms DeviceBinding.BbsShows.extra_calls
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.Journal
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.fresh
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.play
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.keep
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.bound
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.afterShows
#print axioms DeviceBinding.DateComparison.Six.Sharp.afterFamilyShows
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.risk
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.Kept
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.erase
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.attribution
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.reporter
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.calls
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.projected
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.scored
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.projection
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.reportLaw
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.distance
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.book
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.saved
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.card
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.growth
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.resume
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.history
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.capacity
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.replay
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.finiteBook
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.loss_mono
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.worst
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.Steps
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.held
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.enroll
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.resumption
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.size
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.publicRefusal
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.comparison
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.Tbl
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.Reading
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.project
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.ended
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.actual
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.simulate
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.loss
#print axioms DeviceBinding.SharpVec.WithPm.Exposure.single
#print axioms DeviceBinding.DateComparison.Six.Sharp.withFamily
#print axioms DeviceBinding.DateComparison.Six.Sharp.seeds
#print axioms DeviceBinding.DateComparison.Six.Sharp.ready
#print axioms DeviceBinding.DateComparison.Six.Sharp.nonempty
#print axioms DeviceBinding.DateComparison.Six.Sharp.positions
#print axioms Socket.Credential.Pair.Service.Supplement.lift_law
#print axioms Socket.Credential.Pair.Service.Supplement.client
#print axioms Socket.Credential.Pair.Service.Supplement.calls
#print axioms Socket.Credential.Pair.Service.Supplement.complete
#print axioms Socket.Credential.Pair.Service.Supplement.law
#print axioms Socket.Credential.Pair.Service.Supplement.price
#print axioms Socket.Credential.Pair.Service.Supplement.price_eq
#print axioms Socket.Credential.Pair.Service.Supplement.distribute
#print axioms Socket.Credential.Pair.Service.Supplement.avgAdd
#print axioms Socket.Credential.Pair.Service.Supplement.avgConst
#print axioms Socket.Credential.Pair.Service.Supplement.collision
#print axioms Socket.Credential.Pair.Service.Supplement.candidate
#print axioms Socket.Credential.Pair.Service.Supplement.retain
#print axioms Socket.Credential.Pair.Service.Supplement.one
#print axioms Socket.Credential.Pair.Service.Supplement.independent
#print axioms Socket.Credential.Pair.Service.Supplement.forward
#print axioms Socket.Credential.Pair.Service.Supplement.finish
#print axioms Socket.Credential.Pair.Service.Supplement.send
#print axioms Socket.Credential.Pair.Service.Supplement.send_calls
#print axioms Socket.Credential.Pair.Service.Supplement.package
#print axioms Socket.Credential.Pair.Service.Supplement.send_law
#print axioms Socket.Credential.Pair.Service.Supplement.issuerRisk
#print axioms Socket.Credential.Pair.Service.Supplement.signature
#print axioms Socket.Credential.Exposure.Output
#print axioms Socket.Credential.Exposure.Call
#print axioms Socket.Credential.Exposure.Trace
#print axioms Socket.Credential.Exposure.Round
#print axioms Socket.Credential.Exposure.Plan
#print axioms Socket.Credential.Exposure.Round.install
#print axioms Socket.Credential.Exposure.Result
#print axioms Socket.Credential.Exposure.serve
#print axioms Socket.Credential.Exposure.reads
#print axioms Socket.Credential.Exposure.Fresh
#print axioms Socket.Credential.Exposure.Growth
#print axioms Socket.Credential.Exposure.grow
#print axioms Socket.Credential.Exposure.play
#print axioms Socket.Credential.Exposure.size
#print axioms Socket.Credential.Exposure.charge
#print axioms Socket.Credential.Exposure.adaptive
#print axioms Socket.Credential.Exposure.History
#print axioms Socket.Credential.Exposure.project
#print axioms Socket.Credential.Exposure.service
#print axioms Socket.Credential.Exposure.publicRun
#print axioms Socket.Credential.Exposure.serviceSize
#print axioms Socket.Credential.Exposure.continuation
#print axioms Socket.Credential.Exposure.liftCall
#print axioms Socket.Credential.Pair.Service.Report.event
#print axioms Socket.Credential.Pair.Service.Report.risk
#print axioms Socket.Credential.Pair.Service.Report.split
#print axioms Socket.Credential.Pair.Service.Report.recovery
#print axioms Socket.Credential.Pair.Service.Report.attribution
#print axioms Socket.Credential.Pair.Service.Report.late
#print axioms Socket.Credential.Pair.Service.Report.send
#print axioms Socket.Credential.Pair.Service.Report.send_calls
#print axioms Socket.Credential.Pair.Service.Report.scored
#print axioms Socket.Credential.Pair.Service.Report.projection
#print axioms Socket.Credential.Pair.Service.Report.issuerRisk
#print axioms Socket.Credential.Pair.Service.Report.comparison
#print axioms Socket.Credential.Pair.Service.Report.signature
