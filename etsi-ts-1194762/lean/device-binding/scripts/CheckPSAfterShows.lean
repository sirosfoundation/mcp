-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowFixed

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
    unless reached.contains n do throwError "absent dependency {n}"
    logInfo m!"required {n}"

private def forbid (reached : NameSet) (names : List Name) : CommandElabM Unit := do
  for n in names do
    if reached.contains n then throwError "unexpected dependency {n}"
    logInfo m!"excluded {n}"

open Socket

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``HonestShows.afterShows, ``HonestShows.afterShows256] do
    let proof ← transitiveConstants env [root]
    logInfo m!"checked {root}: {proof.toList.length} constants"
    requireReach proof [``HonestShows.entitled, ``HonestShows.no_entitled_record,
      ``HonestShows.fresh_recovery, ``HonestShows.original_law, ``HonestShows.separate,
      ``HonestShows.repetitions, ``HonestShows.signing,
      ``HonestShows.family, ``PSDatePm.Config.familyPart, ``DatePm.qualified,
      ``HonestShows.credential, ``PSDatePm.Config.credentialPart, ``PSDatePm.Config.wiringPart,
      ``TripleAttribution.ByIssuer.setting, ``TripleAttribution.Slot.issued, ``PSDatePm.Config.decoded,
      ``Pair.Service.attribution, ``Pair.Service.split, ``Pair.Service.issued,
      ``Pair.ReplayRecord.logged, ``Pair.ReplayRecord.of_explanation, ``Pair.Service.to_outputs,
      ``Pair.Service.signature, ``Pair.Service.projection, ``Pair.Service.comparison,
      ``Pair.cut_law, ``Pair.onlineForge, ``Pair.onlineTrial, ``Pair.IsForgery,
      ``HonestShowGate.enrolled, ``HonestShows.service_law, ``HonestShows.compare,
      ``HonestShows.adaptive, ``Session.charge_expected, ``Session.adaptive,
      ``Session.Held.ledger_mean, ``Session.observer_effect, ``HonestShowGate.single,
      ``PSDatePm.Config.bound_prior, ``TripleReplay.replay, ``Pair.phase2_missing]
    forbid proof [``HonestShowGate.score, ``Pair.onlineScans, ``Pair.onlineJointPublic,
      ``PSDatePm.Config.qualifiedRecovery, ``TripleProfile.Swap.Held.finite_history,
      ``BbsVectorPrivacy.rawLocalSim]
  let concrete ← transitiveConstants env [``HonestShows.afterShows256]
  requireReach concrete [``HonestShows.reports_eq, ``Pair.pedAdv_eq_messageBinding,
    ``HonestShows.exposure_le, ``HonestShows.ledger_le, ``DateComparison.Six.packed_injective]
  let pub ← transitiveConstants env [``HonestShows.publicClient]
  logInfo m!"public client: {pub.toList.length} constants"
  requireReach pub [``Pair.Service.send, ``Pair.cutClient, ``Issuance.forward,
    ``HonestShows.mimic, ``HonestShowGate.auxiliary, ``PSDatePm.Config.boundAfter,
    ``TripleReplay.replay, ``Session.run, ``HonestShows.Round.install, ``Pair.Service.late,
    ``TripleAttribution.ByIssuer.setting, ``FirstAccepting.extract, ``phase2Prover, ``Pair.authOut]
  forbid pub [``HonestShowGate.enroll, ``HonestShows.service, ``HonestShows.realCall,
    ``Pair.onlineStart, ``Pair.onlineTrial, ``Pair.Service.scored, ``FreshSigner.onlinePhase,
    ``PSDate.Config.signer, ``PSDate.Config.issuedHolder, ``PS.sign, ``TripleProfile.Swap.Held.holder,
    ``BbsVectorPrivacy.IssuerSample, ``BbsVectorPrivacy.rawLocalSim,
    ``HonestShows.exposureCost, ``HonestShows.fee, ``Session.Held.ledger]
  logInfo "PASS C1 held history, entitled scoring, shared family and public client"

#print axioms Socket.Credential.Pair.Service.ordinary
#print axioms Socket.Credential.Pair.Service.keep
#print axioms Socket.Credential.Pair.Service.outputs
#print axioms Socket.Credential.Pair.Service.to_outputs
#print axioms Socket.Credential.Pair.Service.to_ordinary
#print axioms Socket.Credential.Pair.Service.agrees
#print axioms Socket.Credential.Pair.Service.cost
#print axioms DeviceBinding.HonestShows.Round.install
#print axioms DeviceBinding.HonestShows.served
#print axioms DeviceBinding.HonestShows.reads
#print axioms DeviceBinding.HonestShows.play
#print axioms DeviceBinding.HonestShows.size
#print axioms DeviceBinding.HonestShows.realCall
#print axioms DeviceBinding.HonestShows.growth
#print axioms DeviceBinding.HonestShows.consistent
#print axioms Socket.Credential.Pair.Service.incompatible
#print axioms Socket.Credential.Pair.Service.decompose
#print axioms DeviceBinding.HonestShows.fee
#print axioms DeviceBinding.HonestShows.idealCall
#print axioms DeviceBinding.HonestShows.one
#print axioms DeviceBinding.HonestShows.adaptive
#print axioms Socket.Credential.Pair.Service.authentication
#print axioms Socket.Credential.Pair.Service.localLoss
#print axioms Socket.Credential.Pair.Service.split
#print axioms Socket.Credential.Pair.Service.recovery
#print axioms DeviceBinding.HonestShows.service
#print axioms DeviceBinding.HonestShows.mimic
#print axioms DeviceBinding.HonestShows.charge
#print axioms DeviceBinding.HonestShows.service_law
#print axioms DeviceBinding.HonestShows.supported
#print axioms DeviceBinding.HonestShows.compare
#print axioms DeviceBinding.HonestShows.continuation
#print axioms Socket.Credential.Pair.Service.start
#print axioms Socket.Credential.Pair.Service.issued
#print axioms Socket.Credential.Pair.Service.initial_size
#print axioms Socket.Credential.Pair.Service.final_size
#print axioms Socket.Credential.Pair.Service.late
#print axioms Socket.Credential.Pair.Service.send
#print axioms Socket.Credential.Pair.Service.send_calls
#print axioms Socket.Credential.Pair.Service.scored
#print axioms Socket.Credential.Pair.Service.projection
#print axioms Socket.Credential.Pair.Service.continuation_cost
#print axioms Socket.Credential.Pair.Service.comparison
#print axioms Socket.Credential.Pair.Service.signature
#print axioms DeviceBinding.HonestShows.credential
#print axioms DeviceBinding.HonestShows.family
#print axioms DeviceBinding.HonestShows.wiring
#print axioms DeviceBinding.HonestShows.Explains
#print axioms DeviceBinding.HonestShows.Recovered
#print axioms DeviceBinding.HonestShows.explains
#print axioms DeviceBinding.HonestShows.decoded
#print axioms DeviceBinding.HonestShows.publicClient
#print axioms DeviceBinding.HonestShows.original
#print axioms DeviceBinding.HonestShows.retained
#print axioms DeviceBinding.HonestShows.Fresh
#print axioms DeviceBinding.HonestShows.Capacity
#print axioms DeviceBinding.HonestShows.exposureCost
#print axioms DeviceBinding.HonestShows.signatureCost
#print axioms DeviceBinding.HonestShows.reports
#print axioms DeviceBinding.HonestShows.original_law
#print axioms DeviceBinding.HonestShows.start_size
#print axioms DeviceBinding.HonestShows.separate
#print axioms Socket.Credential.Pair.Service.attribution
#print axioms DeviceBinding.HonestShows.signing
#print axioms DeviceBinding.HonestShows.repetitions
#print axioms DeviceBinding.HonestShows.exposure_eq
#print axioms DeviceBinding.HonestShows.bound
#print axioms DeviceBinding.HonestShows.entitled
#print axioms DeviceBinding.HonestShows.fresh_recovery
#print axioms DeviceBinding.HonestShows.no_entitled_record
#print axioms DeviceBinding.HonestShows.afterShows
#print axioms DeviceBinding.HonestShows.fee_le
#print axioms DeviceBinding.HonestShows.ledger_le
#print axioms DeviceBinding.HonestShows.exposure_le
#print axioms DeviceBinding.HonestShows.openingCost
#print axioms DeviceBinding.HonestShows.dateCost
#print axioms DeviceBinding.HonestShows.reports_eq
#print axioms DeviceBinding.HonestShows.finalNonce
#print axioms DeviceBinding.HonestShows.ceiling
#print axioms DeviceBinding.HonestShows.bound_le
#print axioms DeviceBinding.HonestShows.afterShows256

#check DeviceBinding.HonestShows.publicClient
#check DeviceBinding.HonestShows.afterShows
#check DeviceBinding.HonestShows.afterShows256
