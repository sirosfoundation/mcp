-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowScoreGate

/-! Inspect the constants of the comparison and of the public
client separately. These syntactic controls complement source review. -/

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

open Socket DeviceBinding.HonestShowGate

#eval show CommandElabM Unit from do
  let env ← getEnv
  let proof ← transitiveConstants env [``HonestShowGate.score]
  logInfo m!"one-show score: {proof.toList.length} constants"
  requireReach proof [``HonestShowGate.checkpoint, ``Pair.cut_distance,
    ``Pair.cut_law, ``Pair.cut_calls, ``Pair.onlineTrial, ``Pair.onlineForge, ``Pair.IsForgery,
    ``HonestShowGate.enrolled, ``FreshSigner.onlinePhase, ``HonestShowGate.no_signature_input,
    ``TripleProfile.Swap.Held.holder, ``PSDatePm.Config.bound_prior,
    ``TripleReplay.replay, ``HonestShowGate.submit]
  let pub ← transitiveConstants env [``HonestShowGate.submit]
  logInfo m!"client: {pub.toList.length} constants"
  requireReach pub [``Pair.cutClient, ``Issuance.forward, ``HonestShowGate.auxiliary,
    ``PSDatePm.Config.boundAfter, ``TripleReplay.replay, ``HonestShowGate.resume,
    ``TripleAttribution.ByIssuer.setting, ``FirstAccepting.extract, ``phase2Prover,
    ``Pair.authOut, ``HonestShowGate.candidate]
  forbid pub [``HonestShowGate.enroll, ``HonestShowGate.live, ``HonestShowGate.actual,
    ``Pair.onlineStart, ``Pair.onlineTrial, ``FreshSigner.onlinePhase, ``PSDate.Config.signer,
    ``PSDate.Config.issuedHolder, ``PS.sign, ``TripleProfile.Swap.Held.holder,
    ``BbsVectorPrivacy.IssuerSample, ``BbsVectorPrivacy.rawLocalSim]
  logInfo "PASS one-show comparison and public client controls"

#print axioms Socket.Credential.Pair.cutClient
#print axioms Socket.Credential.Pair.cut_calls
#print axioms Socket.Credential.Pair.cut_law
#print axioms Socket.Credential.Pair.cut_distance
#print axioms DeviceBinding.HonestShowGate.enroll
#print axioms DeviceBinding.HonestShowGate.enrolled
#print axioms DeviceBinding.HonestShowGate.live
#print axioms DeviceBinding.HonestShowGate.auxiliary
#print axioms DeviceBinding.HonestShowGate.price
#print axioms DeviceBinding.HonestShowGate.single
#print axioms DeviceBinding.HonestShowGate.no_signature_input
#print axioms DeviceBinding.HonestShowGate.candidate
#print axioms DeviceBinding.HonestShowGate.resume
#print axioms DeviceBinding.HonestShowGate.model
#print axioms DeviceBinding.HonestShowGate.client
#print axioms DeviceBinding.HonestShowGate.client_calls
#print axioms DeviceBinding.HonestShowGate.same_vector
#print axioms DeviceBinding.HonestShowGate.actual
#print axioms DeviceBinding.HonestShowGate.game
#print axioms DeviceBinding.HonestShowGate.allowance
#print axioms DeviceBinding.HonestShowGate.checkpoint
#print axioms DeviceBinding.HonestShowGate.submit
#print axioms DeviceBinding.HonestShowGate.submit_calls
#print axioms DeviceBinding.HonestShowGate.score

#check DeviceBinding.HonestShowGate.submit
#check DeviceBinding.HonestShowGate.score
