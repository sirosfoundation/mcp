-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Attribution.BbsScore
import Verify.Interface
import DeviceBinding.PSMultiUnfiltered
import DeviceBinding.PSMultiRecording
import DeviceBinding.BbsShowResources
import DeviceBinding.BbsFamilyRecovery
import DeviceBinding.PSFamilyRecovery
import DeviceBinding.PSMultiFixedNonce

/-! Inspect the proof dependencies and the client interfaces separately.
The dependency walk covers types and bodies. The checks concern the
named constants. They complement review of the public inputs. -/
open Lean Elab Command DeviceBinding Socket.Credential
set_option maxHeartbeats 120000000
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


open DeviceBinding.SharpVec.WithPm.Mixed
open HonestShows.Multi
open Socket.Credential.MultiUser

private def checkAxioms (env : Environment) : CommandElabM Unit := do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[idx.toNat]!
    unless (`Verify).isPrefixOf md do continue
    modules := modules.insert md
    count := count + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "disallowed axiom {ax} in {name}"
  if modules.toList.length != 2 then throwError "expected two modules"
  if count == 0 then throwError "empty audit"
  logInfo m!"PASS {count} declarations in {modules.toList.length} refinement modules with {allowed}"

open DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
#eval show CommandElabM Unit from do
  let env ← getEnv
  checkAxioms env
  let tests ← transitiveConstants env [``exercise_law, ``check_support, ``exercise_budget]
  requireReach tests [``WordReader.collect_run_support, ``WordReader.collect_run_cached,
    ``DeviceBinding.SharpVec.WithPm.decision, ``DeviceBinding.SharpVec.WithPm.key,
    ``DeviceBinding.SharpVec.keyedCheck, ``Code.run, ``Socket.roStep]
  let actual ← transitiveConstants env [``exercise]
  requireReach actual [``Code.verify, ``Code.lookup,``negative]
  forbid actual [``MultiUser.Vault, ``MultiUser.latent, ``MultiUser.pending, ``MultiUser.entitled,
      ``MultiUser.Tree.reply, ``MultiUser.Tree.play, ``Pair.onlineTrial, ``PSDate.Config.signer,
      ``PS.sign, ``BbsDraw.signer, ``DeviceBinding.SharpVec.Honest.issue,
      ``DeviceBinding.SharpVec.Honest.Online.signer, ``DeviceBinding.SharpVec.Honest.Online.challenge,
      ``DeviceBinding.SharpVec.Honest.Online.keys, ``DeviceBinding.SharpVec.Honest.Online.Registration.sampled,
      ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.x,
      ``DeviceBinding.AcceptedTranscript.FourWallet.Parameters.signingKey,
      ``DeviceBinding.AcceptedTranscript.ConfiguredBbsSigningKey.scalar,
      ``BbsShows.Mixed.install, ``DateComparison.Six.Sharp.install,
      ``DeviceBinding.SharpVec.WithPm.Mixed.sign, ``BbsShows.Mixed.sign,
      ``DeviceBinding.SharpVec.keyedCheck, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.check, ``DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager.answer,
      ``DeviceBinding.SharpVec.Honest.Online.publicStep]

  logInfo m!"PASS typed pre-challenge verification. Checked {actual.toList.length} public dependencies"
#check exercise_law
#check check_support
#check check_size
