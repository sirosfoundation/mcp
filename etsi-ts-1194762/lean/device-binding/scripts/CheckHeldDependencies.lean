-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateHeldFinite
import DeviceBinding.TripleHeldFinite

/-! # Check the held-credential privacy comparisons

Run this script in the DeviceBinding package. Visit each declaration's
type and body without cutting edges. Test actual dependencies of the two
results independently of imports. This is a syntactic check. The lists
of named controls and the public simulation inputs require source review.
-/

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

private def required : List Name := [
  ``Session.Held.history, ``Session.adaptive, ``Session.charge_expected, ``Session.Held.ledger_mean,
  ``Session.Held.finite_path, ``Session.observer_effect, ``HeldPs.issued, ``HeldPs.marginal,
  ``PSDate.Config.signer, ``Session.Replacement.transfer, ``PS.fresh_query]

private def excluded : List Name := [
  ``DateComparison.Six.pPrivate, ``DateComparison.Six.pFresh, ``PSDate.Config.rebuilt_privacy,
  ``PSDate.Config.issued_privacy, ``PSDate.Config.table_privacy, ``PSDate.Config.prior_privacy,
  ``TripleProfile.privatePs, ``TripleProfile.pCompared,
  ``PSDatePm.Config.boundPrivacy, ``PSDatePm.Config.bound_prior,
  ``PSDatePm.Config.table_privacy, ``PSDatePm.Config.prior_privacy]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for (root,extra) in [
      (``DateComparison.Six.Transfer.Held.finite_history, [
        ``DateComparison.Six.Transfer.Held.adaptive, ``DateComparison.Six.Transfer.Held.state,
        ``DateComparison.Six.Transfer.Held.fixed_report, ``DateComparison.Six.bPrivate,
        ``BbsDate.Config.Single.rebuilt_privacy, ``DateComparison.Six.Transfer.realProjection,
        ``DateComparison.Six.Transfer.missing, ``PSDate.Config.current, ``DateComparison.replay]),
      (``TripleProfile.Swap.Held.finite_history, [
        ``TripleProfile.Swap.Held.adaptive, ``TripleProfile.Swap.Held.state,
        ``TripleProfile.Swap.Held.fixed_report, ``TripleProfile.bObserved, ``TripleProfile.privateBbs,
        ``TripleProfile.Swap.observed, ``TripleProfile.Swap.absent, ``TripleProfile.Swap.target,
        ``TripleProfile.Swap.coreOnly, ``TripleReplay.replay])] do
    let reached ← transitiveConstants env [root]
    logInfo m!"{root}: {reached.toList.length} constants"
    requireReach reached (required ++ extra)
    forbid reached excluded
  for root in [``DateComparison.Six.Transfer.Held.publicSession,
      ``TripleProfile.Swap.Held.publicSession] do
    let reached ← transitiveConstants env [root]
    logInfo m!"{root}: {reached.toList.length} constants"
    forbid reached [``HeldPs.issued, ``PSDate.Config.issuedHolder, ``PSDate.Config.signer,
      ``BbsVectorPrivacy.IssuerSample, ``BbsVectorPrivacy.rawLocalSim]
  logInfo "PASS transfer dependencies and public session controls"

#print axioms Socket.Credential.Session.Held.ledger_mean
#print axioms Socket.Credential.Session.Held.history
#print axioms Socket.Credential.Session.Held.mem_occupied
#print axioms Socket.Credential.Session.Held.finite_path
#print axioms DeviceBinding.HeldPs.issued
#print axioms DeviceBinding.HeldPs.supported
#print axioms DeviceBinding.HeldPs.marginal
#print axioms DeviceBinding.HeldPs.compare
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.fixed_wallet
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.fixed_report
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.actualSession
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.publicSession
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.adaptive
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.state
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.covered
#print axioms DeviceBinding.DateComparison.Six.Transfer.Held.finite_history
#print axioms DeviceBinding.TripleProfile.Swap.Held.fixed_wallet
#print axioms DeviceBinding.TripleProfile.Swap.Held.fixed_report
#print axioms DeviceBinding.TripleProfile.Swap.Held.actualSession
#print axioms DeviceBinding.TripleProfile.Swap.Held.publicSession
#print axioms DeviceBinding.TripleProfile.Swap.Held.adaptive
#print axioms DeviceBinding.TripleProfile.Swap.Held.state
#print axioms DeviceBinding.TripleProfile.Swap.Held.covered
#print axioms DeviceBinding.TripleProfile.Swap.Held.finite_history

#check DeviceBinding.DateComparison.Six.Transfer.Held.finite_history
#check DeviceBinding.TripleProfile.Swap.Held.finite_history
