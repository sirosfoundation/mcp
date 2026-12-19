-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsFamilyRecovery
import DeviceBinding.PSFamilyRecovery

/-! Inspect transitive references in types and bodies, including proof terms.
This regression checks proof dependencies rather than import graphs. -/

open Lean Elab Command
open DeviceBinding

private partial def walk (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | return
  for x in c.getUsedConstantsAsSet do walk env x

private def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | none => .anonymous
  | some i => env.header.moduleNames[i.toNat]!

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


/-- These shared declarations fix the scalar challenge interpretation,
the bound on its fibres, and common encodings. None authenticates a
credential. Fail on any extra BBS-labelled dependency in the PS root. -/
private def shared : List String := [
  "DeviceBinding.AcceptedTranscript.BbsHashToScalar",
  "DeviceBinding.BbsDate.slot_bound._simp_1_1",
  "DeviceBinding.BbsDate.slot_bound._simp_1_2",
  "DeviceBinding.BbsDate.slot_bound._simp_1_3",
  "DeviceBinding.BbsDate.slot_bound",
  "DeviceBinding.bbsScalarOrder",
  "DeviceBinding.bbsScalarView",
  "DeviceBinding.BbsDate.ell",
  "DeviceBinding.AcceptedTranscript.frameBbsPointWords"]

#eval show CommandElabM Unit from do
  let env ← getEnv
  for (root, own, other) in [
      (``PSDatePm.Config.qualifiedRecovery,``PSDatePm.Family.core_sound,``Socket.Credential.Bbs.coreOnly),
      (``BbsDatePm.Config.qualifiedRecovery,``Socket.Credential.Bbs.coreOnly,``PSDatePm.Family.core_sound)] do
    let used ← transitiveConstants env [root]
    logInfo m!"root {root}, {used.toList.length} constants"
    requireReach used [``DatePm.member, ``Socket.Credential.Blocks.online, own]
    forbid used [other, ``BbsDatePm.Config.recovery, ``PSDatePm.Config.recovery,
      ``BbsDatePm.Config.sound, ``PSDatePm.Config.sound]
    let mut matched : NameSet := {}
    for n in used do
      let md := origin env n
      if (root == ``PSDatePm.Config.qualifiedRecovery &&
          (md.toString.toLower.contains "bbs" || n.toString.toLower.contains "bbs")) ||
         (root == ``BbsDatePm.Config.qualifiedRecovery &&
          (md.toString.startsWith "DeviceBinding.PS" || md.toString.startsWith "Socket.Credential.PS")) then
        matched := matched.insert n
    let expected := if root == ``PSDatePm.Config.qualifiedRecovery then shared else []
    for n in matched do
      unless expected.contains n.toString do
        throwError "unexpected credential reference {origin env n} {n}"
      logInfo m!"shared {origin env n} {n}"
    for s in expected do
      unless (matched.toList.map Name.toString).contains s do
        throwError "shared dependency changed {s}"
  logInfo "PASS family authentication dependency walk"
