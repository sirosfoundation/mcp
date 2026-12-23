-- SPDX-License-Identifier: Apache-2.0
import Bridges
import Lean

/-! Compare the actual kernel types. Require a path using values alone to
the new proof ingredients. For exclusions follow types as well as values.
Only first-party modules occur on paths between first-party targets. -/

open Lean
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
set_option maxHeartbeats 0

private def deps (env : Environment) (mods : NameSet) (fromRoot : Name) (body : Bool) :
    CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := #[fromRoot]
  let mut pos := 0
  while pos < todo.size do
    let n := todo[pos]!
    pos := pos + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown reference {n}"
    let used := if body then
      ((ci.value? true).map (·.getUsedConstantsAsSet)).getD {}
      else ci.getUsedConstantsAsSet
    for dep in used do
      if seen.contains dep then continue
      let some i := env.getModuleIdxFor? dep | continue
      if mods.contains env.header.moduleNames[i.toNat]! then todo := todo.push dep
  return seen

run_meta do
  let env ← getEnv
  let lines ← IO.FS.readFile "Evidence/Architecture/Modules.txt"
  let mods := (lines.splitOn "\n").foldl (fun (s : NameSet) m => s.insert m.toName) {}
  for m in env.header.moduleNames do
    if [`Proofs,`Spec,`Applications,`Bridges,`Socket,`DeviceBinding].any (·.isPrefixOf m) &&
        !mods.contains m then throwError "Unlisted internal module {m}"
  let initial := [``Proofs.Composition.readers,``Proofs.Composition.knowledge,
    ``Proofs.Composition.issuance,``Proofs.attribution,``Proofs.Composition.complete,
    ``Proofs.Composition.privacy,``Proofs.Composition.commitmentLaw,
    ``Proofs.Composition.realLaw,``Proofs.Composition.simulatedLaw,``Proofs.Products.schedule,
    ``Proofs.Composition.familyComplete,``Proofs.Composition.familyPrivacy,
    ``Bridges.Finite.aligned,``Bridges.Finite.issuedSound,``Bridges.Finite.publicSound,
    ``Selected.cover,``Side.projection,``Side.binding_eq,``Side.transfer,
    ``Issue.PrefixView.public_law,``Issue.PrefixView.bad,``Bridges.accounting]
  let join := [``Proofs.joint,``Proofs.recoverAt,``Proofs.fromPrefix,``Proofs.Observation.restore]
  let add := join ++ [``Proofs.Observation.rebuild,``Proofs.Observation.conditional,
    ``Bridges.HonestEdit.restorePredicate,``Increment.additional,``Increment.standard_law]
  let discard := [``Proofs.Observation.project,``Bridges.HonestEdit.discard,
    ``Increment.projection,``Increment.erased_fake]
  let banned : List Name := [
    ``Selection.assemble,``Selection.assembleFromSpec,``Bridges.Composition.assemble,
    ``Exchange.substitute,``Typed.compose,``Composite.compose,``Composite.knowledge,
    ``Issue.PrefixView.ordinary,``Issue.PrefixView.composition,
    ``Exchange.reuseFamily,``Exchange.reuseFamilyFromSpec,``Bridges.CoreChange.replacement,
    ``Shared.partialReuse,``Shared.Reliability.inheritAll,``Shared.Transfer.inheritAll,
    ``Shared.Reliability.inheritAt,``Shared.Transfer.inheritAt,``Shared.Transfer.sufficient,
    ``Increment.addOne,``Increment.addOneFromSpec,``Bridges.Edits.add,
    ``Increment.conditional,``Increment.conditionalAt,``Increment.onSupport,
    ``Increment.replaceOne,``Increment.replaceOneFromSpec,``Bridges.Edits.replace,
    ``Increment.changeFailure,``Increment.changeOnSupport,``Increment.changePrivacy,
    ``Increment.removeOne,``Increment.removeOneFromSpec,``Bridges.Edits.remove,
    ``Increment.removeFailure,``Increment.removePrivacy,``Increment.removeAt,
    ``Increment.coveredPrivate,``Increment.coveredFailure,``Increment.selected,
    ``Bridges.Providers.installMembers]
  let failure := [``Proofs.Observation.failureOnly, ``Proofs.Observation.projectFailure,
    ``Proofs.Observation.shiftFailure, ``Proofs.Observation.restoreFailure,
    ``Shared.Reliability.coreFailure]
  let privacy := [``Proofs.Observation.privacyOnly, ``Proofs.Observation.projectPrivacy,
    ``Proofs.Observation.shiftPrivacy, ``Proofs.Observation.restorePrivacy,
    ``Shared.Restore.rebuild, ``Shared.afterSwap]
  let checks : List (Name × Name × Name × List Name) := [
    (``Shared.Reliability.inheritAll,``Bridges.HonestEdit.failureAlone,
      ``Proofs.Observation.failureOnly,failure),
    (``Shared.Transfer.inheritAll,``Bridges.HonestEdit.privacyAlone,
      ``Proofs.Observation.privacyOnly,privacy),
    (``Selection.assemble,``Selection.assembleGeneric,``Bridges.Finite.assemble,initial),
    (``Bridges.Providers.installMembers,``Bridges.Providers.installGeneric,
      ``Bridges.Finite.assemble,initial),
    (``Exchange.reuseFamily,``Exchange.reuseFamilyGeneric,``Bridges.CoreChange.replaceGeneric,
      join ++ [``Proofs.Observation.retained,``Proofs.Observation.shift,``Proofs.Observation.project,
        ``Shared.affectedLaw,``Shared.Restore.rebuild,``Shared.Reliability.coreFailure,
        ``Shared.afterSwap,``Bridges.HonestEdit.swap]),
    (``Increment.addOne,``Increment.addOneGeneric,``Bridges.Edits.extendGeneric,add),
    (``Increment.replaceOne,``Increment.replaceOneGeneric,``Bridges.Edits.replaceGeneric,add ++ discard),
    (``Increment.removeOne,``Increment.removeOneGeneric,``Bridges.Edits.removeGeneric,
      discard ++ [``Proofs.forgetKnowledge,``Proofs.fromPrefix,``Bridges.eraseSound])]
  for (old,root,step,need) in checks do
    let a ← getConstInfo old
    let b ← getConstInfo root
    unless a.levelParams == b.levelParams && a.type.equal b.type do
      throwError "Changed kernel type in {root} vs {old}"
    let some term := b.value? true | throwError "Missing body {root}"
    unless term.getUsedConstantsAsSet.contains step do throwError "Missing direct call {step}"
    let values ← deps env mods root true
    let all ← deps env mods root false
    let prior ← deps env mods old false
    for n in need do
      unless values.contains n do throwError "No proof path to {n} in {root}"
    let excluded := if root == ``Bridges.HonestEdit.failureAlone then banned ++ privacy
      else if root == ``Bridges.HonestEdit.privacyAlone then banned ++ failure
      else banned
    for n in excluded do
      if all.contains n then throwError "Reused excluded theorem {n} in {root}"
    for n in all do
      let some i := env.getModuleIdxFor? n | continue
      let modName := env.header.moduleNames[i.toNat]!
      let some ci := env.find? n | throwError "Unknown dependency {n}"
      if ci.isTheorem then
        IO.println s!"DEP\t{root}\t{n}\t{modName}\t{values.contains n}\t{prior.contains n}"
    IO.println s!"ROUTE\t{root}\t{old}\t{step}\t{need.length}\t{excluded.length}"
  logInfo "PASS exact endpoints, positive body paths and exclusions"
