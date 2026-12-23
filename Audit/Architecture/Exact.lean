import Bridges
import Applications
import Bridges.ApplicationCorrespondence.OriginalTypes
import Lean

open Lean
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open DeviceBinding

/-!
Check complete kernel types, including the order of every binder.
The original proof is deliberately forbidden as a dependency of the
re-expression. This check is independent of strict baseline replay.
-/
set_option maxHeartbeats 0

run_meta do
  let env ← getEnv
  let checks : List (Name × Name × List Name) := [
    (``Selection.assemble, ``Selection.assembleFromSpec,
      [``Bridges.Composition.assemble,``Spec.Composition,``Exchange.substitute]),
    (``Exchange.reuseFamily, ``Exchange.reuseFamilyFromSpec,
      [``Spec.ReplaceCore,``Proofs.joint,``Exchange.Shared.partialReuse]),
    (``Increment.addOne, ``Increment.addOneFromSpec,
      [``Spec.AddPredicate,``Proofs.joint,``Increment.conditional,``Increment.onSupport]),
    (``Increment.replaceOne, ``Increment.replaceOneFromSpec,
      [``Spec.ReplacePredicate,``Proofs.joint,``Increment.changeFailure,``Increment.changeOnSupport]),
    (``Increment.removeOne, ``Increment.removeOneFromSpec,
      [``Spec.RemovePredicate,``Proofs.fromPrefix,``Increment.removeFailure,``Increment.removePrivacy]),
    (``Exchange.Family.substitute, ``Exchange.Family.substituteFromSpec,
      [``Proofs.recoverAt,``Bridges.Replacement.contract]),
    (``Exchange.Family.substituteIssued, ``Exchange.Family.substituteIssuedFromSpec,
      [``Proofs.recoverAt,``Proofs.fromPrefix,``Bridges.CoreChange.issued]),
    (``PSDatePm.Config.qualifiedRecovery, ``Bridges.Applications.ps,
      [``PSDatePm.Config.recoveryFromSpec,``Applications.PS.installation,``Applications.DatePm.wordQualified,``DatePm.qualified]),
    (``BbsDatePm.Config.qualifiedRecovery, ``Bridges.Applications.bbs,
      [``BbsDatePm.Config.recoveryFromSpec,``Applications.BBS.installation,``Applications.DatePm.wordQualified,``DatePm.qualified]),
    (``SharpVec.WithPm.qualifiedRecovery, ``Bridges.Applications.sharp,
      [``SharpVec.WithPm.recoveryFromSpec,``Applications.BBSSharp.linked,``Applications.DatePm.native,``Proofs.Native.certify,``DatePm.qualified])]
  for (old,root,need) in checks do
    let a ← getConstInfo old
    let b ← getConstInfo root
    unless a.levelParams == b.levelParams && a.type.equal b.type do
      throwError "Changed type {old} vs {root}"
    let mut seen : NameSet := {}
    let mut todo := #[root]
    let mut pos := 0
    while pos < todo.size do
      let n := todo[pos]!
      pos := pos + 1
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing {n}"
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then todo := todo.push dep
    for n in need do
      unless seen.contains n do throwError "Missing dependency {n} for {root}"
    if seen.contains old then throwError "Reused original result {old}"
    logInfo m!"PASS {root} exact type, original result excluded, required {need}"
