import Bridges.StatementCorrespondence.Replacement
import Lean

open Lean
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
set_option maxHeartbeats 0

run_meta do
  let env ← getEnv
  for (root,need,deny) in [
      (``Bridges.Replacement.plan, [``Family.report, ``Family.result],
        [``Family.rule,``Family.compare]),
      (``Bridges.Replacement.replacement, [``Proofs.recoverAt, ``Family.compare,
        ``Family.coreFee,``Family.familyFee,``Join.bindingLaw,``Join.joinedLaw],
        [``Family.substitute,``Family.recover,``Join.bound,``Family.substituteIssued])] do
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
      unless seen.contains n do throwError "Missing dependency {n}"
      logInfo m!"required {n}"
    for n in deny do
      if seen.contains n then throwError "Unexpected dependency {n}"
      logInfo m!"excluded {n}"
    logInfo m!"PASS {root}"
#print axioms Bridges.Replacement.contract
#print axioms Bridges.Replacement.replacement
