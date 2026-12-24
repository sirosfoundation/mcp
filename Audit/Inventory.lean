import CredProofs.Results.Concrete
import Lean

/-! Inspect module emissions and the owner used when resolving each constant.
    Keep repeated emissions separate, including generated equation lemmas. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut count : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.toString.startsWith "CredProofs." then
      for n in env.header.moduleData[i]!.constNames do
        let some d := env.find? n | throwError "absent {n}"
        let some j := env.getModuleIdxFor? n | throwError "no owner {n}"
        let resolved := env.header.moduleNames[j.toNat]!
        let mut deps : Array String := #[]
        for k in d.getUsedConstantsAsSet do
          if let some ix := env.getModuleIdxFor? k then
            if env.header.moduleNames[ix.toNat]!.toString.startsWith "CredProofs." then
              let a := if d.type.getUsedConstants.contains k then "t" else "v"
              deps := deps.push (a ++ k.toString)
        IO.println ("ENTRY\t" ++ m.toString ++ "\t" ++ n.toString ++ "\t" ++ resolved.toString ++
          "\t" ++ String.intercalate "\t" deps.toList)
        count := count + 1
  IO.println s!"INVENTORY {count}"
