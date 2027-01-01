import P2.Verified
import Lean

/-! Inspect every loaded first-party module. Retain distinct declarations
and both types and (including opaque theorems) bodies. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut count := 0
  let mut emissions := 0
  let mut modules := 0
  let mut names : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless m.toString.startsWith "P2." || m.toString == "CredProofs" || m.toString.startsWith "CredProofs." do continue
    modules := modules + 1
    IO.println s!"MODULE\t{m}"
    for n in env.header.moduleData[i]!.constNames do
      emissions := emissions + 1
      if names.contains n then continue
      names := names.insert n
      let some d := env.find? n | throwError "missing declaration {n}"
      let some j := env.getModuleIdxFor? n | throwError "missing owner {n}"
      let owner := env.header.moduleNames[j.toNat]!
      if d.isUnsafe || d.isAxiom || d.type.hasSorry then throwError "forbidden {n}"
      if let some v := d.value? (allowOpaque := true) then
        if v.hasSorry then throwError "admitted body {n}"
      for ax in ← collectAxioms n do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {n}"
      let mut refs : Array String := #[]
      let body := (d.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
      for k in d.getUsedConstantsAsSet do
        if let some ix := env.getModuleIdxFor? k then
          if env.header.moduleNames[ix.toNat]!.toString.startsWith "CredProofs." ||
              env.header.moduleNames[ix.toNat]!.toString.startsWith "P2." then
            if d.type.getUsedConstants.contains k then refs := refs.push ("t" ++ k.toString)
            if body.contains k then refs := refs.push ("v" ++ k.toString)
      let kind := if d.isTheorem then "thm" else "data"
      let span ← findDeclarationRanges? n
      let start := (span.map (·.selectionRange.pos.line)).getD 0
      let finish := (span.map (·.range.endPos.line)).getD 0
      IO.println (String.intercalate "\t" (["DECL", owner.toString, kind, n.toString, toString start, toString finish] ++ refs.toList))
      if owner.toString.startsWith "P2." && !n.isInternal && d.isTheorem then
        let axioms ← collectAxioms n
        IO.println (String.intercalate "\t" ["RAW", n.toString, (reprStr d.type).replace "\n" " "])
        let sig := (← withOptions (fun opts => opts.setBool `pp.proofs true) (Meta.ppExpr d.type)).pretty 220
        IO.println (String.intercalate "\t" ["TYPE",n.toString,
          String.intercalate "," (axioms.toList.map Name.toString),sig.replace "\n" " "])
      count := count + 1
  IO.println s!"TOTAL\t{modules}\t{count}\t{emissions}"
