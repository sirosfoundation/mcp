import CredProofs.Theory.Append.All
import CredProofs.Results.VI
import Lean

/-! Supplemental independent-setup audit. Keep references occurring in both
the type and the body on both lists. An import alone establishes neither. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  let mut extra := 0
  let mut names : NameSet := {}
  let mut endpoints : NameSet := {}
  for row in ((← IO.FS.readFile "Evidence/Addition.tsv").splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let fields := (row.splitOn "\t").toArray
    let s := fields[1]!.toName
    let t := fields[2]!.toName
    if endpoints.contains s then throwError "duplicate {s}"
    endpoints := endpoints.insert s
    let some (.defnInfo prop) := env.find? s | throwError "missing {s}"
    let some (.thmInfo res) := env.find? t | throwError "missing {t}"
    unless prop.type == mkSort .zero && res.type == mkConst s do
      throwError "exact proposition check failed for {s} and {t}"
    let ax ← collectAxioms t
    IO.println s!"CHECKED {fields[0]!} {s} {t} {ax}"
  unless endpoints.toList.length == 12 do throwError "incomplete endpoint list"
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless m.toString.startsWith "CredProofs." do continue
    for p in ["Schemes.", "Security.", "Applied.", "Paper.Concrete."] do
      if m.toString.startsWith ("CredProofs." ++ p) then throwError "concrete import {m}"
    modules := modules + 1
    for n in env.header.moduleData[i]!.constNames do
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
          if env.header.moduleNames[ix.toNat]!.toString.startsWith "CredProofs." then
            if d.type.getUsedConstants.contains k then refs := refs.push ("t" ++ k.toString)
            if body.contains k then refs := refs.push ("v" ++ k.toString)
      let kind := if d.isTheorem then "thm" else "data"
      IO.println (String.intercalate "\t" (["DECL", owner.toString, kind, n.toString] ++ refs.toList))
      if owner.toString.startsWith "CredProofs.Theory.Append." then extra := extra + 1
      count := count + 1
  IO.println s!"ADDITION PASS {count} distinct declarations in {modules} modules, {extra} in the new proofs"
