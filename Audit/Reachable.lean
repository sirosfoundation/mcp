import CredProofs.Statements
import Lean

/- Trace compiled constants in both types and values. Roots are closed
   propositions in the paper modules, then the three registration goals. Imports by themselves do not count. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut todo : List Name := []
  for i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i]!.toString.startsWith "CredProofs.Paper." then
      for n in env.header.moduleData[i]!.constNames do
        if let some (.defnInfo d) := env.find? n then
          if d.type == mkSort .zero then todo := n :: todo
  unless todo.length == 107 do throwError "paper goal count {todo.length}"
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.find? n | throwError "absent {n}"
    for k in d.getUsedConstantsAsSet do
      if let some i := env.getModuleIdxFor? k then
        if env.header.moduleNames[i.toNat]!.toString.startsWith "CredProofs." then
          todo := k :: todo
  let paper := seen
  todo := [`CredProofs.Schemes.Provider.bbsDecomposes, `CredProofs.Schemes.Provider.psDecomposes,
    `CredProofs.Schemes.Provider.sharpDecomposes]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.find? n | throwError "absent {n}"
    for k in d.getUsedConstantsAsSet do
      if let some i := env.getModuleIdxFor? k then
        if env.header.moduleNames[i.toNat]!.toString.startsWith "CredProofs." then
          todo := k :: todo
  let onlySupport := ["Profile.keyed","Provider.sharpDecomposes","BBS.generatorRelation",
    "Provider.ps","Provider.sharp","Provider.psDecomposes","BBS.coincidence","Provider.bbsDecomposes",
    "Provider.bbs","BBS.keyException"].map fun s => ("CredProofs.Schemes." ++ s).toName
  let mut added := 0
  let mut absent := 0
  let mut concrete := 0
  for line in ((← IO.FS.readFile "Evidence/declarations.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let row := (line.splitOn "\t").toArray
    let n := row[0]!.toName
    let some i := env.getModuleIdxFor? n | throwError "not found {n}"
    if env.header.moduleNames[i.toNat]! != row[1]!.toName then
      throwError "wrong owner module {n}"
    if row[1]!.startsWith "CredProofs.Schemes." then
      concrete := concrete + 1
      if !paper.contains n then
        unless onlySupport.contains n do throwError "lost paper coverage {n}"
        IO.println s!"REGISTRATION ONLY {n}"
        added := added + 1
      unless seen.contains n do
        IO.println s!"UNREACHED {n}"
        absent := absent + 1
  unless concrete == 249 && added == onlySupport.length do throwError "unexpected split {concrete}/{added}"
  unless absent == 0 do throwError "{absent} unreached concrete declarations"
  IO.println s!"REACH PASS {concrete} concrete declarations"
