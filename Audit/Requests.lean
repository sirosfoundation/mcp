import CredProofs.Results.Requests
import Lean

/-! Check the exact proposition at each alias and the proof it uses. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  for row in ((← IO.FS.readFile "Evidence/Requests.tsv").splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let fields := (row.splitOn "\t").toArray
    let p := fields[1]!.toName
    let impl := fields[2]!.toName
    let name := fields[3]!.toName
    let some (.defnInfo stmt) := env.find? p | throwError "absent proposition {p}"
    let some (.thmInfo _) := env.find? impl | throwError "absent implementation {impl}"
    let some (.thmInfo decl) := env.find? name | throwError "absent registry name {name}"
    unless stmt.type == mkSort .zero && decl.type == mkConst p && decl.value == mkConst impl do
      throwError "changed registration {name}"
    if seen.contains name then throwError "duplicate registration {name}"
    seen := seen.insert name
    IO.println s!"REGISTERED {fields[0]!} {name} {← collectAxioms name}"
  unless seen.toList.length == 7 do throwError "incomplete request registry"
  for row in ((← IO.FS.readFile "Evidence/RequestTests.tsv").splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let fields := (row.splitOn "\t").toArray
    let n := fields[1]!.toName
    let some (.thmInfo _) := env.find? n | throwError "missing regression {n}"
    if seen.contains n then throwError "duplicate test {n}"
    seen := seen.insert n
    IO.println s!"REGRESSION {fields[0]!} {n} {← collectAxioms n}"
  unless seen.toList.length == 14 do throwError "incomplete tests"
