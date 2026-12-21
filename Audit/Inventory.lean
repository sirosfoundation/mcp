import Verification
import Lean

/-! Validate the local evidence tables in the elaborated environment. This check
also inspects internal declarations of the retained first-party modules. It does
not classify uses of a theorem from the spelling of its name. For dependency
direction and allowed exceptions see the focused checks under Audit/. -/

open Lean Elab Command
open Paper.Reuse.Matrix

set_option maxHeartbeats 0

private def lines (path : String) : IO (List String) := do
  return ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)

private def table (file : String) (width count : Nat) : IO (List (Array String)) := do
  let rows := (← lines ("Evidence/" ++ file ++ ".tsv")).drop 1
  unless rows.length == count do
    throw <| IO.userError s!"{file} expected {count} rows, found {rows.length}"
  rows.mapM fun row => do
    let fields := (row.splitOn "\t").toArray
    unless fields.size == width do throw <| IO.userError s!"Malformed row in {file}: {row}"
    return fields

private def homeModule (env : Environment) (n : Name) : CommandElabM Name := do
  let some i := env.getModuleIdxFor? n | throwError "No imported module for {n}"
  return env.header.moduleNames[i.toNat]!

private def requireEntry (env : Environment) (n : Name) : CommandElabM ConstantInfo := do
  let some ci := env.find? n | throwError "Missing declaration {n}"
  return ci

private def shortTag {α : Type} [Repr α] (x : α) : String :=
  ((reprStr x).splitOn ".").getLast!

private def checkEvidence (env : Environment) : CommandElabM Unit := do
  let mut byId : NameMap Name := {}
  let mut names : NameSet := {}
  for row in ← table "Claims" 12 652 do
    let key := row[0]!.toName
    let n := row[2]!.toName
    let md ← homeModule env n
    let _ ← requireEntry env n
    unless md == row[3]!.toName do throwError "{n} expected {row[3]!}, found {md}"
    let file := "Lib/" ++ md.toString.replace "." "/" ++ ".lean"
    unless file == row[4]! do throwError "Wrong source for {n}"
    if byId.contains key || names.contains n then throwError "Repeated claim {key} {n}"
    byId := byId.insert key n
    names := names.insert n
  logInfo "PASS 629 index entries and 23 supplemental locations resolve in their original modules"
  let mut redirects : NameMap Name := {}
  for row in ← table "EntryPoints" 5 59 do
    let name := row[0]!.toName
    let target := row[1]!.toName
    unless byId.find? row[3]!.toName == some target do throwError "Wrong claim for {name}"
    unless (← homeModule env name) == row[2]!.toName do throwError "Wrong module for {name}"
    let .thmInfo aliasInfo ← requireEntry env name | throwError "{name} must be a theorem"
    let .thmInfo original ← requireEntry env target | throwError "{target} must be a theorem"
    unless aliasInfo.levelParams == original.levelParams && aliasInfo.type == original.type &&
        aliasInfo.value == mkConst target (original.levelParams.map Level.param) do
      throwError "{name} is not an exact reference to {target}"
    if redirects.contains name then throwError "Duplicate alias {name}"
    redirects := redirects.insert name target
  logInfo "PASS 59 theorem references preserve universe parameters, types and direct proof references"
  let rows ← table "Matrix" 8 20
  for (op, prop) in cells do
    let [row] := rows.filter fun row => row[0]! == shortTag op && row[1]! == shortTag prop
      | throwError "Missing or duplicate matrix cell {repr op} / {repr prop}"
    let cited := row[4]!.toName
    unless row[2]! == shortTag (route op prop) && row[3]!.toName == reference op &&
        redirects.find? (reference op) == some cited && byId.find? row[5]!.toName == some cited do
      throwError "Mismatched matrix reference {row[0]!} / {row[1]!}"
  logInfo "PASS 20 distinct matrix cells, route labels, theorem aliases and claim identifiers"
  let mut controls : NameSet := {}
  let mut positive : Nat := 0
  let mut negative : Nat := 0
  for row in ← table "Controls" 4 1114 do
    let n := row[2]!.toName
    let _ ← requireEntry env n
    controls := controls.insert n
    let some occurrences := row[3]!.toNat? | throwError "Bad control count"
    match row[1]! with
    | "required" => positive := positive + occurrences
    | "excluded" => negative := negative + occurrences
    | _ => throwError "Unknown control"
  unless controls.toList.length == 527 && positive == 1550 && negative == 971 do
    throwError "Unexpected control inventory"
  logInfo "PASS all 527 distinct control names resolve, 1550 required and 971 excluded occurrences"

private def checkLibrary (env : Environment) : CommandElabM Unit := do
  let mut checkedNames : NameSet := {}
  for row in ← table "OptionC" 2 285 do
    let n := row[1]!.toName
    if checkedNames.contains n then throwError "Duplicate Option C declaration {n}"
    let _ ← requireEntry env n
    checkedNames := checkedNames.insert n
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Name := [`Star, `StarSharp, `Socket, `Agm, `Pseudonym, `DeviceBinding]
  let extraRoots : List Name := [`Attribution, `Holders, `Verify]
  let manifest := (← lines "Evidence/Modules.txt").map String.toName
  let extensions := (← lines "Evidence/ExtensionModules.txt").map String.toName
  let mut expected : NameSet := {}
  for m in manifest do
    if expected.contains m then throwError "Duplicate module {m}"
    expected := expected.insert m
  unless manifest.length == 1979 do throwError "Library manifest length changed"
  for n in checkedNames do
    let md ← homeModule env n
    unless expected.contains md do throwError "Untracked home module {md} of {n}"
  logInfo "PASS 285 distinct Option C names in the audited library"
  unless extensions.length == 35 do throwError "Extension manifest length changed"
  for m in extensions do
    unless extraRoots.any (·.isPrefixOf m) do throwError "Invalid extension module {m}"
    if expected.contains m then throwError "Duplicate module {m}"
    expected := expected.insert m
  let mut count : Nat := 0
  let mut extra : Nat := 0
  let mut paper : Nat := 0
  for m in env.header.moduleNames do
    if roots.any (·.isPrefixOf m) then
      unless expected.contains m do throwError "Unexpected library module {m}"
      count := count + 1
    if extraRoots.any (·.isPrefixOf m) then
      unless expected.contains m do throwError "Unexpected extension module {m}"
      extra := extra + 1
    if (`Paper).isPrefixOf m then paper := paper + 1
  unless count == manifest.length && extra == extensions.length && paper == 22 do
    throwError "Loaded {count} library, {extra} extension and {paper} paper modules"
  let mut libraryDecls : Nat := 0
  let mut paperDecls : Nat := 0
  let mut internal : Nat := 0
  let mut denied : Nat := 0
  let mut entryDecls : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[idx.toNat]!
    if expected.contains md then libraryDecls := libraryDecls + 1
    else if (`Paper).isPrefixOf md then paperDecls := paperDecls + 1
    else if md == `Verification then entryDecls := entryDecls + 1
    else continue
    if name.isInternal then internal := internal + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        if denied < 12 then logError m!"{md} / {name} depends on {ax}"
        denied := denied + 1
  if denied != 0 then throwError "Found {denied} disallowed dependencies"
  logInfo m!"PASS {count} library, {extra} extension and {paper} paper modules"
  logInfo m!"PASS {libraryDecls} library and extension declarations, {paperDecls} paper declarations, including {internal} internal names"
  logInfo m!"PASS {entryDecls} verification declarations and {libraryDecls+paperDecls+entryDecls} total"
  logInfo m!"Allowed axioms {allowed}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  checkEvidence env
  checkLibrary env
  logInfo "PASS inventory"
