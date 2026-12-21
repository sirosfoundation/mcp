import Lean

/-! Run each focused audit in its own elaboration environment and compare
its output with the recorded inventory. The aggregate inventory inspects
the complete library, the paper modules and the verification entry point. -/

private def frozen := ["CheckFamilyDependencies", "CheckPSDateDependencies", "CheckHeldDependencies",
  "CheckPSShowGate", "CheckPSAfterShows", "CheckEntitledFamilies", "CheckSharpOnePass"]

private def extension := ["CheckBbsMixDependencies", "CheckBbsMixInterface",
  "CheckMixReporters", "CheckPSMultiDependencies", "CheckPSMultiInterface",
  "CheckSharpMixDependencies", "CheckSharpMixInterface", "CheckThreeMix"]

private def refinements := ["CheckAttribution", "CheckGrouped", "CheckVerificationStep", "CheckEager"]

private def named := ["CheckBbsMix", "CheckMixInstallation", "CheckMultiLive",
  "CheckMultiPilot", "CheckMultiService", "CheckPSMultiClaims", "CheckPSMultiService",
  "CheckSharpMix"]

private def runCheck (file : String) : IO (List String) := do
  IO.println s!"Checking {file}"
  let result ← IO.Process.output { cmd := "lean", args :=
    #["-j4", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", file] }
  IO.print result.stdout
  IO.eprint result.stderr
  unless result.exitCode == 0 do
    throw <| IO.userError s!"Failed check in {file}"
  return result.stdout.splitOn "\n"

private def rows (name : String) : IO (List String) := do
  let data ← IO.FS.readFile ("Evidence/" ++ name ++ ".tsv")
  return ((data.splitOn "\n").drop 1).filter (!·.isEmpty)

private def checkDependencies : IO Unit := do
  let files := frozen.map (fun n => "Audit/Frozen/" ++ n ++ ".lean") ++
    extension.map (fun n => "Audit/OptionC/" ++ n ++ ".lean") ++
    refinements.map (fun n => "Audit/" ++ n ++ ".lean")
  let data ← rows "Controls"
  for line in data do
    let [script, _, _, _] := line.splitOn "\t" | throw <| IO.userError "Malformed dependency row"
    unless files.contains script do throw <| IO.userError s!"Unscheduled audit {script}"
  for file in files do
    let mut expected : List String := []
    for line in data do
      let [script, relation, decl, number] := line.splitOn "\t"
        | throw <| IO.userError "Malformed dependency control"
      if file != script then continue
      let some n := number.toNat? | throw <| IO.userError "Malformed count"
      if n == 0 then throw <| IO.userError "Zero dependency count"
      expected := List.replicate n (relation ++ " " ++ decl) ++ expected
    let out ← runCheck file
    let actual := out.filter fun l => l.startsWith "required " || l.startsWith "excluded "
    unless out.any (·.startsWith "PASS ") && !expected.isEmpty &&
        expected.mergeSort == actual.mergeSort do
      throw <| IO.userError s!"Dependency inventory changed in {file}"
    IO.println s!"Matched {actual.length} controls in {file}"
  IO.println s!"PASS all {files.length} dependency and interface checks"

private def checkNamed : IO Unit := do
  let data ← rows "OptionC"
  let mut total := 0
  for script in named do
    let file := "Audit/OptionC/" ++ script ++ ".lean"
    let mut expected : List String := []
    for line in data do
      let [path, name] := line.splitOn "\t" | throw <| IO.userError "Malformed named row"
      if path == file then expected := name :: expected
    let out ← runCheck file
    let mut actual : List String := []
    for line in out do
      if line.startsWith "'" then
        let name := ((line.drop 1).toString.splitOn "' ").headD ""
        unless line.contains "' depends on axioms:" ||
            line.contains "' does not depend on any axioms" do
          throw <| IO.userError s!"Unexpected output in {file}: {line}"
        actual := name :: actual
    unless !expected.isEmpty && expected.mergeSort == actual.mergeSort do
      throw <| IO.userError s!"Named output changed in {file}"
    total := total + actual.length
    IO.println s!"Matched {actual.length} names in {file}"
  unless total == data.length && total == 285 do
    throw <| IO.userError s!"Unexpected named audit count {total}"
  IO.println s!"PASS {total} named extension checks in {named.length} scripts"

def main (args : List String) : IO UInt32 := do
  unless args == [] || args == ["dependencies"] || args == ["inventory"] || args == ["named"] do
    IO.eprintln "Use lake exe audit [dependencies | inventory | named]"
    return 2
  if args == [] || args == ["inventory"] then
    let out ← runCheck "Audit/Inventory.lean"
    unless out.contains "PASS inventory" do throw <| IO.userError "Incomplete declaration audit"
  if args == [] || args == ["dependencies"] then checkDependencies
  if args == [] || args == ["named"] then checkNamed
  if args == [] then IO.println "PASS full artifact audit"
  return 0
