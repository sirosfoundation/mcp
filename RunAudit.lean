import Lean

/-! Run the Lean checks sequentially, with each historical check in its own
environment. The aggregate gate inspects the actual declarations in Paper.
Run this executable at the Lake package root. -/

private def checks : List String :=
  ["CheckFamilyDependencies", "CheckPSDateDependencies", "CheckHeldDependencies",
   "CheckPSShowGate", "CheckPSAfterShows", "CheckEntitledFamilies", "CheckSharpOnePass"]

private def expectedControls (file : String) : IO (List String) := do
  let data ← IO.FS.readFile "Evidence/Controls.tsv"
  let mut expected : List String := []
  for line in (data.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [script, relation, decl, number] := line.splitOn "\t"
      | throw <| IO.userError "Malformed dependency control"
    if file != script then continue
    let some n := number.toNat? | throw <| IO.userError "Malformed count"
    expected := List.replicate n (relation ++ " " ++ decl) ++ expected
  return expected

private def runCheck (file pass : String) : IO Unit := do
  IO.println s!"Checking {file}"
  let result ← IO.Process.output { cmd := "lean", args :=
    #["-j4", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", file] }
  IO.print result.stdout
  IO.eprint result.stderr
  unless result.exitCode == 0 && result.stdout.contains pass do
    throw <| IO.userError s!"Failed check in {file}"

  if file.startsWith "Audit/Frozen/" then
    let expected ← expectedControls file
    let actual := (result.stdout.splitOn "\n").filter fun l =>
      l.startsWith "required " || l.startsWith "excluded "
    unless !expected.isEmpty && expected.mergeSort == actual.mergeSort do
      throw <| IO.userError s!"Dependency inventory changed in {file}"
    IO.println s!"Matched {actual.length} controls in {file}"

def main (args : List String) : IO UInt32 := do
  unless args == [] || args == ["dependencies"] || args == ["inventory"] do
    IO.eprintln "Use lake exe audit [dependencies | inventory]"
    return 2
  if args != ["inventory"] then
    for name in checks do
      runCheck ("Audit/Frozen/" ++ name ++ ".lean") "PASS "
    IO.println "PASS all seven dependency checks"
  if args != ["dependencies"] then
    runCheck "Audit/Inventory.lean" "PASS inventory"
  return 0
