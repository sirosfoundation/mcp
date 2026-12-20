import Lean

/-! Prepare a separate review tree. The export intentionally preserves legal
notices and all Lean source bytes. Exit 3 requires a human attribution review. -/

private def reviewRows (text : String) : IO String := do
  let header :: rows := text.splitOn "\n" | throw <| IO.userError "Missing header"
  let mut out := header ++ "\n"
  for row in rows do
    if row.isEmpty then continue
    let fields := (row.splitOn "\t").toArray
    unless fields.size == 12 do throw <| IO.userError "Malformed evidence index"
    let fields := fields.set! 7 "-" |>.set! 9 "-" |>.set! 11 "-"
    out := out ++ String.intercalate "\t" fields.toList ++ "\n"
  return out

private def markers := ["siros", "etsi-ts-1194762", "/users/", "/home/", "file://",
  "git@", "github.com/sirosfoundation/", "github.com/altmannpeter/"]

def main (args : List String) : IO UInt32 := do
  let [target] := args | throw <| IO.userError "Provide one new staging directory"
  let destination : System.FilePath := target
  if ← destination.pathExists then throw <| IO.userError "Refusing to overwrite an existing path"
  let manifest ← IO.FS.readFile "Review/Inputs.txt"
  IO.FS.createDir destination
  let mut copied : Nat := 0
  let mut flagged : Nat := 0
  for source in manifest.splitOn "\n" do
    if source.isEmpty then continue
    if (source.splitOn "/").any (fun c => c.isEmpty || c.startsWith ".") then
      throw <| IO.userError "Only public relative files are allowed"
    let dest := destination / (if source == "Review/Instructions.md" then "README.md" else source)
    if ← dest.pathExists then throw <| IO.userError s!"Duplicate item {source}"
    let text ← IO.FS.readFile source
    let text ← if source == "Evidence/Claims.tsv" then reviewRows text else pure text
    if let some parent := dest.parent then IO.FS.createDirAll parent
    IO.FS.writeFile dest text
    copied := copied + 1
    let lower := text.toLower
    if markers.any (fun m => lower.contains m) then
      IO.println s!"Review required {source}"
      flagged := flagged + 1
  IO.println s!"Staged {copied} files, {flagged} require review"
  if flagged > 0 then
    IO.eprintln "HOLD. Attribution or identifying material remains. Do not distribute as anonymous."
    return 3
  IO.println "No configured marker found. Independent review and a separate build are still required."
  return 0
