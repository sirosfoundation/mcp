import Lean

/-! Produce a fresh, separately attributed review tree. Run only on the approved
identified edition. The explicit input list excludes history and build products.
The only Lean changes are first-party attribution, one line per affected file.
Use the external distribution checks and compare both builds before release. -/

private def markers := ["siros", "altmann", "etsi-ts-1194762", "9950-proof",
  "/users/", "/home/", "file://", "git@", "modular-bbs-paper", "ocmp-", "codex/",
  "20fd9425", "cc0139a1", "ed614877", "4965dc1b", "peters-macbook-pro"]

private def safe (path text : String) : IO Unit := do
  let lower := path.toLower ++ "\n" ++ text.toLower
  if markers.any (fun m => lower.contains m) then
    throw <| IO.userError s!"Identifying material remains in {path}"

private def source (path : String) : Bool :=
  path.endsWith ".lean" && (path.startsWith "Lib/" || path.startsWith "Audit/Frozen/" ||
    path.startsWith "Audit/OptionC/" || path.startsWith "Audit/Check" ||
    path.startsWith "Attribution/" || path.startsWith "Holders/" || path.startsWith "Verify/")

private def sanitize (path text : String) : IO String := do
  if path == "NOTICE" || path.startsWith "Licenses/" then
    let s := text.replace "The SIROS\nFoundation" "Anonymous\nsubmitters"
    return s.replace "The SIROS Foundation" "Anonymous submitters"
  if path == "Lib/Star/Table/Counted.lean" then
    let line := "Modified by The SIROS Foundation, 2026:"
    unless text.contains line && text.contains "Copyright (c) 2026 Quang Dao." do
      throw <| IO.userError "Unexpected adapted-file notice"
    return text.replace line "Modified by Anonymous submitters, 2026:"
  if source path then
    let header := "-- Copyright (c) 2026 The SIROS Foundation\n"
    unless text.startsWith header do throw <| IO.userError s!"Unexpected header in {path}"
    return "-- Copyright (c) 2026 Anonymous submitters\n" ++ (text.drop header.length).toString
  return text

private def writeChecked (dest : System.FilePath) (path text : String) : IO Unit := do
  safe path text
  let file := dest / path
  if ← file.pathExists then throw <| IO.userError s!"Duplicate item {path}"
  if let some parent := file.parent then IO.FS.createDirAll parent
  IO.FS.writeFile file text

private def reviewRows (digests : Std.HashMap String String) : IO String := do
  let text ← IO.FS.readFile "Evidence/Claims.tsv"
  let header :: rows := text.splitOn "\n" | throw <| IO.userError "Missing header"
  let mut out := header ++ "\n"
  for row in rows do
    if row.isEmpty then continue
    let fields := (row.splitOn "\t").toArray
    unless fields.size == 12 do throw <| IO.userError "Malformed evidence index"
    let some hash := digests[fields[4]!]?
      | throw <| IO.userError s!"Missing review digest for {fields[4]!}"
    let fields := fields.set! 6 hash |>.set! 7 "-" |>.set! 9 "-" |>.set! 11 "-"
    out := out ++ String.intercalate "\t" fields.toList ++ "\n"
  return out

private def hashes (dest : System.FilePath) (files : Array String) :
    IO (Std.HashMap String String) := do
  let mut result : Std.HashMap String String := {}
  let mut out := ""
  for pos in [0:files.size:128] do
    let chunk := files.extract pos (pos + 128)
    let run ← IO.Process.output { cmd := "sha256sum", cwd := some dest, args := #["--"] ++ chunk }
    unless run.exitCode == 0 do throw <| IO.userError run.stderr
    for line in run.stdout.splitOn "\n" do
      if line.isEmpty then continue
      let [hash, name] := line.splitOn "  " | throw <| IO.userError "Bad checksum row"
      unless hash.length == 64 && chunk.contains name && !result.contains name do
        throw <| IO.userError s!"Bad checksum for {name}"
      result := result.insert name hash
      out := out ++ line ++ "\n"
  unless result.size == files.size do throw <| IO.userError "Incomplete source inventory"
  writeChecked dest "Evidence/Source.sha256" out
  return result

def main (args : List String) : IO UInt32 := do
  let [target] := args | throw <| IO.userError "Provide a new review directory"
  let dest : System.FilePath := target
  if ← dest.pathExists then throw <| IO.userError "Refusing to overwrite an existing path"
  let manifest ← IO.FS.readFile "Review/Inputs.txt"
  IO.FS.createDir dest
  let mut copied := 0
  let mut sources := #[]
  let mut metadata := #[]
  for path in manifest.splitOn "\n" do
    if path.isEmpty then continue
    if (path.splitOn "/").any (fun c => c.isEmpty || c.startsWith ".") then
      throw <| IO.userError s!"Invalid input {path}"
    if path == "Evidence/Claims.tsv" || path == "Evidence/Source.sha256" then
      metadata := metadata.push path
      continue
    let name := if path == "Review/Instructions.md" then "README.md" else path
    let input ← IO.FS.readFile path
    let text ← sanitize path input
    unless input.utf8ByteSize == text.utf8ByteSize do
      throw <| IO.userError s!"Attribution edit changed byte offsets in {path}"
    writeChecked dest name text
    if source path then sources := sources.push path
    copied := copied + 1
  unless sources.size == 2041 && metadata == #["Evidence/Claims.tsv", "Evidence/Source.sha256"] do
    throw <| IO.userError "Unexpected proof or evidence manifest"
  let table ← hashes dest sources
  writeChecked dest "Evidence/Claims.tsv" (← reviewRows table)
  IO.println s!"PASS review staging, {copied+2} files, {sources.size} proof and script digests"
  IO.println "Inspect the archive, build the extracted copy, run the audit and compare both environments."
  return 0
