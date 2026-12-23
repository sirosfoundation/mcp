import CredProofs.Results.V
import Lean

/-! Inspect the proof closure separately from the statement-only inventory. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut count := 0
  let mut mods := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.toString.startsWith "CredProofs." then
      if m.toString.startsWith "CredProofs.Schemes." ||
          m.toString.startsWith "CredProofs.Paper.Concrete." then
        throwError "generic proofs reached concrete module {m}"
      mods := mods + 1
      for n in env.header.moduleData[i]!.constNames do
        let some d := env.find? n | throwError "missing declaration {n}"
        if d.isUnsafe || d.isAxiom || d.type.hasSorry then throwError "forbidden {n}"
        if let some body := d.value? then
          if body.hasSorry then throwError "admitted body {n}"
        for ax in ← collectAxioms n do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {n}"
        count := count + 1
  let mut targets : NameSet := {}
  let mut aliases := 0
  let mut total := 0
  for line in ((← IO.FS.readFile "Evidence/Proofs.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    if fields[0]! == "VII" then continue
    let s := fields[1]!.toName
    let t := fields[2]!.toName
    if targets.contains s then throwError "duplicate result {s}"
    targets := targets.insert s
    let some (.defnInfo prop) := env.find? s | throwError "expected statement {s}"
    if prop.type != mkSort .zero then throwError "not a proposition {s}"
    let some (.thmInfo res) := env.find? t | throwError "expected theorem {t}"
    unless res.type == mkConst s do throwError "different statement for {t}"
    if fields[3]! != "-" then
      let a := fields[3]!.toName
      let some (.thmInfo al) := env.find? a | throwError "missing registry theorem {a}"
      unless al.type == mkConst s && al.value.getUsedConstants.contains t do
        throwError "alias does not reference its declared implementation {a}"
      aliases := aliases + 1
    total := total + 1
    IO.println s!"CHECKED {s} {t}"
  unless total == 70 && aliases == 16 do throwError "incomplete Sections IV to VI coverage"
  IO.println s!"PROOFS PASS {total} statements, {aliases} headline names, {count} declarations in {mods} modules"
