import CredProofs.Statements
import Lean

/-! Check all compiled declarations in the imported first-party modules,
    including generated recursors, equation lemmas and auxiliaries. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut count := 0
  let mut mods := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.toString.startsWith "CredProofs." then
      mods := mods + 1
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n | throwError "absent declaration {n}"
        if ci.isUnsafe then throwError "unsafe {n}"
        if ci.isAxiom then throwError "local axiom {n}"
        let axs ← collectAxioms n
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {n}"
        count := count + 1
      IO.println s!"MODULE {m}"
  if count == 0 then throwError "empty surface"
  IO.println s!"AXIOMS PASS {count} declarations in {mods} modules"

/- A statement must be a closed Prop definition. Check the indexed case
   by reduction against its recorded conjunction, without proving any case. -/
open Lean Meta in
run_meta do
  let env ← getEnv
  let mut entries := #[]
  let mut interfaces := 0
  for line in ((← IO.FS.readFile "Evidence/Statements.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    let n := fields[0]!.toName
    let some (.defnInfo d) := env.find? n | throwError "expected def {n}"
    if d.value.hasSorry then throwError "admission in {n}"
    let some j := env.getModuleIdxFor? n | throwError "no module {n}"
    if env.header.moduleNames[j.toNat]! != fields[1]!.toName then
      throwError "module mismatch {n}"
    if fields[3]! == "interface" then
      unless (n.toString.startsWith "CredProofs.Paper.Def." ||
        n.toString.startsWith "CredProofs.Paper.Reuse.") && d.type != mkSort .zero do
        throwError "unexpected interface classification {n}"
      interfaces := interfaces + 1
    else
      if d.type != mkSort .zero then throwError "not a closed Prop {n}"
      entries := entries.push n
  unless interfaces == 21 do throwError "incomplete interfaces"
  let mut cases := 0
  for line in ((← IO.FS.readFile "Evidence/Matrix.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    let op := mkConst ("CredProofs.Paper.Reuse.Operation." ++ fields[0]!).toName
    let kind := mkConst ("CredProofs.Paper.Reuse.Property." ++ fields[1]!).toName
    let term := mkApp2 (mkConst `CredProofs.Paper.Reuse.cell) op kind
    let mut want : Option Expr := none
    for atom in (fields.back!.splitOn " ").reverse do
      let n := ("CredProofs.Paper." ++ atom).toName
      unless entries.contains n do throwError "missing conjunct {n}"
      want := some (match want with
        | none => mkConst n
        | some rest => mkApp2 (mkConst `And) (mkConst n) rest)
    let some goal := want | throwError "empty case"
    unless ← isDefEq term goal do throwError "case mismatch {term}"
    cases := cases + 1
  if cases != 20 then throwError "missing matrix cell"
  for line in ((← IO.FS.readFile "Evidence/Labels.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    if !fields[5]!.isEmpty && !env.contains fields[5]!.toName then
      throwError "missing label destination {fields[5]!}"
  unless entries.contains `CredProofs.Paper.Prop.afterShows do
    throwError "missing interleaved attribution statement"
  unless (entries.filter fun n => n.toString.startsWith "CredProofs.Paper.").size == 108 do
    throwError "original paper scope changed"
  for goal in [`CredProofs.Schemes.Provider.psDecomposes, `CredProofs.Schemes.Provider.bbsDecomposes,
      `CredProofs.Schemes.Provider.sharpDecomposes] do
    unless entries.contains goal do throwError "absent registration {goal}"
  unless entries.contains `CredProofs.Paper.Prop.knowledgeSeparation &&
      entries.contains `CredProofs.Paper.Ex.honestOnly do
    throwError "missing full separation or the earlier regression"
  unless entries.size == 111 do throwError "CR-9 closed proposition count"
  for line in ((← IO.FS.readFile "Evidence/Provenance.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let d := ((line.splitOn "\t").toArray[0]!).toName
    unless env.contains d do throwError "missing source destination {d}"
  IO.println s!"STATEMENTS PASS {entries.size} closed definitions of type Prop plus {interfaces} interfaces and {cases} reduced cases"

/- Inspect direct first-party references in elaborated types and values,
   including implicit instances and compiler-generated declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let rank := fun (n : Name) =>
    let k := n.toString
    if k.startsWith "CredProofs.Foundations." then 0
    else if k.startsWith "CredProofs.Primitives." then 1
    else if k.startsWith "CredProofs.Model." then 2
    else if k.startsWith "CredProofs.Schemes." then 3
    else if k.startsWith "CredProofs.Paper.Generic." then 4
    else if k.startsWith "CredProofs.Paper.Concrete." then 5
    else if k == "CredProofs.Statements" then 6 else 7
  let mut edges := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.toString.startsWith "CredProofs." then
      if rank m > 6 then throwError "unexpected surface layer {m}"
      for n in env.header.moduleData[i]!.constNames do
        let some d := env.find? n | throwError "absent definition {n}"
        for dep in d.getUsedConstantsAsSet do
          if let some j := env.getModuleIdxFor? dep then
            let src := env.header.moduleNames[j.toNat]!
            if src.toString.startsWith "CredProofs." then
              if rank src > rank m || (rank m == 4 && rank src == 3) then
                throwError "invalid first-party dependency {m} {n} -> {src} {dep}"
              edges := edges + 1
  if edges == 0 then throwError "empty dependency check"
  IO.println s!"TERMS PASS {edges} first-party references"

open Lean in
run_meta do
  let env ← getEnv
  for line in ((← IO.FS.readFile "Evidence/Targets.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let row := (line.splitOn "\t").toArray
    for d in row[3]!.splitOn " " do
      if !d.isEmpty && !env.contains d.toName then throwError "absent target {d}"
  for line in ((← IO.FS.readFile "Evidence/Assumptions.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let row := (line.splitOn "\t").toArray
    let d := row[1]!
    if !d.startsWith "Evidence/" && !env.contains ("CredProofs." ++ d).toName then
      throwError "unknown assumption destination {d}"
  let mut mapped := 0
  for line in ((← IO.FS.readFile "Evidence/Labels.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let row := (line.splitOn "\t").toArray
    if row[7]! == "in scope" then
      if !env.contains row[5]!.toName then throwError "absent label destination {row[0]!} {row[5]!}"
      mapped := mapped + 1
  unless mapped == 78 do throwError "R3 label scope changed"
  IO.println s!"REGISTERS PASS targets, assumption references and {mapped} in-scope destinations"
