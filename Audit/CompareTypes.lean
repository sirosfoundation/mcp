import Lean

/- Run with lean --run Audit/CompareTypes.lean /path/to/unchanged-default-build
   after building the same library both ways. This diagnostic never imports
   the default build and never changes the acceptance audit. -/
open Lean

def objects (path : System.FilePath) : IO (NameMap ConstantInfo) := do
  let (m,_) ← readModuleData path
  let mut result := {}
  for c in m.constants do
    result := NameMap.insert result c.name c
  return result

def expressionsMatch (a b : ConstantInfo) : Bool :=
  match a.value? true, b.value? true with
  | none,none => true
  | some x,some y => Expr.equal x y
  | _,_ => false

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected default build path")
  let mut named : NameSet := {}
  for line in ((← IO.FS.readFile "Evidence/declarations.tsv").splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let row := (line.splitOn "\t").toArray
    named := named.insert row[0]!.toName
  let mut matched : NameSet := {}
  let mut total := 0
  let mut changed := 0
  let mut alphaTypes := 0
  let mut alphaBodies := 0
  let mut surfaceChanged := 0
  let mut paperChanged := 0
  let mut bodies := 0
  let mut deleted := 0
  let mut added := 0
  let mut checkedModules := 0
  let mut hits := 0
  let mut controlUnsafe := 0
  for path in ← System.FilePath.walkDir "CredProofs" do
    if path.extension != some "lean" then continue
    let modName := ((path.withExtension "").toString.replace "/" ".").toName
    let obj := (System.FilePath.mk ".lake/build/lib/lean" / path).withExtension "olean"
    let before ← objects (System.FilePath.mk root / obj)
    let after ← objects obj
    checkedModules := checkedModules + 1
    for (n,c) in before do
      if c.isUnsafe then
        IO.println s!"CONTROL UNSAFE {n}"
        controlUnsafe := controlUnsafe + 1
      let some d := after.find? n | do
        IO.println s!"DEFAULT ONLY {n}"
        deleted := deleted + 1
        continue
      total := total + 1
      if named.contains n then
        matched := matched.insert n
        if modName.toString.startsWith "CredProofs.Paper." then hits := hits + 1
      if c.levelParams != d.levelParams || !Expr.equal c.type d.type then
        changed := changed + 1
        if c.levelParams == d.levelParams && Expr.eqv c.type d.type then
          alphaTypes := alphaTypes + 1
          IO.println s!"TYPE ALPHA {n}"
        IO.println s!"TYPE DELTA {n}"
      if !expressionsMatch c d then
        bodies := bodies + 1
        if let some x := c.value? true then
          if let some y := d.value? true then
            if Expr.eqv x y then
              alphaBodies := alphaBodies + 1
              IO.println s!"BODY ALPHA {n}"
        IO.println s!"BODY DELTA {n}"
      if c.levelParams != d.levelParams || !Expr.equal c.type d.type || !expressionsMatch c d then
        if named.contains n then surfaceChanged := surfaceChanged + 1
        if modName.toString.startsWith "CredProofs.Paper." then paperChanged := paperChanged + 1
    for (n,c) in after do
      if c.isUnsafe then throw (IO.userError s!"unexpected unsafe {n}")
      unless before.contains n do
        IO.println s!"EXPLICIT ONLY {n}"
        added := added + 1
  for n in named do
    unless matched.contains n do throw (IO.userError s!"lost source {n}")
  IO.println s!"EXACT source delta {surfaceChanged} paper delta {paperChanged}"
  IO.println s!"ALPHA differing types equivalent {alphaTypes} differing bodies equivalent {alphaBodies}"
  IO.println s!"SUMMARY modules {checkedModules} common {total} source {matched.toList.length} paper {hits} control unsafe {controlUnsafe} removed {deleted} added {added} types changed {changed} bodies changed {bodies}"
  unless surfaceChanged == 0 && paperChanged == 0 do
    throw (IO.userError "source type or body mismatch")
  IO.println "SOURCE TYPE AND BODY COMPARISON PASS"
  unless checkedModules == 82 && matched.toList.length == 802 && hits == 127 && changed == 0 &&
      bodies == 0 && controlUnsafe > 0 && added == 0 do
    throw (IO.userError "comparison mismatch")
