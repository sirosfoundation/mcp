import Lean
import ImportGraph.Imports.ImportGraph

/-! Inspect a separately loaded specification. ImportGraph is linked into this
inspector, never into the specification for the sake of inspection. -/
open Lean

private def lines (p : String) : IO (List String) := do
  return ((← IO.FS.readFile p).splitOn "\n").filter (!·.isEmpty)

private def table (p hdr : String) : IO (Std.HashMap String (List String)) := do
  let h :: xs ← lines p | throw <| IO.userError s!"empty table {p}"
  unless h == hdr do throw <| IO.userError s!"header mismatch {p}"
  let mut out : Std.HashMap String (List String) := {}
  for row in xs do
    let n :: tail := row.splitOn "\t" | throw <| IO.userError "empty row"
    if out.contains n || n.isEmpty || tail.any (·.trimAscii.isEmpty) ||
       tail.length + 1 != (hdr.splitOn "\t").length then
      throw <| IO.userError s!"bad or repeated record {n}"
    out := out.insert n tail
  return out

private def kind (c : ConstantInfo) : String :=
  match c with
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def deps (c : ConstantInfo) : Array Name :=
  let ordinary := c.type.getUsedConstants ++ ((c.value? true).map (·.getUsedConstants)).getD #[]
  match c with
  | .inductInfo i => ordinary ++ i.ctors.toArray ++ i.all.toArray
  | .recInfo r => ordinary ++ r.rules.toArray.flatMap fun q => #[q.ctor] ++ q.rhs.getUsedConstants
  | _ => ordinary

private def permitted (n : Name) : Bool :=
  [`Init,`Lean,`Mathlib,`Batteries,`VCVio,`Spec].any (·.isPrefixOf n)

private def audit (env : Environment) (xs : Array Name) : IO Nat := do
  let run : CoreM Nat := do
    let mut bad := 0
    for name in xs do
      for ax in ← collectAxioms name do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          IO.println s!"forbidden-axiom\t{name}\t{ax}"
          bad := bad + 1
    return bad
  let (n,_) ← run.toIO {fileName := "isolation", fileMap := default, maxHeartbeats := 0} {env}
  return n

private def scan (env : Environment) (scopes : NameSet) (dir : String) : IO UInt32 := do
  let allowed ← table (dir ++ "/SpecDeclarations.tsv") "name\tmodule\tkind\treason"
  let lemmas ← table (dir ++ "/SpecLemmas.tsv") "name\treason"
  let denied ← table (dir ++ "/ForbiddenTargets.tsv") "name\treason"
  if denied.isEmpty then throw <| IO.userError "missing negative inventory"
  let mut cnt := 0
  let mut passed : Std.HashSet String := {}
  let mut listed : Std.HashSet String := {}
  let mut work : Array (Name × Name) := #[]
  let mut specNames : Array Name := #[]
  for m in scopes do
    if !(env.header.moduleNames.contains m) || !(`Spec).isPrefixOf m then
      throw <| IO.userError s!"absent or invalid Spec module {m}"
  for m in env.header.moduleNames do
    if (`Spec).isPrefixOf m then
      if !scopes.contains m then
        IO.println s!"unlisted-module\t{m}"
        cnt := cnt+1
      for dep in env.importsOf m do
        unless permitted dep do
          IO.println s!"illegal-import\t{m}\t{dep}"
          cnt := cnt+1
  for (n,c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if denied.contains n.toString then
      IO.println s!"reachable-target\t{n}\t{m}"
      cnt := cnt+1
    unless (`Spec).isPrefixOf m do continue
    work := work.push (n,n)
    specNames := specNames.push n
    let args := (allowed[n.toString]?).getD []
    if args.take 2 != [toString m, kind c] then
      IO.println s!"unlisted-declaration\t{n}\t{kind c}"
      cnt := cnt+1
    else passed := passed.insert n.toString
    if c.isTheorem then
      if lemmas.contains n.toString then listed := listed.insert n.toString
      else
        IO.println s!"unlisted-theorem\t{n}"
        cnt := cnt+1
    if c.isAxiom || c.isUnsafe || c.isPartial then
      IO.println s!"unsupported-declaration\t{n}"
      cnt := cnt+1
  for (n,_) in allowed do
    unless passed.contains n do
      IO.println s!"stale-declaration\t{n}"
      cnt := cnt + 1
  for (n,_) in lemmas do
    unless listed.contains n do
      IO.println s!"stale-lemma\t{n}"
      cnt := cnt + 1
  -- Follow expression references even when a result has been packaged as data.
  let mut visited : NameSet := {}
  let mut i := 0
  while i < work.size do
    let (parent,n) := work[i]!
    i := i+1
    if visited.contains n then continue
    visited := visited.insert n
    if denied.contains n.toString then
      IO.println s!"certificate-path\t{parent}\t{n}"
      cnt := cnt + 1
    let some c := env.find? n | continue
    for x in deps c do
      unless visited.contains x do work := work.push (parent,x)
  let bad ← audit env specNames
  IO.println s!"modules={scopes.toList.length} declarations={specNames.size} closure={visited.toList.length} violations={cnt+bad}"
  if specNames.isEmpty || cnt + bad != 0 then return 1
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["test-existing-trust-record"] =>
    -- Negative control. Query a declaration that already exists in the pinned
    -- toolchain as data only. No declaration or term is introduced into the test.
    let env ← importModules #[{module := `Init}] {}
    let n := "lcProof".toName
    let some c := env.find? n | throw <| IO.userError "missing trust-control input"
    if !c.isAxiom then throw <| IO.userError "unexpected trust-control kind"
    return if (← audit env #[n]) > 0 then 1 else 0
  | [path,manifest,dir] =>
    searchPathRef.set (System.SearchPath.parse (← IO.FS.readFile path).trimAscii.toString)
    let mut ms : NameSet := {}
    for m in ← lines manifest do
      if ms.contains m.toName || !(`Spec).isPrefixOf m.toName then throw <| IO.userError s!"bad module {m}"
      ms := ms.insert m.toName
    if ms.isEmpty then throw <| IO.userError "empty Spec inventory"
    let env ← importModules (ms.toList.toArray.map fun m => {module := m}) {}
    scan env ms dir
  | _ => throw <| IO.userError "expected search path, Spec module list, evidence directory"
