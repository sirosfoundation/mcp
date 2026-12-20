import Lean

open Lean

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def sameValue : Option Expr → Option Expr → Bool
  | none, none => true
  | some a, some b => Expr.equal a b
  | _, _ => false

def loadCompiled (file : String) (imports : Array Import) : IO Environment := do
  let paths := System.SearchPath.parse (← IO.FS.readFile file).trimAscii.toString
  searchPathRef.set paths
  importModules imports {}

def main (args : List String) : IO UInt32 := do
  let [oldPath, newPath] := args | throw <| IO.userError "Expected two search path lists"
  let files := (← IO.FS.readFile "Evidence/Modules.txt").splitOn "\n"
  let mut modules : NameSet := {}
  for file in files do
    if !file.isEmpty then modules := modules.insert file.toName
  let lines := (← IO.FS.readFile "Paper/Library.lean").splitOn "\n"
  let mut imports : Array Import := #[]
  for l in lines do
    if l.startsWith "import " then imports := imports.push { module := (l.drop 7).toString.toName }
  unless imports.size == 44 && modules.toList.length == 1879 do
    throw <| IO.userError "Unexpected module inventory"
  let old ← loadCompiled oldPath imports
  let fresh ← loadCompiled newPath imports
  let mut count : Nat := 0
  let mut values : Nat := 0
  let mut mismatch : Nat := 0
  let mut withoutBody : Nat := 0
  let mut missing : Nat := 0
  for (name, c) in fresh.constants.toList do
    let some i := fresh.getModuleIdxFor? name | continue
    let md := fresh.header.moduleNames[i.toNat]!
    unless modules.contains md do continue
    count := count + 1
    let some oc := old.find? name | do
      missing := missing + 1
      if missing < 8 then IO.println s!"missing in prior {md} {name}"
      continue
    let some j := old.getModuleIdxFor? name | throw <| IO.userError s!"No origin for {name}"
    let v := c.value? true
    if v.isSome then values := values + 1 else withoutBody := withoutBody + 1
    let signatureOk := kind c == kind oc && md == old.header.moduleNames[j.toNat]! &&
      c.levelParams == oc.levelParams && Expr.equal c.type oc.type &&
      c.isUnsafe == oc.isUnsafe && c.isPartial == oc.isPartial
    let same := sameValue v (oc.value? true)
    unless signatureOk && same do
      mismatch := mismatch + 1
      if mismatch < 15 then IO.println s!"difference {md} / {name} type={signatureOk} value={same}"
  for (name, _) in old.constants.toList do
    let some i := old.getModuleIdxFor? name | continue
    let md := old.header.moduleNames[i.toNat]!
    if modules.contains md && !(fresh.contains name) then
      missing := missing + 1
      if missing < 8 then IO.println s!"missing in artifact {md} {name}"
  IO.println s!"{count} declarations, {values} values, {withoutBody} without expression value"
  IO.println s!"{missing} missing, {mismatch} different"
  if count != 48325 || missing != 0 || mismatch != 0 then return 1
  IO.println "PASS structural comparison of library types and available values"
  return 0
