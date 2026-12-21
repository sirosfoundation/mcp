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

private def expected (path : String) : IO NameSet := do
  let mut modules : NameSet := {}
  for file in (← IO.FS.readFile path).splitOn "\n" do
    if file.isEmpty then continue
    let m := file.toName
    if modules.contains m then throw <| IO.userError s!"Duplicate module {file}"
    modules := modules.insert m
  if modules.isEmpty then throw <| IO.userError s!"Empty manifest {path}"
  return modules

private def libraryRoots (extensions : NameSet) : IO (Array Import) := do
  let mut imports : Array Import := #[]
  for file in ["Paper/Library.lean", "Verification.lean"] do
    for line in (← IO.FS.readFile file).splitOn "\n" do
      if line.startsWith "import " && line != "import Paper" then
        let md := (line.drop 7).toString.toName
        -- Historical library builds predate the three additional proof directories.
        unless extensions.contains md do imports := imports.push { module := md }
  return imports

private def validateModules (env : Environment) (modules : NameSet) : IO Unit := do
  let roots : List Name := [`Star, `StarSharp, `Socket, `Agm, `Pseudonym, `DeviceBinding,
    `Attribution, `Holders, `Verify, `Paper, `Verification, `RunAudit]
  let mut seen : NameSet := {}
  for m in env.header.moduleNames do
    if roots.any (·.isPrefixOf m) then
      unless modules.contains m do throw <| IO.userError s!"Unexpected home module {m}"
      seen := seen.insert m
  for m in modules do
    unless seen.contains m do throw <| IO.userError s!"Missing home module {m}"

def main (args : List String) : IO UInt32 := do
  let [mode, oldPath, newPath] := args
    | throw <| IO.userError "Expected library|full and two search path lists"
  let mut modules ← expected "Evidence/Modules.txt"
  let extensions ← expected "Evidence/ExtensionModules.txt"
  let imports ← match mode with
    | "library" => libraryRoots extensions
    | "full" => do
      for m in extensions do modules := modules.insert m
      for m in ← expected "Evidence/PaperModules.txt" do modules := modules.insert m
      modules := modules.insert `Verification |>.insert `RunAudit
      pure #[{module := `Verification : Import}, {module := `RunAudit : Import}]
    | _ => throw <| IO.userError "Use library or full"
  let old ← loadCompiled oldPath imports
  let fresh ← loadCompiled newPath imports
  validateModules old modules
  validateModules fresh modules
  IO.println s!"Checked module membership in both environments ({modules.toList.length} modules)"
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
    unless modules.contains md do continue
    let some j := fresh.getModuleIdxFor? name | do
      missing := missing + 1
      if missing < 8 then IO.println s!"missing in artifact {md} {name}"
      continue
    if fresh.header.moduleNames[j.toNat]! != md then
      missing := missing + 1
      if missing < 8 then IO.println s!"missing in artifact {md} {name}"
  IO.println s!"{count} declarations, {values} values, {withoutBody} without expression value"
  IO.println s!"{missing} missing, {mismatch} different"
  if count == 0 || missing != 0 || mismatch != 0 then return 1
  IO.println "PASS bidirectional module and declaration comparison including types and available values"
  return 0
