-- SPDX-License-Identifier: Apache-2.0
import Lean
import ImportGraph.Imports.ImportGraph

/-! Inspect these roots one at a time. The inspector's imports are
separate from the two measured environments. -/
open Lean

def main (args : List String) : IO Unit := do
  let [what] := args | throw <| IO.userError "Expected one first-party root"
  unless ["Spec","Proofs"].contains what do throw <| IO.userError "Unexpected root"
  let env ← importModules #[{module := what.toName}] {}
  for n in env.header.moduleNames do
    let path ← findOLean n
    let direct := (env.importsOf n).toList.map Name.toString
    IO.println s!"MOD\t{what}\t{n}\t{path}\t{String.intercalate "|" direct}"
