-- SPDX-License-Identifier: Apache-2.0
import Applications.Vectors.Selection
import Lean.Data.Json

/-! Selection oracle for developer-supplied test data. Values and commitments
are opaque strings. Use synthetic data, never a real credential. -/
open Applications.Vectors Lean
set_option autoImplicit false

private def field {α : Type} [FromJson α] (j : Json) (name : String) : Except String α :=
  j.getObjValAs? α name

private def evaluate (j : Json) : Except String Json := do
  unless (← j.getObj?).size = 2 do throw "Expected id and input"
  let label : String ← field j "id"
  let x ← j.getObjVal? "input"
  unless (← x.getObj?).size = 6 do throw s!"Expected six input fields for {label}"
  let w : Wiring := ⟨← field x "length", ← field x "disclosed",
                       ← field x "committed", ← field x "picks"⟩
  let m : List String ← field x "record"
  let v : List String ← field x "commitments"
  let value := match w.lookup, w.fetch m v with
    | some pos, some (messages, points) =>
      Json.mkObj [("positions",toJson pos),("messages",toJson messages),
                  ("commitments",toJson points)]
    | _, _ => Json.null
  return Json.mkObj [("id",toJson label), ("result",value)]

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut i := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    i := i + 1
    match (Json.parse line).bind evaluate with
    | .error msg => throw <| IO.userError s!"Invalid input on line {i}. {msg}"
    | .ok value => IO.println value.compress
