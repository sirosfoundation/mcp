-- SPDX-License-Identifier: Apache-2.0
import Applications.Vectors.Fixtures
import Applications.Vectors.Polynomial
import Lean.Data.Json

/-! Produce fixtures and compare answers. All reference computations
come from separately checked modules. No user-supplied code is run. -/
open Applications.Vectors Lean
set_option autoImplicit false

structure Test where
  name : String
  kind : String
  input : Json
  expected : Json

def layoutCase (x : String × Wiring) : Test :=
  let v := x.2
  ⟨x.1,"wiring",Json.mkObj [
    ("length",toJson v.length),("disclosed",toJson v.disclosed),
    ("committed",toJson v.committed),("picks",toJson v.picks)],toJson v.lookup⟩

def intervalCase (q side : Bool) : Test :=
  let r := bounds q
  ⟨s!"window-{r.1}-{r.2}-record-{field side}","window",Json.mkObj [
    ("record",toJson (values side)),("committed",toJson issued.committed),
    ("slot",toJson (1 : Nat)),("lo",toJson r.1),("hi",toJson r.2)],toJson (eligible q side)⟩

def polynomialCase (name : String) (a b z : Nat) : Test :=
  ⟨name,"polynomial",Json.mkObj [
    ("modulus",toJson (toString DeviceBinding.blsOrder)),
    ("coefficients",toJson [toString a,toString b]),("scope",toJson (toString z))],
    toJson (toString (linear a b z))⟩

def suite : List Test :=
  let r := DeviceBinding.blsOrder
  let valid := [("date",single),("principal",principal),("overlap",overlap),
                ("permuted",permuted),("issued",issued)]
  ((valid ++ invalid).map layoutCase) ++
  [intervalCase false false,intervalCase false true,intervalCase true false,intervalCase true true] ++
  [polynomialCase "linear-forward" 5 7 11,polynomialCase "linear-reverse" 7 5 11,
   polynomialCase "linear-wrap" (r-1) 3 2,polynomialCase "linear-scope-zero" 9 2 0,
   polynomialCase "linear-output-zero" (r-1) 1 1]

def Test.query (t : Test) : List (String × Json) :=
  [("id", toJson t.name),("kind", toJson t.kind),("input",t.input)]

def Test.answer (t : Test) : Json :=
  Json.mkObj [("id",toJson t.name),("result",t.expected)]

def checkResults (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  unless lines.size == suite.length do
    throw <| IO.userError s!"Expected {suite.length} result lines, found {lines.size}"
  for t in suite, line in lines do
    match Json.parse line with
    | .error msg => throw <| IO.userError s!"Invalid JSON for {t.name}. {msg}"
    | .ok value =>
      if value != t.answer then
        throw <| IO.userError s!"Mismatch at {t.name}. Expected {t.answer.compress}, got {value.compress}"
  IO.println s!"PASS {suite.length} implementation results"

def main (args : List String) : IO Unit := do
  match args with
  | ["--check",path] => checkResults path
  | ["--inputs"] => for t in suite do IO.println (Json.mkObj t.query).compress
  | ["--answers"] => for t in suite do IO.println t.answer.compress
  | [] => for t in suite do
      IO.println (Json.mkObj (t.query ++ [("expected",t.expected)])).compress
  | _ => throw <| IO.userError "Use no arguments, --inputs, --answers or --check FILE"
