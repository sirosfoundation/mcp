import CredProofs
import Lean

/-! Record the elaborated signatures of both study families in the
integrated environment. Audit.Scan supplies the graph independently. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut count := 0
  let mut names : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`CredProofs.Theory.Oracle.Extension).isPrefixOf m ||
        (`CredProofs.Applied.Extension).isPrefixOf m ||
        (`CredProofs.Applied.DateDomain).isPrefixOf m ||
        m == `CredProofs.Security.Predicates.DateDomain ||
        m == `CredProofs.Lemmas.DateDomain do continue
    for n in env.header.moduleData[i]!.constNames do
      if names.contains n || n.isInternal then continue
      names := names.insert n
      let some d := env.find? n | throwError "missing declaration {n}"
      if !d.isTheorem then continue
      let axioms ← collectAxioms n
      IO.println (String.intercalate "\t" ["RAW", n.toString, (reprStr d.type).replace "\n" " "])
      let sig := (← withOptions (fun opts => opts.setBool `pp.proofs true) (Meta.ppExpr d.type)).pretty 220
      IO.println (String.intercalate "\t" ["TYPE",n.toString,
        String.intercalate "," (axioms.toList.map Name.toString),sig.replace "\n" " "])
      count := count + 1
  IO.println s!"SIGNATURES\t{count}"
