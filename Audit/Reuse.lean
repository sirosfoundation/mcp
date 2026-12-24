import CredProofs.Results.Concrete
import Lean

/-! §VII.A. Inspect elaborated dependencies, including types and values.
Imports alone never satisfy the positive checks. -/
open Lean in
run_meta do
  let env ← getEnv
  let held := ["CredProofs.Results.HeldReuse.date","CredProofs.Results.HeldReuse.polynomial"]
  let readers := ["DisjointBbs","DisjointPs","DisjointSharp"].map fun x =>
    "CredProofs.Security.Concrete." ++ x ++ ".recover"
  let yes := ["CredProofs.Security.Concrete.SourceLaw.privacy",
    "CredProofs.Security.Concrete.BbsTape.law","CredProofs.Security.Concrete.BbsMissing.missing",
    "CredProofs.Security.Concrete.PsTape.sameCore","CredProofs.Security.Concrete.PsSession.consistent",
    "CredProofs.Security.Privacy.Source.projection","CredProofs.Lemmas.Probability.OptionalProjection.unmask",
    "CredProofs.Theory.Oracle.History.history"]
  let no := ["CredProofs.Security.Concrete.PsTape.law","CredProofs.Security.Concrete.PsTape.packet",
    "CredProofs.Security.Concrete.PsDisplay.","CredProofs.Security.Concrete.PublicPrior.bound",
    "CredProofs.Results.Held.direct","CredProofs.Results.Held.twoReal",
    "CredProofs.Results.DirectPs.","CredProofs.Results.TwoWallets."]
  for root in held ++ readers do
    let mut todo : List Name := [root.toName]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some d := env.find? n | throwError "absent {n}"
      for k in d.getUsedConstantsAsSet do
        if let some i := env.getModuleIdxFor? k then
          if env.header.moduleNames[i.toNat]!.toString.startsWith "CredProofs." then
            todo := k :: todo
    let need := if held.contains root then yes else
      ["CredProofs.Security.Concrete.DisjointFamily.qualified",
       "CredProofs.Security.Concrete.DisjointJoin.attach"]
    for s in need do
      unless seen.contains s.toName do throwError "{root} missing {s}"
      IO.println s!"REQUIRES {root} {s}"
    if held.contains root then
      for n in seen do
        for s in no do
          if n.toString.startsWith s then throwError "{root} uses {n}"
      for s in no do IO.println s!"EXCLUDES {root} {s}"
    IO.println s!"CLOSURE PASS {root} {seen.size}"
