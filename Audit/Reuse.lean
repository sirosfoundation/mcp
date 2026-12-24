import CredProofs.Results.Concrete
import Lean

/-! §VII and App. E. Inspect elaborated dependencies, including types and values.
Imports alone never satisfy the positive checks. -/
open Lean in
run_meta do
  let env ← getEnv
  let held := ["CredProofs.Results.HeldReuse.date","CredProofs.Results.HeldReuse.polynomial"]
  let readers := ["DisjointBbs","DisjointPs","DisjointSharp"].map fun x =>
    "CredProofs.Security.Concrete." ++ x ++ ".recover"
  let yes := ["CredProofs.Security.Concrete.AuxiliaryIssuer.existsBoth",
    "CredProofs.Security.Concrete.SourceLaw.privacy",
    "CredProofs.Security.Concrete.BbsTape.law","CredProofs.Security.Concrete.BbsMissing.missing",
    "CredProofs.Security.Concrete.PsTape.sameCore","CredProofs.Security.Concrete.PsSession.consistent",
    "CredProofs.Security.Privacy.Source.projection","CredProofs.Lemmas.Probability.OptionalProjection.unmask",
    "CredProofs.Theory.Oracle.History.history"]
  let no := ["CredProofs.Security.Concrete.PsTape.law","CredProofs.Security.Concrete.PsTape.packet",
    "CredProofs.Security.Concrete.PsDisplay.","CredProofs.Security.Concrete.PublicPrior.bound",
    "CredProofs.Results.Held.direct","CredProofs.Results.Held.twoReal",
    "CredProofs.Security.Concrete.PsFront.","CredProofs.Results.DirectPs.","CredProofs.Results.TwoWallets."]
  let tagged := "CredProofs.Results.TaggedReuse.tagged"
  let pair := "CredProofs.Results.TwoWallets.averaged"
  let rows := ["ps","bbs","keyed","multiple"].map fun x =>
    "CredProofs.Results.RegisteredRows." ++ x
  let full := "CredProofs.Results.FullKeyed.two"
  let fresh := "CredProofs.Results.FullKeyed.public_exact"
  let keyed := ["CredProofs.Security.Concrete.SharpSlots.complete",
    "CredProofs.Security.Concrete.SharpCore.sound","CredProofs.Security.Concrete.SharpAudit.resolve",
    "CredProofs.Security.Concrete.SharpGame.identity","CredProofs.Security.Concrete.SharpMounted.shows"]
  let service := ["CredProofs.Security.Concrete.PublicGame.identity",
    "CredProofs.Security.Concrete.PublicSlots.complete","CredProofs.Security.Concrete.PublicMounted.shows"]
  for root in held ++ readers ++ [tagged,pair,full,fresh] ++ rows do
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
    let need := if held.contains root then yes else if root == tagged then
      ["CredProofs.Security.Concrete.AuxiliaryIssuer.existsBoth",
       "CredProofs.Security.Concrete.SourceLaw.privacy","CredProofs.Results.Held.call",
       "CredProofs.Lemmas.Probability.OptionalProjection.unmask"]
      else if root == pair then ["CredProofs.Security.Concrete.AuxiliaryIssuer.existsBoth",
        "CredProofs.Results.Held.twoReal","CredProofs.Security.Concrete.SourceLaw.privacy",
        "CredProofs.Security.Concrete.PsRisk.markedFee"]
      else if root == full then ["CredProofs.Results.Held.fuller",
        "CredProofs.Security.Concrete.FirstLaw.two","CredProofs.Security.Concrete.LastLaw.two",
        "CredProofs.Security.Concrete.ChosenAnswers.selected"]
      else if root == fresh then ["CredProofs.Results.Held.fuller",
        "CredProofs.Security.Concrete.FirstLaw.fresh","CredProofs.Security.Concrete.LastLaw.fresh",
        "CredProofs.Security.Concrete.FullScore.honest"]
      else if rows.contains root then
        ["CredProofs.Proved.Prop.afterShows","CredProofs.Security.Concrete.NativeRead.qualified"] ++
        (if root.endsWith ".ps" then service ++
          ["CredProofs.Security.Concrete.PsRead.credential","CredProofs.Security.Concrete.PsDisplay.prior"]
        else if root.endsWith ".bbs" then service ++
          ["CredProofs.Security.Concrete.BbsRead.credential","CredProofs.Security.Concrete.Supplier.auxiliary",
           "CredProofs.Security.Concrete.BbsDisplay.prior","CredProofs.Security.Concrete.BbsScoring.score"]
        else keyed)
      else
      ["CredProofs.Security.Concrete.DisjointFamily.qualified",
       "CredProofs.Security.Concrete.DisjointJoin.attach"]
    for s in need do
      unless seen.contains s.toName do throwError "{root} missing {s}"
      IO.println s!"REQUIRES {root} {s}"
    if held.contains root || root == tagged then
      for n in seen do
        for s in no do
          if n.toString.startsWith s then throwError "{root} uses {n}"
      for s in no do IO.println s!"EXCLUDES {root} {s}"
    IO.println s!"CLOSURE PASS {root} {seen.size}"
