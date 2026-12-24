import CredProofs.Results.Concrete
import Lean

/-! §VII and Apps. D–E. Inspect elaborated dependencies, including types and values.
Imports alone never satisfy the positive checks. -/
open Lean in
run_meta do
  let env ← getEnv
  let held := ["CredProofs.Applied.HeldReuse.date","CredProofs.Applied.HeldReuse.polynomial"]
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
    "CredProofs.Applied.Held.direct","CredProofs.Applied.Held.twoReal",
    "CredProofs.Security.Concrete.PsFront.","CredProofs.Applied.DirectPs.","CredProofs.Applied.TwoWallets."]
  let tagged := "CredProofs.Applied.TaggedReuse.tagged"
  let pair := "CredProofs.Applied.TwoWallets.averaged"
  let rows := ["ps","bbs","keyed","multiple"].map fun x =>
    "CredProofs.Applied.RegisteredRows." ++ x
  let full := "CredProofs.Applied.FullKeyed.two"
  let fresh := "CredProofs.Applied.FullKeyed.public_exact"
  let keyed := ["CredProofs.Security.Concrete.SharpSlots.complete",
    "CredProofs.Security.Concrete.SharpCore.sound","CredProofs.Security.Concrete.SharpAudit.resolve",
    "CredProofs.Security.Concrete.SharpGame.identity","CredProofs.Security.Concrete.SharpMounted.shows"]
  let service := ["CredProofs.Security.Concrete.PublicGame.identity",
    "CredProofs.Security.Concrete.PublicSlots.complete","CredProofs.Security.Concrete.PublicMounted.shows"]
  let profiles := ["SignedDate.ps","SignedDate.bbs","SignedSeparate.ps","SignedSeparate.bbs",
    "IssuedRecovery.range","IssuedRecovery.limited","IssuedRecovery.suite"].map fun x =>
    "CredProofs.Applied." ++ x
  let results := "CredProofs.Applied."
  let app := "CredProofs.Security.Concrete."
  let appendix := [app ++ "RangeExample.fresh",app ++ "RangeExample.excluded",
    results ++ "RangeJoint.joint",app ++ "RangeExperiment.same_choice",
    app ++ "RangeExperiment.simulate_empty",app ++ "RangeExperiment.markers_exact",
    results ++ "PsClear.equal",results ++ "BudgetedDate.price"]
  let growing := "CredProofs.Theory.Growing."
  let diary := "CredProofs.Theory.Oracle.Diary."
  let raw := "CredProofs.Theory.Composition.Disclosure."
  let newRoots := [growing ++ "fromSiblings",diary ++ "provenance",
    diary ++ "only_on_corruption",raw ++ "raw_injective",raw ++ "raw_allowance"]
  let width := results ++ "KeyedWidth."
  let roster := results ++ "HolderRelease."
  let batch := "CredProofs.Security.Holders.Batch."
  let prep := "CredProofs.Security.Honest.Prepared.prepared_rate"
  let mask := "CredProofs.Security.Honest.Mask.mask"
  let issuing := "CredProofs.Security.Issuer.Refusal.keyed"
  let tree := "CredProofs.Model.Trees.Socket."
  let releaseChecks : List (String × List String) := [
    (width ++ "report", [width ++ "projection",width ++ "factor",prep,mask,
      "CredProofs.Schemes.FullReport.display","CredProofs.Schemes.FullReport.report"]),
    (width ++ "held", [width ++ "acceptance",prep,mask]),
    (width ++ "issuedRange", [width ++ "withIssuance",prep,issuing]),
    (width ++ "issuedWithMask", [width ++ "withIssuance",width ++ "acceptance",prep,mask,issuing]),
    (results ++ "FullKeyed.acceptance", [app ++ "FullScore.honest",app ++ "FullRate.release",prep,mask]),
    (roster ++ "complete", [batch ++ "roster",batch ++ "saved"]),
    (roster ++ "atomic", [batch ++ "granted",batch ++ "denied",batch ++ "filled"]),
    (roster ++ "again", [roster ++ "atomic",batch ++ "cached"]),
    (tree ++ "treeExtractionK'", [tree ++ "treeExtractor_success",tree ++ "treeExtractor_costK'"])]
  for root in (releaseChecks.map Prod.fst) ++ newRoots ++ appendix ++ held ++ readers ++ [tagged,pair,full,fresh] ++ rows ++ profiles do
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
    let need : List String := if let some checks := releaseChecks.lookup root then checks
      else if held.contains root then yes else if root == tagged then
      ["CredProofs.Security.Concrete.AuxiliaryIssuer.existsBoth",
       "CredProofs.Security.Concrete.SourceLaw.privacy","CredProofs.Applied.Held.call",
       "CredProofs.Lemmas.Probability.OptionalProjection.unmask"]
      else if root == growing ++ "fromSiblings" then
        [growing ++ "presentationAndIssuance",growing ++ "independent",growing ++ "read_bits",
         growing ++ "Point.finite",growing ++ "Issue.recovery",growing ++ "knowledge",
         growing ++ "index_mean",growing ++ "Small.polynomial",
         "CredProofs.Theory.Composition.Members.joint_bound",
         "CredProofs.Theory.Composition.Issuance.retained_law",
         "CredProofs.Theory.Composition.Issuance.miss_le_opening_error_add_forgery",
         "CredProofs.Theory.Composition.Corollaries.perfect_and_private_of_core_and_members"]
      else if root == diary ++ "provenance" then
        [diary ++ "backed",diary ++ "earlier",diary ++ "exact_rows",diary ++ "reachable",
         diary ++ "reserve",diary ++ "release","CredProofs.Model.Service.execute"]
      else if root == diary ++ "only_on_corruption" then [diary ++ "each",diary ++ "release"]
      else if root.startsWith raw then [raw ++ "raw_or_collision"]
      else if root == pair then ["CredProofs.Security.Concrete.AuxiliaryIssuer.existsBoth",
        "CredProofs.Applied.Held.twoReal","CredProofs.Security.Concrete.SourceLaw.privacy",
        "CredProofs.Security.Concrete.PsRisk.markedFee"]
      else if root == full then ["CredProofs.Applied.Held.fuller",
        "CredProofs.Security.Concrete.FirstLaw.two","CredProofs.Security.Concrete.LastLaw.two",
        "CredProofs.Security.Concrete.ChosenAnswers.selected"]
      else if root == fresh then ["CredProofs.Applied.Held.fuller",
        "CredProofs.Security.Concrete.FirstLaw.fresh","CredProofs.Security.Concrete.LastLaw.fresh",
        "CredProofs.Security.Concrete.FullScore.honest"]
      else if appendix.contains root then
        if root.endsWith ".fresh" then
          [app ++ "RangeRun.chance",app ++ "RangeWallet.issued",app ++ "RangeWallet.correct"]
        else if root.endsWith ".excluded" then
          [app ++ "RangePort.eligible",app ++ "RangeExample.table"]
        else if root.endsWith ".joint" then
          [app ++ "RangePort.install",app ++ "RangeCore.sound",app ++ "RangePort.eligible",
           "CredProofs.Security.Predicates.Digits.read",results ++ "EntryCost.privateCase"]
        else if root.endsWith ".same_choice" then
          [app ++ "RangeMarkers.same",app ++ "RangeTables.choice",app ++ "RangePublic.fixed"]
        else if root.endsWith ".simulate_empty" then
          [app ++ "RangeMarkers.exact_empty",app ++ "RangeTables.empty"]
        else if root.endsWith ".markers_exact" then
          ["RangeChoice.one_key","RangeIssue.both_rate","RangeRetry.law","RangeRetry.rate",
           "RangeTicket.one_draw","RangeMarkers.exposure","RangeCharge.exact_tv"].map (app ++ ·)
        else if root.endsWith ".equal" then [results ++ "DirectPs.averaged"]
        else [results ++ "IssuedRecovery.limited",app ++ "BudgetedSearch.capped_event",
          app ++ "BudgetedSearch.allocate_eq",app ++ "BudgetedSearch.prefix_law",
          app ++ "BudgetedSearch.cap"]
      else if profiles.contains root then
        let separate := root.contains "SignedSeparate" || root.endsWith ".suite"
        let sender := if root.endsWith ".ps" then
          ["CredProofs.Security.Concrete.SignedPrefix.psValid",
           "CredProofs.Security.Concrete.AnswerPacket.retained",
           if separate then "CredProofs.Security.Concrete.DisjointPs.recover"
           else "CredProofs.Security.Concrete.PsRead.credential"]
        else if root.endsWith ".bbs" then
          ["CredProofs.Security.Concrete.SignedPrefix.bbsValid",
           "CredProofs.Security.Concrete.AnswerPacket.retained",
           if separate then "CredProofs.Security.Concrete.DisjointBbs.recover"
           else "CredProofs.Security.Concrete.BbsRead.credential"]
        else
          ["CredProofs.Security.Concrete.SignedPrefix.keyedValid",
           "CredProofs.Security.Concrete.Collected.complete",
           "CredProofs.Security.Concrete.PublicTrial.hides",
           if separate then "CredProofs.Security.Concrete.DisjointSharp.recover"
           else "CredProofs.Security.Concrete.SharpCore.sound"]
        ["CredProofs.Security.Concrete.IssuePrefix.next","CredProofs.Security.Concrete.Sibling.resolve",
         if root.endsWith ".limited" then "CredProofs.Applied.Recovery.capped"
         else "CredProofs.Applied.Recovery.entries",
         if separate then "CredProofs.Security.Concrete.DisjointFamily.qualified"
         else "CredProofs.Security.Concrete.DateOnly.qualified"] ++ sender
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
    for (s : String) in need do
      unless seen.contains s.toName do throwError "{root} missing {s}"
      IO.println s!"REQUIRES {root} {s}"
    if root == results ++ "PsClear.equal" then
      for s in ["SourceLaw.privacy","AuxiliaryIssuer.existsBoth"] do
        if seen.contains (app ++ s).toName then throwError "{root} uses {s}"
        IO.println s!"EXCLUDES {root} {app}{s}"
    if held.contains root || root == tagged then
      for n in seen do
        for s in no do
          if n.toString.startsWith s then throwError "{root} uses {n}"
      for s in no do IO.println s!"EXCLUDES {root} {s}"
    if profiles.contains root && (root.contains "SignedDate" ||
        (root.contains "IssuedRecovery" && !root.endsWith ".suite")) then
      for s in ["CredProofs.Security.Concrete.NativeRead.qualified",
          "CredProofs.Security.Concrete.DisjointFamily.qualified",
          "CredProofs.Schemes.Pseudonym.accepts"] do
        if seen.contains s.toName then throwError "{root} uses {s}"
        IO.println s!"EXCLUDES {root} {s}"
    IO.println s!"CLOSURE PASS {root} {seen.size}"
