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
  let full := "CredProofs.Applied.FullKeyed.two"
  let fresh := "CredProofs.Applied.FullKeyed.public_exact"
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
  let raw := "CredProofs.Theory.Composition.Disclosure."
  let newRoots := [growing ++ "fromSiblings",
    raw ++ "raw_injective",raw ++ "raw_allowance"]
  let width := results ++ "KeyedWidth."
  let delayed := "CredProofs.Security.Honest.DelayedMask."
  let prep := "CredProofs.Security.Honest.Prepared.prepared_rate"
  let mask := "CredProofs.Security.Honest.Mask.mask"
  let issuing := "CredProofs.Security.Issuer.Refusal.keyed"
  let tree := "CredProofs.Model.Trees.Socket."
  let releaseChecks : List (String × List String) := [
    (width ++ "report", [delayed ++ "projection",delayed ++ "factor",prep,mask,
      "CredProofs.Schemes.FullReport.display","CredProofs.Schemes.FullReport.report"]),
    (width ++ "held", [width ++ "acceptance",delayed ++ "run",prep,mask]),
    (width ++ "issuedRange", [width ++ "withIssuance",prep,issuing]),
    (width ++ "issuedWithMask", [width ++ "withIssuance",width ++ "acceptance",prep,mask,issuing]),
    (results ++ "FullKeyed.acceptance", [app ++ "FullScore.honest",app ++ "FullRate.release",prep,mask]),
    (tree ++ "treeExtractionK'", [tree ++ "treeExtractor_success",tree ++ "treeExtractor_costK'"])]
  for root in (releaseChecks.map Prod.fst) ++ newRoots ++ appendix ++ held ++ readers ++ [tagged,pair,full,fresh] ++ profiles do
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
/- CR-8. These checks cover full terms and types. Closed games deliberately
   reach the challenger. We separately require their public programs and the
   equalities connecting those programs to the actual implementations. -/
namespace Boundary
open Lean
def follow (env : Environment) (seeds : List Name) : CoreM NameSet := do
  let mut todo := seeds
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
  return seen
def matchesPrefix (n : String) (s : String) : Bool :=
  n.startsWith ("CredProofs." ++ s) ||
    (n.startsWith "_private." && n.contains (".CredProofs." ++ s))
def owner (env : Environment) (n : Name) : CoreM String := do
  let some i := env.getModuleIdxFor? n | throwError "no owner {n}"
  return env.header.moduleNames[i.toNat]!.toString
def checkGroup (env : Environment) (roots : List Name) (label : String)
    (deny : List String) : CoreM Unit := do
  let seen ← follow env roots
  for n in seen do
    let m ← owner env n
    if deny.any (fun s => matchesPrefix n.toString s || matchesPrefix m s) then
      throwError "{label} reaches {n} in {m}"
  for token in deny do
    IO.println s!"EXCLUDES_PREFIX {label} CredProofs.{token}"
    IO.println s!"EXCLUDES_MODULE_PREFIX {label} CredProofs.{token}"
  IO.println s!"BOUNDARY PASS {label} {seen.size}"
/- All roots in each named core, including generated matchers, equation
   lemmas, implementation details and declarations in mixed modules. -/
run_meta do
  let env ← getEnv
  let ps := ["Schemes.PS",
    "Schemes.Relations.ps",
    "Schemes.Honest.ps",
    "Schemes.Provider.ps",
    "Security.Concrete.Ps",
    "Security.Concrete.DisjointPs",
    "Security.Concrete.Registration.ps",
    "Security.Concrete.Registration.PSKeys",
    "Security.Concrete.IssuerKeys.ps",
    "Security.Honest.PS",
    "Applied.Ps",
    "Schemes.Registration.Ps",
    "Security.Issuer.PsRegistration",
    "Applied.DirectPs",
    "Security.Concrete.SignedPrefix.ps",
    "Applied.SignedDate.ps",
    "Applied.SignedSeparate.ps"]
  let bbs := ["Schemes.BBS",
    "Schemes.Relations.bbs",
    "Schemes.Relations.messageBase",
    "Schemes.Honest.bbs",
    "Schemes.Provider.bbs",
    "Security.Concrete.Bbs",
    "Security.Concrete.DisjointBbs",
    "Security.Concrete.Registration.bbs",
    "Security.Honest.BBS",
    "Security.Issuer.BbsRegistration",
    "Schemes.Registration.Bbs",
    "Schemes.BbsSupply",
    "Security.Concrete.SignedPrefix.bbs",
    "Applied.SignedDate.bbs",
    "Applied.SignedSeparate.bbs",
    "Schemes.Honest.nonzero",
    "Security.Issuer.Refusal.bbs"]
  let sharp := ["Schemes.Keyed",
    "Schemes.Relations.sharp",
    "Schemes.Residuals",
    "Schemes.Honest.keyed",
    "Schemes.Provider.sharp",
    "Security.Concrete.Sharp",
    "Security.Concrete.Keyed",
    "Security.Concrete.DisjointSharp",
    "Security.Concrete.Registration.sharp",
    "Security.Honest.Keyed",
    "Applied.Keyed",
    "Schemes.Registration.Keyed",
    "Security.Issuer.KeyedRegistration",
    "Applied.FullKeyed",
    "Security.Concrete.SeparateKeyed",
    "Security.Concrete.SignedPrefix.keyed",
    "Applied.SignedDate.keyed",
    "Applied.SignedSeparate.keyed",
    "Security.Issuer.Refusal.keyed"]
  let neutralOnly := ["Schemes.Installation","Schemes.Provider"]
  let suites := [("ps",ps,bbs ++ sharp),("bbs",bbs,ps ++ sharp),("keyed",sharp,ps ++ bbs)]
  for (tag,own,other) in suites do
    let mut seeds := []
    for i in [:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]!.toString
      if !m.startsWith "CredProofs." then continue
      let moduleOwned := own.any (matchesPrefix m)
      for n in env.header.moduleData[i]!.constNames do
        if moduleOwned || own.any (matchesPrefix n.toString) then seeds := n :: seeds
    if seeds.isEmpty then throwError "empty inventory {tag}"
    for p in own do
      unless seeds.any (fun n => matchesPrefix n.toString p ||
        matchesPrefix (env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!).toString p) do
        throwError "stale ownership rule {p}"
    checkGroup env seeds ("all-" ++ tag) other
  for target in ["Applied.SignedDate.ps",
    "Applied.SignedSeparate.ps",
    "Security.Concrete.DisjointPs.recover"] do
    let root := "CredProofs." ++ target
    checkGroup env [root.toName] root (bbs ++ sharp)
  for target in ["Applied.SignedDate.bbs",
    "Applied.SignedSeparate.bbs",
    "Security.Concrete.DisjointBbs.recover"] do
    let root := "CredProofs." ++ target
    checkGroup env [root.toName] root (ps ++ sharp)
  for target in ["Applied.SignedDate.keyed",
    "Applied.SignedSeparate.keyed",
    "Applied.IssuedRecovery.range",
    "Applied.IssuedRecovery.limited",
    "Applied.IssuedRecovery.suite",
    "Security.Concrete.DisjointSharp.recover"] do
    let root := "CredProofs." ++ target
    checkGroup env [root.toName] root (ps ++ bbs)
  for target in ["Security.Concrete.NativeRead.qualified","Security.Concrete.DisjointFamily.qualified",
    "Security.Concrete.DateOnly.qualified","Security.Concrete.DisjointJoin.attach"] do
    let root := "CredProofs." ++ target
    checkGroup env [root.toName] root (ps ++ bbs ++ sharp ++ neutralOnly)
run_meta do
  let env ← getEnv
  let programs := ["Security.Concrete.IssuePrefix.query",
    "Security.Concrete.IssuePrefix.client",
    "Security.Concrete.SignedPrefix.admitted",
    "Security.Concrete.SignedPrefix.public_run",
    "Security.Concrete.SignedPrefix.ps",
    "Security.Concrete.SignedPrefix.bbs",
    "Security.Concrete.SignedPrefix.keyed",
    "Security.Concrete.SharpAudit.output",
    "Security.Concrete.PublicScore.output",
    "Security.Concrete.Slots.compute"]
  let privateOps := ["Schemes.Provider.sign",
    "Schemes.Provider.publish",
    "Schemes.Provider.tests",
    "Schemes.Provider.auxiliary",
    "Schemes.Provider.win",
    "Schemes.PS.issue",
    "Schemes.Keyed.issue",
    "Schemes.BBS.draw",
    "Schemes.BBS.Auxiliary.sign",
    "Schemes.BBS.supply",
    "Schemes.Relations.sharpCheck",
    "Schemes.Residuals.tests",
    "Security.Concrete.SharpFrame.judge",
    "Security.Concrete.SharpFrame.verify",
    "Security.Concrete.IssuePrefix.Source.keys",
    "Security.Concrete.IssuePrefix.Source.publish",
    "Security.Concrete.IssuePrefix.Source.sign",
    "Schemes.PS.key",
    "Schemes.Relations.psKey",
    "Schemes.Relations.bbsKey",
    "Schemes.Relations.sharpKey",
    "Schemes.Keyed.numerator",
    "Schemes.Provider.ps",
    "Schemes.Provider.bbs",
    "Schemes.Provider.sharp",
    "Schemes.Showing.sign",
    "Primitives.Authentication.sign",
    "Security.Concrete.SharpSlots.initial",
    "Security.Concrete.SharpAudit.rowOK",
    "Security.Concrete.SharpCore.authenticated",
    "Security.Concrete.SignedPrefix.psIssuer",
    "Security.Concrete.SignedPrefix.bbsIssuer",
    "Security.Concrete.SignedPrefix.keyedIssuer"]
  let banned := privateOps.map ("CredProofs." ++ ·)
  for n in banned do
    unless env.contains n.toName do throwError "absent private operation {n}"
  for root in programs.map ("CredProofs." ++ ·) do
    let seen ← follow env [root.toName]
    for n in banned do
      if seen.contains n.toName then throwError "{root} uses private {n}"
      IO.println s!"EXCLUDES {root} {n}"
    IO.println s!"BOUNDARY PASS {root} {seen.size}"
  let links : List (String × List String) := [
    ("Security.Concrete.SignedPrefix.ps",
      ["Security.Concrete.SignedPrefix.admitted","Security.Concrete.IssuePrefix.client",
       "Security.Concrete.IssuePrefix.query"]),
    ("Security.Concrete.SignedPrefix.ps_run",
      ["Security.Concrete.SignedPrefix.ps","Security.Concrete.SignedPrefix.psIssuer",
       "Security.Concrete.IssuePrefix.process"]),
    ("Applied.SignedDate.ps",
      ["Security.Concrete.SignedPrefix.psIssuer","Security.Concrete.IssuePrefix.client"]),
    ("Applied.SignedSeparate.ps",
      ["Security.Concrete.SignedPrefix.psIssuer","Security.Concrete.IssuePrefix.client"]),
    ("Security.Concrete.SignedPrefix.bbs",
      ["Security.Concrete.SignedPrefix.admitted","Security.Concrete.IssuePrefix.client",
       "Security.Concrete.IssuePrefix.query"]),
    ("Security.Concrete.SignedPrefix.bbs_run",
      ["Security.Concrete.SignedPrefix.bbs","Security.Concrete.SignedPrefix.bbsIssuer",
       "Security.Concrete.IssuePrefix.process"]),
    ("Applied.SignedDate.bbs",
      ["Security.Concrete.SignedPrefix.bbsIssuer","Security.Concrete.IssuePrefix.client"]),
    ("Applied.SignedSeparate.bbs",
      ["Security.Concrete.SignedPrefix.bbsIssuer","Security.Concrete.IssuePrefix.client"]),
    ("Security.Concrete.SignedPrefix.keyed",
      ["Security.Concrete.SignedPrefix.admitted","Security.Concrete.IssuePrefix.client",
       "Security.Concrete.IssuePrefix.query"]),
    ("Security.Concrete.SignedPrefix.keyed_run",
      ["Security.Concrete.SignedPrefix.keyed","Security.Concrete.SignedPrefix.keyedIssuer",
       "Security.Concrete.IssuePrefix.process"]),
    ("Applied.SignedDate.keyed",
      ["Security.Concrete.SignedPrefix.keyedIssuer","Security.Concrete.IssuePrefix.client"]),
    ("Applied.SignedSeparate.keyed",
      ["Security.Concrete.SignedPrefix.keyedIssuer","Security.Concrete.IssuePrefix.client"]),
    ("Applied.TwoWallets.example_pair",
      ["Applied.TwoWallets.averaged","Applied.PsExamples.same","Security.Concrete.BbsEmpty.View"]),
    ("Security.Concrete.SignedPrefix.public_run",
      ["Security.Concrete.SignedPrefix.admitted","Security.Concrete.IssuePrefix.query"])
  ]
  for (name,required) in links do
    let root := "CredProofs." ++ name
    let seen ← follow env [root.toName]
    for s in required do
      let term := "CredProofs." ++ s
      unless seen.contains term.toName do throwError "{root} missing {term}"
      IO.println s!"REQUIRES {root} {term}"
    IO.println s!"LINK PASS {root} {seen.size}"
end Boundary
