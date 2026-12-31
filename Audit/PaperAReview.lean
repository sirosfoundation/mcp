import CredProofs.Results.Concrete
import CredProofs.Results.LoggedRecovery
import Lean

/- Supplemental review of CR-10 commit 333d32b4, outside the proof release.
Run with lake env lean on this file in a built checkout. Check declaration
dependencies (including types and proof terms), not module isolation. -/
namespace PaperAReview
open Lean

def closure (env : Environment) (root : Name) : CoreM NameSet := do
  let mut queue := [root]
  let mut seen : NameSet := {}
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.find? n | throwError "absent {n}"
    for c in d.getUsedConstantsAsSet do
      if let some i := env.getModuleIdxFor? c then
        if env.header.moduleNames[i.toNat]!.toString.startsWith "CredProofs." then
          queue := c :: queue
  return seen

def targets : List String := [
  "Theory.Reuse.Separation.knowledgeSeparation",
  "Theory.Append.Projection.appendProjection",
  "Theory.Append.Projection.appendAcceptanceProjection",
  "Theory.Append.Honest.appendHonestCorrespondence",
  "Theory.Append.Suite.appendBlocks_wired",
  "Theory.Append.Suite.appendKnowledge",
  "Theory.Append.Suite.appendSuitePresentation",
  "Theory.Append.Suite.appendSuiteIssuance",
  "Theory.Append.Assembly.appendEvidenceOrConflict",
  "Theory.Append.Knowledge.appendOpenedKnowledge",
  "Theory.Append.Wallet.projectWalletLaw",
  "Theory.Append.Logged.appendIssuedRecovery",
  "Theory.Append.Separation.appendSeparation",
  "Theory.Review.stagesOnRequests",
  "Theory.Review.membersCompleteOnRequests",
  "Theory.Review.suiteOnRequests",
  "Theory.Review.directSuiteOnRequests",
  "Theory.Review.directOnRequests",
  "Theory.Review.reliableOnRequests",
  "Theory.Review.accurateOnRequests",
  "ReviewDomain.on_supported",
  "ReviewDomain.supported_case_exists",
  "ReviewDomain.off_domain",
  "CR10Review.earlierAccepts",
  "CR10Review.earlierRejects",
  "CR10Review.unrestrictedSeparation",
  "CR10Review.loggedWithPriorBound",
  "LogReview.Example.separation",
  "LogReview.logged_bounds",
  "LogReview.unique_of_full_coverage",
  "LogReview.loggedViaUniqueVector",
  "Proved.Th.complete",
  "Proved.Th.knowledge",
  "Proved.Th.issue",
  "Proved.Th.directPrivacy",
  "Proved.Th.history",
  "Proved.Th.ordered",
  "Proved.Th.replay",
  "Proved.Th.reuse",
  "Proved.Prop.bit",
  "Proved.Prop.flag",
  "Proved.Lem.optionalTransfer",
  "Proved.Cor.selected",
  "Proved.Lem.sandwich",
  "Applied.SignedSeparate.ps",
  "Applied.SignedSeparate.bbs",
  "Applied.IssuedRecovery.suite",
  "Applied.HeldReuse.date",
  "Applied.HeldReuse.polynomial",
  "Security.Concrete.PsRead.credential",
  "Security.Concrete.BbsRead.credential",
  "Security.Concrete.PublicSlots.complete",
  "Security.Concrete.SharpSlots.complete",
  "Security.Concrete.NativeRead.qualified",
  "Security.Concrete.DisjointFamily.qualified",
  "Applied.RegisteredReplay.bound"]

def excluded : List String := [
  "Proved.Th.multiuser", "Proved.Prop.afterShows", "Paper.Th.multiuser",
  "Paper.Prop.afterShows", "Applied.AfterShows.", "Applied.RegisteredRows.",
  "Applied.HolderRelease.", "Theory.Oracle.Multiuser.", "Theory.Oracle.Diary.",
  "Model.Service.", "Security.Holders.Batch.", "Applied.SinglePaid."]

def controls : List String := ["Proved.Th.multiuser", "Applied.RegisteredRows.ps",
  "Applied.RegisteredRows.bbs", "Applied.RegisteredRows.keyed", "Applied.RegisteredRows.multiple"]

run_meta do
  let env ← getEnv
  let mut fails : Nat := 0
  for entry in controls do
    if env.contains ("CredProofs." ++ entry).toName then throwError "excluded {entry} present"
  for root in targets do
    let seed := ("CredProofs." ++ root).toName
    let seen ← closure env seed
    let mut hits : List String := []
    let others := (seen.toList.filter (· != seed)).map (·.toString)
    for p in excluded do
      if others.any (fun n => n.startsWith ("CredProofs." ++ p)) then
        hits := p :: hits
    let mut expected := []
    if root == "Security.Concrete.PublicSlots.complete" || root == "Security.Concrete.SharpSlots.complete" then
      expected := ["Security.Concrete.NativeRead.qualified","Security.Predicates.Family.reconcile"]
    if root.startsWith "Applied.SignedSeparate." || root == "Applied.IssuedRecovery.suite" then
      expected := ["Security.Concrete.DisjointFamily.qualified","Security.Predicates.Family.reconcile"]
    if root.startsWith "Applied.HeldReuse." then
      expected := ["Security.Concrete.SourceLaw.privacy","Theory.Oracle.History.history"]
    for token in expected do
      unless seen.contains ("CredProofs." ++ token).toName do throwError "{root} missing {token}"
    let ok := hits.isEmpty
    unless ok do fails := fails + 1
    IO.println s!"{if ok then "PASS" else "REVIEW"} {root} {seen.size} reaches {expected} hits {hits}"
  unless fails == 0 do throwError "{fails} scope checks need review"
  IO.println s!"PASS {targets.length} target declarations and {controls.length} absent controls"

end PaperAReview
