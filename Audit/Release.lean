import CredProofs
import Audit.Scan
import Audit.Concrete
import Audit.Reuse
import Audit.PaperAReview
import Audit.Addition
import Audit.Requests
import Audit.Logged
import Audit.Route
import Audit.Studies
import Audit.Sanity.Check
import Lean

/-! Inspect the full audit environment. The two sets of roots are kept
separate. Traverse external logical dependencies as well as local ones. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[]
  let mut nrModules := 0
  let mut count := 0
  let mut nrTheorems := 0
  let mut report := ""
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let lib := m == `CredProofs || (`CredProofs).isPrefixOf m
    unless lib || (`Audit).isPrefixOf m do continue
    nrModules := nrModules + 1
    IO.println s!"MODULE\t{m}"
    for n in env.header.moduleData[i]!.constNames do
      if seen.contains n then continue
      seen := seen.insert n
      pending := pending.push n
      let some d := env.find? n | throwError "absent {n}"
      if d.isAxiom then throwError "first-party axiom {n}"
      let axs ← collectAxioms n
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "forbidden axiom {ax} used by {n}"
      let origin := if lib then "library" else "audit"
      let kind := if d.isTheorem then "thm" else "data"
      report := report ++ s!"{origin}\t{kind}\t{n}\t{String.intercalate " " ((axs.map Name.toString).qsort (· < ·)).toList}\n"
      count := count + 1
      if d.isTheorem then nrTheorems := nrTheorems + 1
  let mut j := 0
  while j < pending.size do
    let n := pending[j]!
    j := j + 1
    let some d := env.find? n | throwError "unresolved {n}"
    if d.isUnsafe || n == `sorryAx || n == `Lean.ofReduceBool then
      throwError "invalid proof dependency {n}"
    for k in d.getUsedConstantsAsSet do
      unless seen.contains k do
        seen := seen.insert k
        pending := pending.push k
  IO.FS.writeFile ".lake/review/Axioms.tsv" report
  IO.println s!"TOTAL\t{nrModules}\t{count}\t{nrTheorems}\t{j}"
