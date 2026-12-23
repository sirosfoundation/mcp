import Bridges
import Applications
import Bridges.ApplicationCorrespondence.OriginalTypes
import Lean

open Lean
set_option maxHeartbeats 0

private def kind (c : ConstantInfo) : String :=
  match c with
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

run_meta do
  let env ← getEnv
  let mut count : Nat := 0
  let mut rejected : Nat := 0
  let roots : List Name := [`Spec, `Proofs, `Bridges, `Applications]
  for (n,c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless roots.any (·.isPrefixOf m) do continue
    count := count+1
    let ax ← collectAxioms n
    if c.isAxiom || c.isUnsafe || c.isPartial ||
        ax.any (fun a => !([`propext,`Classical.choice,`Quot.sound].contains a)) then
      IO.println s!"REJECTED {n} {m} {ax}"
      rejected := rejected + 1
    IO.println s!"ROW\t{n}\t{m}\t{kind c}\t{ax.toList.map Name.toString |>.mergeSort (· ≤ ·)}"
  if count == 0 || rejected != 0 then throwError "inventory count {count}, rejected {rejected}"
  logInfo m!"PASS {count} additions"
