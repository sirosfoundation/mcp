import CredProofs.Model.Run
import CredProofs.Primitives.Oracle
import CredProofs.Foundations.Independent

/-! §Appendix D, S12. Direct PS comparison. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Direct
open CredProofs.Primitives
noncomputable section

open CredProofs.Model
variable {F G K N A W P D X Y : Type} [Field F] [AddCommGroup G] [Module F G]

/-- §Appendix D, S12, fresh zero-message commitments and visible installation on success. -/
def direct [DecidableEq A] (field : Law F) (h : G)
    (digest : (Fin 2 → G) → D)
    (pairSim : (Fin 2 → G) → D → Law X)
    (attach : (Fin 2 → G) → D → X → Law (Option (P × List (A × W))))
    (t : Table A W) : Law (Option P × Table A W) := do
  let r ← independent 2 (X := fun _ => F) (fun _ => field)
  let C := fun i => r i • h
  let d := digest C
  let x ← pairSim C d
  match ← attach C d x with
  | none => return (none,t)
  | some (p,cells) =>
    if cells.any (fun y => (t y.1).isSome) then return (none,t)
    let u : Table A W := cells.foldl (fun (u : Table A W) y => Function.update u y.1 (some y.2)) t
    return (some p,u)

/-- §Appendix D, S12, average actual fields, retaining the registered public key and nonce. -/
def mix (keys : Law K) (signDraw : Law Y) (nonce : Law N) (publish : K → X)
    (wallet : K → Y → N → Law P) : Law (X × N × P) := do
  let k ← keys
  let u ← signDraw
  let n ← nonce
  return (publish k,n,← wallet k u n)

end
end CredProofs.Schemes.Direct
