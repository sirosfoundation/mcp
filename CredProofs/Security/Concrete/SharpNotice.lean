import CredProofs.Security.Concrete.SharpDisplay

/-! App. D.E. The holder checks a released packet on the same table. A refusal keeps its writes and gives no decision. -/
namespace CredProofs.Security.Concrete.SharpNotice
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)

variable [DecidableEq G] (k : Frˣ)

abbrev Notice (G N D : Type) := Option (Packet G N D) × Option Bool

def showAt (q : G × Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (u : Cache G N D) : Law (Notice G N D × Cache G N D) := do
  let (p,v) ← SharpDisplay.display s (k.val • s.U) q secret sig n u
  match p with
  | none => pure ((none,none),v)
  | some a =>
    let (b,y) ← verify s k.val n a v
    pure ((some a,some b),y)

end

end CredProofs.Security.Concrete.SharpNotice
