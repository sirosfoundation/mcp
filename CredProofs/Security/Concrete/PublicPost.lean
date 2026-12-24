import CredProofs.Security.Concrete.Slots

/-! App. D.E. The public reporter can replay and assemble a candidate
    without an issuer predicate, signing key or record history. Only the
    challenger decides what score the submitted candidate receives. -/
namespace CredProofs.Security.Concrete.PublicPost
open OracleComp Schemes Primitives Model Schemes.Honest
noncomputable section
variable {A I S T N P E O : Type} {q m : Nat}

def port (R : Type) (address : P → Fin m → A) (session : P → N)
    (check : I → P → Fin m → Word → Prop) (read : P → (Fin m → P) → E) :
    Slots.Protocol A I R N P E m where
  issued _ _ := False
  key := address
  session := session
  mandatory _ _ _ := True
  check := check
  explains _ _ _ _ := False
  extract := read

abbrev PacketRun (A P : Type) (q m : Nat) :=
  P × (Fin (q + m) → Option A) × Table A Word

/-- R is the row type for the empty replay ledger. There is no input log.
    The verifier argument tests public responses at a single slot. -/
def submit (R : Type) (address : P → Fin m → A) (session : P → N)
    (check : I → P → Fin m → Word → Prop) (read : P → (Fin m → P) → E)
    (output : P → E → O) (d : Slots.Client A I S T N P q)
    (nonce : Law N) (o : Oracle A Word) (shuffle : Word → Law (List Word))
    (pk : I) (state : S) (table : Table A Word) :
    Law (N × PacketRun A P q m × Option O) := do
  let f := port R address session check read
  let prior : Law (Phase A Word I S R) := pure ⟨pk,state,table,[]⟩
  let z ← (Slots.game f d prior nonce o).trials shuffle
  let result := Slots.compute f d prior nonce o z.1.2 z.2
  return (z.1.1.2.1,z.1.2,result.map (output z.1.2.1))

end
end CredProofs.Security.Concrete.PublicPost
