import CredProofs.Model.Early
import CredProofs.Model.Examples

/-! §IV.C. A finite two-request wallet. Its issuer records one success and
its saved state omits which request succeeded. -/
namespace CredProofs.LogReview.Example
open OracleComp ENNReal Primitives Model Model.Installation Model.Examples

/-- §IV.C, An injective public encoding, with no hiding claim. -/
def c : Commitment where
  Message := Bool
  Parameter := Unit
  Word := Bool
  Coin := Unit
  setup := pure ()
  fresh := pure ()
  commit _ b _ := b

/-- §IV.C, The committed coordinate is fixed and only the unobserved one varies. -/
def row (b : Bool) : Fin 2 → c.Message := ![true,b]

/-- §IV.C, Compare a request bit with the hidden issuer bit. -/
def sameBit (x y : Bool) : Bool := x == y

/-- §IV.C, Exactly one of the two requests succeeds, selected by an independent fair bit. -/
def auth : Authentication c.Message Unit 2 where
  Key := Unit
  Credential := Unit
  Record := Fin 2 → c.Message
  registered _ _ := True
  auth _ m _ := m 0 = true
  State := Bool
  generate := (fun b => ((),b)) <$> fair
  sign _ b m := pure (if (m 0 : Bool) && (sameBit (m 1) b) then some () else none,b)
  matchRecord _ r m _ := r = m

/-- §IV.C, One predicate reads just the committed first coordinate. -/
def f : Family c 2 1 := ⟨Bool,1,fun _ =>
  ⟨1,Unit,Unit,fun _ _ _ => True,fun _ _ m _ => m 0 = true⟩⟩

/-- §IV.C, Both verifiers check that the first coordinate equals true. -/
def s : Installation f auth where
  contextOK _ _ := True
  core := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove _ _ _ _ := pure (some ())
    check _ _ _ x _ := x.commitments 0 = true }
  members _ := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove _ _ _ _ := pure (some ())
    check _ _ _ x _ := x.chosen (0 : Fin 1) = true }

/-- §IV.C, The nonce is a fresh fair bit independent of the signing state. -/
def g : Early s := ⟨Bool,id,Equiv.refl _,fun _ _ => true,fair,fun q n => q.context = n⟩

/-- §IV.C, The request discloses nothing and selects only the first coordinate. -/
def q (n : Bool) : f.Request := ⟨[],fun _ => 0,n,fun _ _ => 0,fun _ => ()⟩

/-- §IV.C, The wallet saves only unit and discards which of its two requests succeeded. -/
def w : g.Wallet Unit 2 where
  beginAt _ := pure (.inr (row false,fun _ =>
    pure (.inr (row true,fun _ => pure ()))))
  present _ _ _ n := (q n,(fun _ => true),some (),fun _ => some ())

/-- §IV.C, Public index, saved state and fresh nonce form the reader input. -/
def tape (n : Bool) : g.Tape Unit := ((),(),n)

end CredProofs.LogReview.Example
