import CredProofs.Security.Concrete.NativePair
import CredProofs.Schemes.Installation
import CredProofs.Schemes.Readers

/-! §VII and App. D. Post-nonce program and public tagged requests. A final private check may be required separately from local verification. -/
namespace CredProofs.Security.Concrete.Slots
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Honest Concrete.Scalars
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat} {o : Oracle A Word}

structure Client (A I S T N P : Type) (q : Nat) where
  coins : I → S → N → Law T
  query : I → S → N → T → Fin q → List (A × Word) → Option A
  send : I → S → N → T → List (A × Word) → P

structure Protocol (A I R N P E : Type) (m : Nat) where
  issued : I → R → Prop
  key : P → Fin m → A
  session : P → N
  mandatory : I → N → P → Prop
  check : I → P → Fin m → Word → Prop
  explains : I → R → P → E → Prop
  extract : P → (Fin m → P) → E

variable (f : Protocol A I R N P E m)
  (d : Client A I S T N P q) (pre : Law (Phase A Word I S R)) (nonce : Law N)

def game (o : Oracle A Word) : Replay A Word o where
  Issuer := I
  Row := R
  State := S
  Nonce := N
  Tape := T
  Packet := P
  Local := A ⊕ P
  Evidence := E
  M := m
  q := q
  first := pre
  issued := f.issued
  fresh := nonce
  coins := d.coins
  ask := d.query
  submit := d.send
  address := f.key
  announced p i := .inl (f.key p i)
  transcript p _ := .inr p
  binds n p _ := f.session p = n
  structureOK := f.mandatory
  verify := f.check
  compatible _ := Readers.compatible (decode (F:=Fr))
  explains := f.explains

def beside (k : I) (p : P) (i : Fin m) (t : P) : Prop :=
  f.key p i = f.key t i ∧ ∃ a b, f.check k p i a ∧ f.check k t i b ∧
    Readers.compatible (decode (F:=Fr)) a b

def assemble (p : P) (peers : Fin m → Option P) : Option E :=
  if h : ∀ i, (peers i).isSome then some (f.extract p fun i => (peers i).get (h i))
  else none

theorem all (p : P) (peers : Fin m → P) :
    assemble f p (fun i => some (peers i)) = some (f.extract p peers) := by
  simp [assemble]

def nextPacket (_ : A ⊕ P) (_ : Word) (t : A ⊕ P) (_ : Word) : Option P :=
  t.getRight?

variable (o : Oracle A Word)

def peers (z : (game f d pre nonce o).Run) (siblings : Fin m → (game f d pre nonce o).Attempt) (i : Fin m) : Option P := do
  let a ← z.2.2 (f.key z.1 i)
  let t ← (siblings i).1
  let b ← t.2.2 (f.key t.1 i)
  nextPacket (.inr z.1 : A ⊕ P) a (.inr t.1) b

def compute (z : (game f d pre nonce o).Run) (siblings : Fin m → (game f d pre nonce o).Attempt) : Option E :=
  assemble f z.1 (peers f d pre nonce o z siblings)

def reader (issuer localTest : I → List R → P → E → Prop) : (game f d pre nonce o).Reader where
  Part _ := P
  localRead _ := nextPacket
  assemble _ _ := assemble f
  issuerEvent z := succeeds (issuer z.1.1.1.issuer z.1.1.1.entitled z.1.2.1)
    (compute f d pre nonce o z.1.2 z.2)
  localEvent z := succeeds (localTest z.1.1.1.issuer z.1.1.1.entitled z.1.2.1)
    (compute f d pre nonce o z.1.2 z.2)

end

end CredProofs.Security.Concrete.Slots
