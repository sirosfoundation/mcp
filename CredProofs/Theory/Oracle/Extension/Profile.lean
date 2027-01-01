import CredProofs.Model.Partners

/-! Abstract shared-oracle experiments. The earlier and extended protocol
operate on one oracle alphabet and the same prefix law, nonce and client
budget. The scoring program sees the successful log. The reader does not.
Generalized from the integrated Slots and Sibling interfaces. -/
namespace CredProofs.ReplayExtension
open Primitives Model
noncomputable section
variable {A W I R S T N P Q E F : Type} {q m : Nat}

structure Program (A W I S T N P : Type) (q : Nat) where
  coins : I → S → N → Law T
  query : I → S → N → T → Fin q → List (A × W) → Option A
  send : I → S → N → T → List (A × W) → P

structure Protocol (A W I R N P E : Type) (m : Nat) where
  issued : I → R → Prop
  key : P → Fin m → A
  session : P → N
  mandatory : I → N → P → Prop
  check : I → P → Fin m → W → Prop
  compatible : Fin m → W → W → Prop
  explains : I → R → P → E → Prop
  extract : P → (Fin m → P) → E

variable (f : Protocol A W I R N P E m)
  (d : Program A W I S T N P q) (pre : Law (Phase A W I S R)) (nonce : Law N)

def game (o : Oracle A W) : Replay A W o where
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
  compatible := f.compatible
  explains := f.explains

def beside (k : I) (p : P) (i : Fin m) (t : P) : Prop :=
  f.key p i = f.key t i ∧ ∃ a b, f.check k p i a ∧ f.check k t i b ∧
    f.compatible i a b

def assemble (p : P) (peers : Fin m → Option P) : Option E :=
  if h : ∀ i, (peers i).isSome then some (f.extract p fun i => (peers i).get (h i))
  else none

theorem all (p : P) (peers : Fin m → P) :
    assemble f p (fun i => some (peers i)) = some (f.extract p peers) := by
  simp [assemble]

def nextPacket (_ : A ⊕ P) (_ : W) (t : A ⊕ P) (_ : W) : Option P :=
  t.getRight?

variable (o : Oracle A W)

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


def project (π : P → Q) (d : Program A W I S T N P q) : Program A W I S T N Q q :=
  ⟨d.coins, d.query, fun k s n t h => π (d.send k s n t h)⟩

structure Retains (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m) (π : P → Q) : Prop where
  key : ∀ p (i : Fin m), g.key (π p) i = f.key p i.castSucc
  nonce : ∀ p, g.session (π p) = f.session p
  start : ∀ k n p, f.mandatory k n p → g.mandatory k n (π p)
  test : ∀ k p (i : Fin m) w, g.check k (π p) i w = f.check k p i.castSucc w
  ok : ∀ i w v, f.compatible i.castSucc w v ↔ g.compatible i w v


local notation "g" => (game f d pre nonce o)

theorem picked (z : Replay.Trial g) (i : Fin m)
    (pair : succeeds (Replay.partner g z.1.1 z.1.2 i) (z.2 i).1) :
    ∃ p, peers f d pre nonce o z.1.2 z.2 i = some p ∧
      beside f z.1.1.1.issuer z.1.2.1 i p := by
  obtain ⟨t,run,h₁,h₂,key,_,u,v,old,new,fresh⟩ := pair
  obtain ⟨u',hu',accept⟩ := h₁.2
  obtain ⟨v',hv',accept'⟩ := h₂.2
  have uu := Option.some.inj (hu'.symm.trans old)
  have vv := Option.some.inj (hv'.symm.trans new)
  subst u'
  subst v'
  refine ⟨t.1,?_,key,u,v,accept,accept',fresh⟩
  change z.1.2.2.2 (f.key z.1.2.1 i) = some u at old
  change t.2.2 (f.key t.1 i) = some v at new
  simp [peers,old,run,new,nextPacket]
  rfl


end
end CredProofs.ReplayExtension
