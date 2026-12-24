import CredProofs.Security.Concrete.SeparatePort
import CredProofs.Security.Concrete.DisjointBbs
import CredProofs.Security.Concrete.DisjointPs

/-! App. D.C. The two public adapters use their own full-width first messages, verifier equations, exceptions and authentication outputs. The family and its two partner tests are shared. -/
namespace CredProofs.Security.Concrete.SeparatePublic
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair
open Model Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.DisjointFamily Concrete.DisjointJoin Concrete.DisjointSlice
open Concrete.SeparatePort
variable {H T : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
abbrev PsBody (G : Type) := (G × G) × Fr × DisjointPs.Response
abbrev PsImage (T G : Type) := (G × G) × T × Fr × (Fin 3 → G)

section
variable (s : PsPort.Config G H T N D) (hash : Hash (PsPort.Key H) N G D)

def ps : Method (PsPort.Key H) N D G (PsBody G) (PsImage T G) (G × G) Empty where
  toSetup := s.toSetup
  hash := hash
  first f z := (z.1,DisjointPs.first s f z.1.1 z.1.2 z.2)
  verify _ z w := PS.accepts decode z.1.1 z.2.1 w
  auth := Relations.psCheck (PsPort.pairing s) s.bp
  other _ := Empty.elim
  recover _ a b :=
    let r := Readers.diff a.2 b.2
    .inl (r.1,(a.1.1,a.1.2-r.2.1 • a.1.1),r.2.2)

theorem psCheck : SeparatePort.sound (ps s hash) := by
  rintro f p h ⟨⟨a,b⟩,v⟩ ⟨⟨a',b'⟩,w⟩ x y ok yes eq ne
  obtain ⟨pts,body⟩ := Prod.mk.inj eq
  change (a,b) = (a',b') at pts
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pts
  have left : PS.accepts decode a v.1 x := ok
  have right : PS.accepts decode a w.1 y := yes
  exact DisjointPs.recover s f p h a b v w left.1
    (by rw [left.2,right.2]; exact ne) body
end

abbrev BbsBody (G : Type) := (G × G × G) × Fr × DisjointBbs.Response
abbrev BbsImage (G : Type) := (G × G × G) × G × G × (Fin 3 → G)
variable (s : BbsPort.Config G H T N D) (hash : Hash H N G D)

def report (f : Frame H N D G) (a : G) (r : DisjointBbs.Response) :
    Raw (G × Fr) BbsPort.Exception :=
  let m := Registration.prepend f.disclosed r.2.2.2.1
  if r.2.1 = 0 then .inr (.inl r.1)
  else if r.2.2.1 = 0 then .inr (.inr m)
  else .inl (m,((r.2.2.1/r.2.1) • a,r.1),r.2.2.2.2)

def bbs : Method H N D G (BbsBody G) (BbsImage G) (G × Fr) BbsPort.Exception where
  toSetup := s.toSetup
  hash := hash
  first f z := (z.1,DisjointBbs.first s f z.1.1 z.1.2.1 z.1.2.2 z.2)
  verify f z w := BBS.checks decode w (BbsPort.pairing s) f.context s.bp z.1.1 z.1.2.1
    z.1.2.2 f.commitments z.2.1 z.2.2
  auth k := Relations.bbsCheck (BbsPort.pairing s) s.bp k (BbsPort.num s k)
  other := BbsPort.exceptional s
  recover f a b := report f a.1.1 (Readers.diff a.2 b.2)

theorem bbsCheck : SeparatePort.sound (bbs s hash) := by
  rintro f p h ⟨a,v⟩ ⟨b,w⟩ x y ok yes eq ne
  obtain ⟨pts,body⟩ := Prod.mk.inj eq
  change a = b at pts
  subst b
  dsimp only [bbs] at ok yes ⊢
  obtain ⟨av,_,nz,_,_,_,_,_,_,_,_,pair⟩ := ok
  have auth := DisjointBbs.recover s f p h a.1 a.2.1 a.2.2 v w nz pair
    (by rw [av,yes.1]; exact ne) body
  dsimp only at auth
  unfold report
  dsimp only
  split
  next hz => rw [ite_eq_left hz] at auth; exact auth
  next nz =>
    rw [ite_eq_right nz] at auth
    split
    next hz => rw [ite_eq_left hz] at auth; exact auth
    next hz => rw [ite_eq_right hz] at auth; exact auth
end

end CredProofs.Security.Concrete.SeparatePublic
