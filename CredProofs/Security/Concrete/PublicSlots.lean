import CredProofs.Security.Concrete.PublicScore
import CredProofs.Security.Concrete.Sibling

/-! §VII.B. Read one credential, one DATE proof and one polynomial proof from compatible transcripts of the same original. -/
namespace CredProofs.Security.Concrete.PublicSlots
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicScore

def checks (_ : K) (p : Packet K N D G B) : Fin 3 → Word → Prop :=
  ![s.verify p.header p.body,dateOK s.toSetup p.header p.family,
    pmOK s.toSetup p.header p.family]

def extract (p : Packet K N D G B) (v : Fin 3 → Packet K N D G B) : Evidence Sig X :=
  ⟨s.recover p.header p.body (v 0).body,NativeRead.read p.family (v 1).family (v 2).family⟩

def protocol : Slots.Protocol (Query K N D G F) K Vector6 N
    (Packet K N D G B) (Evidence Sig X) 3 where
  issued k r := ∃ sig, s.authentic k r sig
  key := address s
  session p := p.header.nonce
  mandatory k n p := context s k n p.header
  check := checks s
  explains := rowOK s
  extract := extract s

def issuer (k : K) (log : List Vector6) (_ : Packet K N D G B) (e : Evidence Sig X) :=
  won s k log (output e)

def credential : Prop :=
  ∀ (f : Header K N D G) (a b : B) (u v : Word),
    s.verify f a u → s.verify f b v → s.first f a = s.first f b →
    Readers.compatible (decode (F:=Fr)) u v → linked s f (s.recover f a b)

theorem decision (k : K) (n : N) (p : Packet K N D G B) (w : Words) :
    decideAt s k n p w = true ↔ context s k n p.header ∧
      ∀ i, p.header.nonce = n ∧ checks s k p i (w i) := by
  classical
  rw [decideAt,decide_eq_true_iff]
  constructor
  · rintro ⟨hc,key,date,pm⟩
    refine ⟨hc,fun i => ⟨hc.2.1,?_⟩⟩
    fin_cases i
    · exact key
    · exact date
    · exact pm
  · rintro ⟨hc,h⟩
    exact ⟨hc,(h 0).2,(h 1).2,(h 2).2⟩

theorem core (ok : credential s) (k : K) (p q : Packet K N D G B)
    (pair : Slots.beside (protocol s) k p 0 q) :
    linked s p.header (s.recover p.header p.body q.body) := by
  obtain ⟨same,u,v,left,right,ne⟩ := pair
  obtain ⟨f,first⟩ := Query.credential.inj same
  change p.header = q.header at f
  change s.first p.header p.body = s.first q.header q.body at first
  change s.verify q.header q.body v at right
  rw [← f] at first right
  exact ok p.header _ _ u v left right first ne

theorem predicates (k : K) (p : Packet K N D G B) (v : Fin 3 → Packet K N D G B)
    (pair : ∀ i, Slots.beside (protocol s) k p i (v i)) :
    good s.toSetup p.header.commitments p.family.nym (extract s p v).parts := by
  obtain ⟨h,u,u',h₀,h₀',nu⟩ := pair 1
  obtain ⟨j,w,w',h₁,h₁',nw⟩ := pair 2
  exact qualified s.toSetup p.header (v 1).header (v 2).header p.family
    (v 1).family (v 2).family u u' w w' h₀ h₀' h₁ h₁'
    (Query.date.inj h) (Query.pm.inj j) nu nw

theorem complete {S T : Type} {q : Nat}
    (d : Slots.Client (Query K N D G F) K S T N (Packet K N D G B) q)
    (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (nonce : Law N)
    (sh : Word → Law (List Word)) (ok : credential s) :
    Replay.resolves (Slots.game (protocol s) d pre nonce (oracle K N D G F))
      (Slots.reader (protocol s) d pre nonce (oracle K N D G F) (issuer s) (localTest s)) sh := by
  apply Sibling.resolve
  intro k n p start v pairs log
  exact PublicScore.resolve s k log p (extract s p v) start.1
    (core s ok k p (v 0) (pairs 0)) (predicates s k p v pairs)

end

end CredProofs.Security.Concrete.PublicSlots
