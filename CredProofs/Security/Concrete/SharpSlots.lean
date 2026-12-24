import CredProofs.Security.Concrete.Sibling
import CredProofs.Security.Concrete.SharpAudit

/-! §VII.C. Four replay roles on the actual native challenges. The designated check is on the original. The four sibling tests are public. -/
namespace CredProofs.Security.Concrete.SharpSlots
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.NativeRead Concrete.Wiring Schemes.Readers
open Concrete.SharpLinear
open Concrete.SharpCore
open Model Concrete.SharpAudit

def initial (k : G) (n : N) (p : Packet G N D) : Prop :=
  context s k n p.header ∧ s.U ≠ s.H ∧
  ∃ x : Fr, Relations.sharpCheck s.U k p.body.a p.body.b x

def verifyAt (_ : G) (p : Packet G N D) : Fin 4 → Word → Prop :=
  ![fun w => p.body.blinded ≠ 0 ∧ p.holder.1 = decode w,
    fun w => p.body.a ≠ 0 ∧ p.body.d ≠ 0 ∧ (∀ i, p.header.commitments i ≠ 0) ∧
      p.validity.1 = decode w,
    dateOK s.toSetup p.header p.family,
    pmOK s.toSetup p.header p.family]

def extract (p : Packet G N D) (v : Fin 4 → Packet G N D) : Evidence G :=
  ⟨SharpCore.recover p (v 0) (v 1),NativeRead.read p.family (v 2).family (v 3).family⟩

def protocol : Slots.Protocol (Query G N D) G (Row G) N (Packet G N D) (Evidence G) 4 where
  issued k r := ∃ x : Frˣ, k = x.val • s.U ∧ ∃ a : G × Fr,
    a.1 ≠ 0 ∧ x.val + a.2 ≠ 0 ∧ (x.val + a.2) • a.1 = Keyed.numerator s.B s.Y r.1 r.2
  key := address s
  session p := p.header.nonce
  mandatory := initial s
  check := verifyAt s
  explains k r p e := ∃ x, k = x • s.U ∧ rowOK s x r p e
  extract := extract

theorem scalar {x y : Fr} (hu : s.U ≠ 0) (h : x • s.U = y • s.U) : x = y := by
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (x-y) • s.U = 0 by rw [sub_smul,h,sub_self])).resolve_right hu)

theorem decision (k : Frˣ) (z : N × Packet G N D) (w : Words) :
    judge s k.val z w = true ↔ initial s (k.val • s.U) z.1 z.2 ∧
      ∀ i, z.2.header.nonce = z.1 ∧ verifyAt s (k.val • s.U) z.2 i (w i) := by
  rw [judge_iff]
  constructor
  · rintro ⟨hc,⟨dif,eq,ha,hd,hz,op,h₀,h₁⟩,atD,atP⟩
    rw [hc.1] at eq
    refine ⟨⟨hc,dif,k.val,eq⟩,fun i => ⟨hc.2.1,?_⟩⟩
    fin_cases i
    · exact ⟨hz,h₀⟩
    · exact ⟨ha,hd,op,h₁⟩
    · exact atD
    · exact atP
  · rintro ⟨⟨hc,dif,x,base,nz,pub,eq⟩,tests⟩
    have same := scalar s base pub
    subst x
    have ha : z.2.body.blinded ≠ 0 ∧ z.2.holder.1 = decode (w 0) := (tests 0).2
    have hb : z.2.body.a ≠ 0 ∧ z.2.body.d ≠ 0 ∧ (∀ i, z.2.header.commitments i ≠ 0) ∧
        z.2.validity.1 = decode (w 1) := (tests 1).2
    refine ⟨hc,⟨dif,⟨base,hc.1.trans_ne nz,hc.1,eq⟩,hb.1,hb.2.1,ha.1,hb.2.2.1,
      ha.2,hb.2.2.2⟩,(tests 2).2,(tests 3).2⟩

def issuer (k : G) (log : List (Row G)) (p : Packet G N D) (e : Evidence G) :=
  ∃ x : Fr, s.U ≠ 0 ∧ k = x • s.U ∧ won s x log p e

theorem core (k : G) (p : Packet G N D) (v : Fin 4 → Packet G N D) (x : Fr)
    (key : p.body.b = x • p.body.a)
    (pair : ∀ i, Slots.beside (protocol s) k p i (v i)) :
    holds s x p (extract p v).core := by
  obtain ⟨h,u,u',h₀,h₀',nu⟩ := pair 0
  obtain ⟨j,w,w',h₁,h₁',nw⟩ := pair 1
  change _ ∧ p.holder.1 = decode u at h₀
  change _ ∧ (v 0).holder.1 = decode u' at h₀'
  change p.body.a ≠ 0 ∧ p.body.d ≠ 0 ∧ _ ∧ p.validity.1 = decode w at h₁
  change _ ∧ _ ∧ _ ∧ (v 1).validity.1 = decode w' at h₁'
  exact sound s x p (v 0) (v 1) h₁.1 h₁.2.1 key h j
    (by rw [h₀.2,h₀'.2]; exact nu) (by rw [h₁.2.2.2,h₁'.2.2.2]; exact nw)

theorem predicates (k : G) (p : Packet G N D) (v : Fin 4 → Packet G N D)
    (pair : ∀ i, Slots.beside (protocol s) k p i (v i)) :
    good s.toSetup p.header.commitments p.family.nym (extract p v).parts := by
  obtain ⟨h,u,u',h₀,h₀',nu⟩ := pair 2
  obtain ⟨j,w,w',h₁,h₁',nw⟩ := pair 3
  exact qualified s.toSetup p.header (v 2).header (v 3).header p.family
    (v 2).family (v 3).family u u' w w' h₀ h₀' h₁ h₁'
    (Query.date.inj h) (Query.pm.inj j) nu nw

theorem complete {S T : Type} {q : Nat}
    (d : Slots.Client (Query G N D) G S T N (Packet G N D) q)
    (pre : Law (Phase (Query G N D) Word G S (Row G))) (nonce : Law N)
    (sh : Word → Law (List Word)) :
    Replay.resolves (Slots.game (protocol s) d pre nonce (oracle G N D))
      (Slots.reader (protocol s) d pre nonce (oracle G N D) (issuer s) (fun _ _ _ _ => False)) sh := by
  apply Sibling.resolve
  intro k n p start v pairs log
  obtain ⟨_,_,x,hu,_,key,eq⟩ := start
  rcases resolve s x log p (extract p v) (core s k p v x eq pairs)
      (predicates s k p v pairs) with ⟨r,mem,ok⟩|bad
  · exact .inl ⟨r,mem,x,key,ok⟩
  · exact .inr (.inl ⟨x,hu,key,bad⟩)

end

end CredProofs.Security.Concrete.SharpSlots
