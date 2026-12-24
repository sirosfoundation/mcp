import CredProofs.Security.Concrete.PsCharge
import CredProofs.Security.Concrete.HeldFinite

/-! §VII.A. One nonzero signing draw per held credential. Each recurrent call receives the complete previous verifier table after the observer's bounded reads. -/
namespace CredProofs.Security.Concrete.PsSession
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.PsPort Concrete.PsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)
open Concrete.TransferTable
open Concrete.PsBoard
variable (g : PsBoard.Public G H) (n : N) (t : Board G H T N D) (x : Witness G)
local notation "reg" => PsPort.inputs s
local notation "orc" => oracle (Key H) N D G (First T G)

open Concrete.PsWallet Concrete.PsCharge
structure Schedule (G H T N D : Type) where
  Agent : Type
  init : PsBoard.Public G H → Law (Agent × Board G H T N D)
  rounds : PsBoard.Public G H → Nat
  budget : PsBoard.Public G H → Nat → Nat
  choose : (a : PsBoard.Public G H) → (j : Nat) → Agent → Board G H T N D →
    Law (Client (FamilyKey G H T N D) Word (N × Agent) (budget a j))
  update : PsBoard.Public G H → Nat → Agent → N → PacketView G H T N D → Law Agent
  finite : ∀ a z, possible (init a) z → Oracle.consistent z.2

variable (b : Schedule G H T N D)
def session : History (orc) where
  Public := PsBoard.Public G H
  Credential := Witness G
  Agent := b.Agent
  Request := N
  Packet := Wire G H N D
  init := b.init
  rounds := b.rounds
  budget := b.budget
  choose := b.choose
  update := b.update
  showReal := fun g x n t => PsWallet.actual s pm g n t x

def transfer : Transfer (session s pm b) G (DatePart G) (OptionalPart pm) D where
  model := model s pm
  digest := digest s
  extend := extend s pm
  verify := fun g n => assess (reg) pm g.1 n
  canAsk := relevant s pm
  prior := prior s pm

theorem consistent (ok : eligible s pm g x) (hh : s.h ≠ 0)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    (transfer s pm b).consistentDraw scalarOrder g x n t (frontLaw (PsRebuild.kept s pm x)) :=
  ⟨PsJoint.joint s pm g n t x,PsJoint.left s pm g n t x ok,
    PsJoint.right s pm g n t x cyc ok,PsCharge.contact s pm g n t x ok,
    fun a _ => PsCharge.charge s pm g n t x ok hh a⟩

theorem finite (ok : eligible s pm g x) (ht : Oracle.consistent t)
    (r : PacketView G H T N D) (hr : possible (PsWallet.actual s pm g n t x) r) :
    Oracle.consistent r.verifier := by
  rw [possible,support_eq_of_evalDistEq (checked s pm g n t x ok)] at hr
  simp only [mem_support_bind_iff,mem_support_pure_iff] at hr
  obtain ⟨v,_,w,_,rfl⟩ := hr
  unfold PsWallet.observed PsWallet.attempt
  split
  · exact finite_write (orc).equal t ht _
  · exact ht

theorem reached (ok : eligible s pm g x)
    (live : (session s pm b).reachable g x n t) : Oracle.consistent t :=
  HeldFinite.reached (session s pm b) g x (b.finite g)
    (fun q u hu => finite s pm g q u x ok hu) n t live

def joint (p : Law PSKeys) (m : Vector6) : Law (PsBoard.Public G H × Witness G) := do
  let k ← p
  let sig ← PS.issue (draw Frˣ) s.signBase (IssuerKeys.plain k) m
  return (publish s pm (key s k) m,m,sig)

theorem supported (p : Law PSKeys) (m : Vector6)
    (ok : Owners.usable s.scope s.base s.z m) (base : s.signBase ≠ 0)
    (h : possible (joint s pm p m) (g,x)) :
    eligible s pm g x ∧ x.1 = m ∧ g.2.2 = hide pm (Pseudonym.nym s.z s.scope m) := by
  simp only [possible,joint,mem_support_bind_iff,mem_support_pure_iff,Prod.mk.injEq] at h
  obtain ⟨k,_,sig,seen,rfl,rfl⟩ := h
  have issued : possible ((PsPort.reg s).sign k m) (some sig) :=
    (show some sig ∈ support (some <$> PS.issue (draw Frˣ) s.signBase (IssuerKeys.plain k) m)
      from by rw [support_map]; exact ⟨sig,seen,rfl⟩)
  exact ⟨⟨k,rfl,ok,PsPort.issued s k m sig base issued⟩,rfl,rfl⟩

end

end CredProofs.Security.Concrete.PsSession
