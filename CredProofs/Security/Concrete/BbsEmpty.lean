import CredProofs.Security.Concrete.HeldView
import CredProofs.Security.Concrete.BbsTape
import CredProofs.Security.Concrete.HonestRates

/-! App. E.B. An empty source with a real zero-read refusal, a two-read late stop and two or three cells on release. The PM field and its reply are absent for DATE alone. -/
namespace CredProofs.Security.Concrete.BbsEmpty
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.BbsPort Concrete.BbsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)

def pre (pkt : Draft H N D G) := ∀ j, pkt.header.commitments j ≠ 0
def post (pkt : Draft H N D G) :=
  pkt.body.c ≠ 0 ∧ nonzero pkt.body.z ∧
  guard pm (FamilyTape.late s.toSetup pkt.header.commitments pkt.family)
abbrev View (G H N D : Type) :=
  Report (Submitted H N D G (Body G)) (Cache H N D G (First G))
def empty : Cache H N D G (First G) := fun _ => none
open scoped Classical in
def emit (pk : H) (n : N) (w : Words) (pkt : Draft H N D G) : View G H N D :=
  if pre pkt then
    if post s pm pkt then
      released (BbsPort.inputs s) pm pk n (strip pm pkt w) empty
    else refusal (ThreeFresh.pair (oracle H N D G (First G)) empty
      (address (BbsPort.inputs s) pkt) w)
  else refusal empty

def cut (v : View G H N D) : Option (Option (Retained G pm)) :=
  v.packet.map (fun x => some (capture pm x.1.header.commitments x.1.family x.2))

theorem available (pk : H) (n : N) (w : Words) (pkt : Draft H N D G) :
    cut pm (emit s pm pk n w pkt) ≠ none ↔ pre pkt ∧ post s pm pkt := by
  by_cases a : pre pkt
  · by_cases b : post s pm pkt <;> simp [emit,a,b,cut,released,refusal]
  · simp [emit,a,cut,refusal]

theorem keeps (pk : H) (n : N) (w : Words) (pkt : Draft H N D G)
    (E : Option (Retained G pm) → Prop)
    (h : succeeds E (cut pm (emit s pm pk n w pkt))) :
    E (Kept.take s.toSetup pm pkt.header.commitments pkt.family w) := by
  have yes := (available s pm pk n w pkt).mp (by
    obtain ⟨x,hx,_⟩ := h
    simp [hx])
  obtain ⟨x,hx,hE⟩ := h
  simp only [emit,ite_eq_left yes.1,ite_eq_left yes.2,cut,released,Option.map_some,
    capture_strip,Option.some.injEq] at hx
  rw [Kept.take,ite_eq_left yes.2.2.2,hx]
  exact hE

def presented (pk : H) (m : Vector6) (sig : G × Fr) (n : N) (w : Words) (v : BbsReply.Coins) :=
  emit s pm pk n w (play s pk m sig n v (decode ∘ w))
def whole (pk : H) (m : Vector6) (n : N) : Option (G × Fr) → Law (View G H N D)
  | none => pure (refusal empty)
  | some sig => do
    let w ← words
    let v ← draw BbsReply.Coins
    return presented s pm pk m sig n w v

def sample (pk : H) (pair : G × G) (d : Fr) (nym : G) (n : N) :=
  do
    let w ← words
    let v ← draw BbsReply.Coins
    return emit s pm pk n w (BbsTape.build s pk pair d (hide pm nym) n w v).packet

theorem hide_nym (pk : H) (pair : G × G) (d : Fr) (nym : G) (n : N)
    (w : Words) (v : BbsReply.Coins) :
    emit s pm pk n w (BbsTape.build s pk pair d nym n w v).packet =
      emit s pm pk n w (BbsTape.build s pk pair d (hide pm nym) n w v).packet := by
  cases pm
  · have same : post s false (BbsTape.build s pk pair d nym n w v).packet =
        post s false (BbsTape.build s pk pair d (hide false nym) n w v).packet := by
      simp [post,Kept.guard,BbsTape.build,BbsTape.pack]
    unfold emit
    split
    · split
      · next h => rw [same] at h; rw [ite_eq_left (by assumption),ite_eq_left h]; rfl
      · next h => rw [same] at h; rw [ite_eq_left (by assumption),ite_eq_right h]; rfl
    · rw [ite_eq_right (by assumption)]
  · rfl
end

end CredProofs.Security.Concrete.BbsEmpty
