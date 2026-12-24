import CredProofs.Security.Concrete.PsRebuild

/-! App. E.B. A single coupling controls both table snapshots and the optional verifier. The same local reconstruction works for marked real wallets. -/
namespace CredProofs.Security.Concrete.PsJoint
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

open Concrete.PsWallet Concrete.PsRebuild
def kernel (z : Option (Retained G pm)) :=
  let := (orc).equal
  Visible.rebuild g n t (digest s) (extend s pm) z >>= Visible.visible (assess (reg) pm g.1 n)
def redact (r : Real G H T N D) :=
  view s pm g n (TransferTable.restore t (marked s pm t r))

theorem reduction (z : Option (Retained G pm)) :
    redact s pm g n t <$> drawPair s pm g n t z =ᵈ kernel s pm g n t z := by
  cases z with
  | none =>
    simp only [drawPair,map_bind,map_pure,kernel,Visible.rebuild,pure_bind]
    let a : Law (PacketView G H T N D) := pure (refusal t)
    change (word >>= fun _ => draw Core >>= fun _ => a) =ᵈ a
    exact (EvalDistEq.bind_const word (draw Core >>= fun _ => a)).trans
      (EvalDistEq.bind_const (draw Core) a)
  | some a =>
    simp only [drawPair,map_bind,map_pure,kernel,Visible.rebuild,extend,bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro w
    apply EvalDistEq.bind_right
    intro v
    let p := resample s pm g n (digest s g n a.commitments) a w v
    change pure (redact s pm g n t (deliver (reg) pm t p)) =ᵈ
      Visible.visible (assess (reg) pm g.1 n) (fromWire (reg) pm t p)
    rw [TransferTable.observed,TransferTable.stopped,refresh]
    exact EvalDistEq.rfl

def joint := do
  let v ← draw PsReply.Coins
  let w ← words
  pure (view s pm g n (PsWallet.observed s pm g n t x v w),
    redact s pm g n t (predicted s pm g n t x v w),requests s pm g n x v)

theorem left (ok : eligible s pm g x) :
    Prod.fst <$> joint s pm g n t x =ᵈ PsWallet.actual s pm g n t x := by
  simp only [joint,map_bind,map_pure]
  exact (checked s pm g n t x ok).symm

theorem right (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) (ok : eligible s pm g x) :
    (fun z => z.2.1) <$> joint s pm g n t x =ᵈ
      (frontLaw (kept s pm x) >>= kernel s pm g n t) := by
  have eq := (localLaw s pm g n t x cyc ok).map (redact s pm g n t)
  simp only [joint,map_bind,map_pure] at eq ⊢
  exact eq.trans (EvalDistEq.bind_right _ (reduction s pm g n t))

def censored (z : Option (Retained G pm)) := marked s pm t <$> drawPair s pm g n t z

theorem marks (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) (ok : eligible s pm g x) :
    marked s pm t <$> wallet s pm g n t x =ᵈ
      (frontLaw (kept s pm x) >>= censored s pm g n t) := by
  have eq := (localLaw s pm g n t x cyc ok).map (marked s pm t)
  simp only [wallet,map_bind,map_pure] at eq ⊢
  refine EvalDistEq.trans ?_ eq
  apply EvalDistEq.bind_right
  intro v
  have e := (raw s pm g n t x v ok).map (marked s pm t)
  simp only [map_bind,map_pure,PsContact.erase s pm g n t x _ _ ok] at e
  exact e

end

end CredProofs.Security.Concrete.PsJoint
