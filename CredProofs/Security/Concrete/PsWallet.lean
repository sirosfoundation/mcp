import CredProofs.Security.Concrete.PsBoard
import CredProofs.Security.Concrete.Lookup

/-! §VII.A. One PS wallet call from an arbitrary table followed by the actual optional verification. Resolve old cells before responding. -/
namespace CredProofs.Security.Concrete.PsWallet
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

variable (v : PsReply.Coins) (w : Words)
def enabled := Kept.guard pm (ready s.toSetup v.2.2)

open scoped Classical in
def run : Law (Real G H T N D) :=
  if enabled s pm v then do
    let (a,t') ← Lookup.read (orc).equal pm t (ask s g n x v)
    pure (some (trial s pm g n x v a),t')
  else pure (none,t)

def wallet := draw PsReply.Coins >>= run s pm g n t x
def actual := wallet s pm g n t x >>= Visible.visible (assess (reg) pm g.1 n)

open scoped Classical in
def attempt (a : Words) : Real G H T N D :=
  if enabled s pm v then deliver (reg) pm t (trial s pm g n x v a)
  else (none,t)
def observed :=
  attempt s pm g n t x v (Lookup.lookup pm t (ask s g n x v) w)
def predicted := attempt s pm g n t x v w
def marked := mark t (keys (reg) pm)
def view := record (reg) pm g.1 n

theorem raw (ok : eligible s pm g x) :
    run s pm g n t x v =ᵈ (do let a ← words; pure (observed s pm g n t x v a)) := by
  by_cases h : enabled s pm v
  · rw [run,ite_eq_left h]
    refine ((Lookup.supplied _ pm t _ (Triad.injective (reg)
      (play s g.1 x.1 x.2 n v 0))).bind_left _).trans ?_
    simp only [bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro z
    simp only [observed,attempt,ite_eq_left h,deliver,write,alignment s pm g n x _ _ ok]
    exact EvalDistEq.rfl
  · simp only [run,observed,attempt,ite_eq_right h]
    exact (EvalDistEq.bind_const _ _).symm

theorem checked (ok : eligible s pm g x) :
    actual s pm g n t x =ᵈ (do
      let b ← draw PsReply.Coins
      let z ← words
      pure (view s pm g n (observed s pm g n t x b z))) := by
  simp only [actual,wallet,bind_assoc]
  apply EvalDistEq.bind_right
  intro b
  refine ((raw s pm g n t x b ok).bind_left _).trans ?_
  simp only [bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro z
  unfold observed attempt
  split
  · unfold deliver; rw [HeldView.visible]; exact EvalDistEq.rfl
  · exact EvalDistEq.rfl
end

end CredProofs.Security.Concrete.PsWallet
