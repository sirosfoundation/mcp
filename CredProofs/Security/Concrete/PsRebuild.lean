import CredProofs.Security.Concrete.PsContact
import CredProofs.Security.Concrete.FrontSplit

/-! App. E.B. Replace only the PS proof at a fixed opening. Reuse the retained DATE and optional PM replies verbatim at the PS digest. -/
namespace CredProofs.Security.Concrete.PsRebuild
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

open Concrete.PsWallet Concrete.FrontSplit
def kept (s : Config G H T N D) (pm : Bool) (x : Witness G) :=
  Kept.actual s.toSetup pm x.1

def add (z : Option (Retained G pm)) (w : Word) (u : Core) : Real G H T N D :=
  match z with
  | none => (none,t)
  | some a => deliver (reg) pm t (resample s pm g n (digest s g n a.commitments) a w u)

theorem ignores (v : FrontTape) (b c a d : Word) :
    kept s pm x v.1 v.2 ![a,b,c] = kept s pm x v.1 v.2 ![d,b,c] := by
  cases pm <;> rfl

theorem compare (k : PSKeys) (v : FrontTape) (w : Words) (r : Frˣ) (u : Core)
    (hu : r.val • s.h = x.2.1) (auth : x.2.2 = exponent k x.1 • x.2.1) :
    let a := publish s pm (key s k) x.1
    let l := PsTape.replaceCore x.1 v.1 (exponent k x.1) r (decode (w 0)) u
    add s pm a n t (kept s pm x v.1 v.2 w) (w 0) l =
      predicted s pm a n t x (pack v u) w := by
  let C := commits s.toSetup x.1 v.1
  let p := answer s.toSetup x.1 v.1 v.2 (decode (w 1)) (decode (w 2))
  have gate : Kept.guard pm (FamilyTape.late s.toSetup C p) ↔ enabled s pm (pack v u) :=
    imp_congr_right (fun _ => FamilyTape.gate s.toSetup x.1 v.1 _ _ v.2)
  dsimp only [kept,Kept.actual,Kept.take,predicted,PsWallet.attempt]
  rw [propext gate]
  split
  · dsimp only [add,resample]
    rw [PsTape.sameCore _ _ _ _ _ _ _ _ hu auth]
    cases pm <;> rfl
  · rfl

theorem localDraw (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ok : eligible s pm g x) (v : FrontTape) (w : Words) :
    (fun u => predicted s pm g n t x (pack v u) w) <$> draw Core =ᵈ
      add s pm g n t (kept s pm x v.1 v.2 w) (w 0) <$> draw Core := by
  obtain ⟨k,rfl,_,verify,auth⟩ := ok
  obtain ⟨r,hu⟩ := Representation.coordinate _ _ cyc verify.1
  have law := (Uniform.permute _ (PsTape.coreInjective x.1 v.1 (exponent k x.1)
    r (decode (w 0)))).map
    (add s pm (publish s pm (key s k) x.1) n t (kept s pm x v.1 v.2 w) (w 0))
  rw [← comp_map] at law
  refine EvalDistEq.trans ?_ law
  rw [show (fun u => predicted s pm (publish s pm (key s k) x.1) n t x (pack v u) w) =
    add s pm (publish s pm (key s k) x.1) n t (kept s pm x v.1 v.2 w) (w 0) ∘
      PsTape.replaceCore x.1 v.1 (exponent k x.1) r (decode (w 0)) from
    funext fun u => (compare s pm n t x k v w r u hu auth).symm]

def drawPair (z : Option (Retained G pm)) := do
  let a ← word
  let u ← draw Core
  pure (add s pm g n t z a u)

theorem localLaw (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) (ok : eligible s pm g x) :
    (do let v ← draw PsReply.Coins; let w ← words; pure (predicted s pm g n t x v w)) =ᵈ
      (frontLaw (kept s pm x) >>= drawPair s pm g n t) :=
  separate _ _ _ (ignores s pm x) (localDraw s pm g n t x cyc ok)
end

end CredProofs.Security.Concrete.PsRebuild
