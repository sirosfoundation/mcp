import CredProofs.Security.Concrete.PsRisk

/-! App. E.B. A separate direct PS simulation via a joint change of variables on the two commitments and selected predicate tapes. -/
namespace CredProofs.Security.Concrete.PsFront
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

open Concrete.FamilyTape

def shiftBoth (m : Vector6) (d : Fr) (w : Words) (v : Opening × NativePair.Tape) :=
  (blind m d v.1,shift m v.1 d (decode (w 1)) (decode (w 2)) v.2)

theorem one (m : Vector6) (d : Fr) (w : Words) :
    Function.Injective (shiftBoth m d w) := by
  rintro ⟨ρ,i⟩ ⟨u,j⟩ h
  simp only [shiftBoth,Prod.mk.injEq,blind] at h
  have he := add_right_cancel h.1
  subst u
  rw [injective m ρ d _ _ h.2]

theorem retained (ok : eligible s pm g x) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    frontLaw (PsRebuild.kept s pm x) =ᵈ model s pm g n := by
  obtain ⟨k,rfl,good,_,_⟩ := ok
  obtain ⟨d,hd⟩ := cyc s.g
  apply EvalDistEq.bind_right
  intro w
  let f := dummy s.toSetup pm (hide pm (Pseudonym.nym s.z s.scope x.1))
  have h := (Uniform.permute _ (one x.1 d w)).bind_left
    (fun z => (pure (f z.1 z.2 w) : Law _))
  rw [bind_map_left] at h
  refine EvalDistEq.trans ?_ h
  apply EvalDistEq.bind_right
  intro z
  dsimp only [shiftBoth, f, Function.comp_apply]
  rw [← public_part]
  dsimp only [dummy]
  rw [aligned _ _ _ _ hd,packet s.toSetup _ _ _ _ _ _ hd good.2.1]
  exact EvalDistEq.rfl

open Concrete.PsJoint
def simulated := model s pm g n >>= kernel s pm g n t

theorem right (ok : eligible s pm g x) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    (fun z => z.2.1) <$> joint s pm g n t x =ᵈ simulated s pm g n t :=
  (PsJoint.right s pm g n t x cyc ok).trans ((retained s pm g n x ok cyc).bind_left _)
end

end CredProofs.Security.Concrete.PsFront
