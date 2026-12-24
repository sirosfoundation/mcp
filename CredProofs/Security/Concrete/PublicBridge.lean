import CredProofs.Security.Concrete.PublicGame
import CredProofs.Security.Concrete.FixedPhase
import CredProofs.Security.Concrete.TagLayout

/-! §VII.B. The credential-specific facts here are a signing law, a public score translation and the auxiliary input guarantee at fixed key. -/
namespace CredProofs.Security.Concrete.PublicBridge
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicScore

open Concrete.PublicSlots
variable {Key Aux Out S T : Type}
open Concrete.PublicServiceData
variable [enum : Fintype N] [Nonempty N] (a : PublicServiceData.Data s Key Aux Out)
  (keys : Law Key) (p : Profile) (b : Counts) (c : Controller s S T b.post)

open Concrete.PublicGame Concrete.WideWords
local notation "inst" => installation s a keys p b c
local notation "pre" => earlier s a keys p b c
local notation "r" => built s b c (pre)
local notation "ext" => PublicGame.read s b c (pre)

def validSign : Prop := ∀ k m sig, possible (a.reg.sign k m) (some sig) →
  (protocol s).issued (a.reg.publish k) m

def score : Prop := ∀ k log out, won s (a.reg.publish k) log out →
  a.reg.win k log (a.toOut out)

def provided : Prop := p = .bbs → ∀ k,
  a.reg.supplied k scalarOrder (fun m => id (id m) = m ∧ a.admitRow (a.reg.publish k) m = true)

theorem policy (profile : p = .ps ∨ p = .bbs) (fit : a.reg.fits p)
    (sound : validSign s a) : (inst).policy p b := by
  refine ⟨fit,PublicGame.prior s a keys p b c,?_,?_,?_⟩
  · intro k q stop
    unfold Installation.issue
    rw [stop]
    rfl
  · intro absurd
    rcases profile with rfl|rfl <;> cases absurd
  · intro k _ q ok sig issued
    unfold Installation.issue at issued
    rw [ite_eq_left ok] at issued
    exact sound k q sig issued

theorem layout (profile : p = .ps ∨ p = .bbs) :
    @Installation.wiring _ _ _ (r) inferInstance enum (inst) p b ell := by
  intro base
  have eq : p.anticipated = 3 := by rcases profile with rfl|rfl <;> rfl
  rw [eq]
  exact TagLayout.layout (protocol s) c.client (pre) (draw N) (oracle K N D G F)
    (p.cells b) 3 (by decide) (atoms N) rfl base owner index (tags s)

theorem survives (profile : p = .ps ∨ p = .bbs) (h : score s a) :
    (inst).survives p b (ext) ReplayOrder.shuffle := by
  refine ⟨?_,?_⟩
  · intro absurd
    rcases profile with rfl|rfl <;> cases absurd
  · intro k _ z _ phase t ht report
    have same := FixedPhase.retained (r) phase ReplayOrder.shuffle t ht
    obtain ⟨ev,emitted,ok⟩ := report
    change won s t.1.1.1.issuer t.1.1.1.entitled (output ev) at ok
    rw [same] at ok
    refine ⟨a.toOut (output ev),?_,h k phase.entitled (output ev) ok⟩
    exact congrArg (Option.map (fun v => a.toOut (output v))) emitted

theorem supply (h : provided s a p) : (inst).supply p scalarOrder :=
  fun eq k _ => h eq k
end

end CredProofs.Security.Concrete.PublicBridge
