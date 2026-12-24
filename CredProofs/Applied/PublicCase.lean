import CredProofs.Applied.AppliedService
import CredProofs.Applied.RegisteredReplay
import CredProofs.Security.Concrete.PublicMounted

/-! §VII.B. Average over arbitrary key laws after checking the actual issuer, display, late signing, report and layout at fixed inputs. -/
namespace CredProofs.Applied.PublicCase
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security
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
open Concrete.PublicBridge

def guarantee : Prop :=
  let sh := ReplayOrder.shuffle
  (inst).freshUnsupported p b ≤ (r).unsupported ∧ (r).unsupported ≤ (r).miss (ext) sh ∧
  (r).miss (ext) sh ≤ p.total b scalarOrder (Fintype.card N)
    ((ell : Cost)/Fintype.card Word) ((inst).residual (ext) sh) ((inst).exposure p b scalarOrder) ∧
  (inst).exposure p b scalarOrder ≤ p.exposure b scalarOrder ∧ (inst).bounded p b ∧
  mean ((r).trials sh) (r).executions ≤ (p.executions b : Cost) ∧
  sameLaw (Prod.fst <$> (r).trials sh) (r).original

theorem registered (dec : a.reg.Decomposes) (profile : p = .ps ∨ p = .bbs) (fit : a.reg.fits p)
    (card : scalarOrder = a.reg.order) (auth : credential s) (h : score s a) (supplied : provided s a p)
    (signer : validSign s a) (display : PublicMounted.Local s a p) :
    guarantee s a keys p b c := by
  let sh := ReplayOrder.shuffle
  have pol := policy s a keys p b c profile fit signer
  have sup := supply s a keys p b c supplied
  have disp := PublicMounted.shows s a keys p b c profile display
  have wire := layout s a keys p b c profile
  have faith := @AppliedService.faithful _ _ (r) enum (inst) p b pol disp wire
  have count : (r).M = p.growth := by rcases profile with rfl|rfl <;> rfl
  have count' : (r).q + (r).M = b.post + p.extra := by rcases profile with rfl|rfl <;> rfl
  have res := PublicSlots.complete s c.client (pre) (draw N) sh auth
  obtain ⟨inc,sub,upper,exp,cap,runs,_,_⟩ :=
    @Proved.Prop.afterShows _ _ _ (r) inferInstance enum p b scalarOrder ell sh (ext) (inst)
      dec prime.pos card pol sup disp count count' wire faith ReplayOrder.law res
      (survives s a keys p b c profile h) (PublicGame.identity s a keys p b c)
  exact ⟨inc,sub,upper,exp,cap,runs,Theory.Oracle.Original.marginal (r) sh⟩
end

end CredProofs.Applied.PublicCase
