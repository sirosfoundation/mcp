import CredProofs.Applied.BbsDraw
import CredProofs.Security.Concrete.BbsDisplay

/-! §VII.B. Registered BBS with actual service, replay and reporting at arbitrary nonzero issuer laws. -/
namespace CredProofs.Applied.BbsApplication
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security
open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.BbsPort
variable (s : Config G H T N D)
open Concrete.PublicServiceData Concrete.Triad Model
variable [DecidableEq G]

open Concrete.BbsDisplay Concrete.BbsReply
local notation "a" => BbsDraw.data s (live s) (sampler s)

theorem display (hh : s.h ≠ 0) (hy : s.Y 0 ≠ 0)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicMounted.Local (BbsPort.inputs s) (a) .bbs := by
  refine ⟨BbsDisplay.finite s,?_,fun _ _ => PriorCharge.bounded,?_⟩
  · intro k m pass
    change PublicService.allowed s.P s.Q s.Y s.domain (k.val • s.bp) m = true at pass
    simp only [PublicService.allowed,Bool.and_eq_true,decide_eq_true_eq] at pass
    exact Readiness.bbsReady s.bp (pairing s) s.P s.Q s.Y s.domain k m pass.2
  · intro k m ok pass sig paid n t ht
    change PublicService.allowed s.P s.Q s.Y s.domain (k.val • s.bp) m = true at pass
    simp only [PublicService.allowed,Bool.and_eq_true,decide_eq_true_eq] at pass
    have auth := Security.Honest.BBSPoints.issued (draw Fr) (num s (k.val • s.bp))
      k m sig paid
    refine ⟨growth s k m sig n t ok pass.2 auth ht,?_⟩
    intro old pair accepted
    have aux := Supplier.auxiliary s.bp (pairing s) s.P s.Q s.Y s.domain hy k
    rcases aux.2.2 _ accepted with no|⟨q,y,eq,_,_,link⟩
    · cases no
    · cases eq
      exact BbsDisplay.prior s k m sig n t pair link ok pass.2 auth hh cyc ht

theorem afterDraw [Fintype N] [Nonempty N] {S Z : Type} (keys : Law Frˣ) (b : Counts)
    (c : Controller (BbsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hy : s.Y 0 ≠ 0) (nd : ∀ y, s.e y s.bp = 0 → y = 0)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicCase.guarantee (BbsPort.inputs s) (a) keys .bbs b c :=
  BbsDraw.registered s _ _ keys b c hb hy nd (display s hh hy cyc)
end

end CredProofs.Applied.BbsApplication
