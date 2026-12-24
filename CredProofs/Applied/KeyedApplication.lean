import CredProofs.Security.Issuer.KeyedRegistration
import CredProofs.Applied.AppliedService
import CredProofs.Security.Concrete.SharpBridge
import CredProofs.Security.Concrete.SharpMounted

/-! §VII.B–C. Exact one-slot and multiple-credential keyed instantiation of the bound, including all five provider scores. -/
namespace CredProofs.Applied.KeyedApplication
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section

open SharpFrame SharpGame SharpMounted
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
    [enum : Fintype N] [Nonempty N] (s : Config G N D) (p : Profile)
    (b : Counts) (c : Controller s S T b.post)

theorem attribution (profile : p = .keyed ∨ p = .multiple)
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    let prior := earlier s p b c (sampler s)
    let game := built s b c prior
    let x := installation s p b c (sampler s)
    let e := SharpGame.read s b c prior
    let sh := ReplayOrder.shuffle
    x.freshUnsupported p b ≤ game.unsupported ∧ game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) (x.residual e sh) (x.exposure p b scalarOrder) ∧
    x.exposure p b scalarOrder ≤ p.exposure b scalarOrder ∧ x.bounded p b ∧
    mean (game.trials sh) game.executions ≤ (p.executions b : Cost) ∧
    (∀ w, x.wins w ↔ x.event 0 w ∨ x.event 1 w ∨ x.event 2 w ∨ x.event 3 w ∨ x.event 4 w) ∧
    x.residual e sh ≤ x.split ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) x.split (x.exposure p b scalarOrder) := by
  intro prior game x e sh
  have pol := SharpBridge.policy s p b c (sampler s) profile hu hh hb diff
  have sup := SharpBridge.supply s p b c (sampler s) profile
  have disp := SharpMounted.shows s p b c hu diff gen cyc profile hb
  have wire := SharpBridge.layout s p b c (sampler s) profile
  have faith := @AppliedService.faithful _ _ game enum x p b pol disp wire
  have count : game.M = p.growth := by rcases profile with rfl|rfl <;> rfl
  have count' : game.q + game.M = b.post + p.extra := by rcases profile with rfl|rfl <;> rfl
  have k : p.1 = true := by rcases profile with rfl|rfl <;> rfl
  have res := SharpSlots.complete s (Collected.complete c.client (address s)) prior (draw N) sh
  obtain ⟨inc,sub,upper,exp,cap,runs,five,_⟩ :=
    @Proved.Prop.afterShows _ _ _ game inferInstance enum p b scalarOrder ell sh e x
      (Security.Issuer.KeyedRegistration.realized id Registration.fieldDraw s.U s.H s.B s.Y s.g s.h id id id)
      prime.pos
      (Registration.sharp_fits s.U s.H s.B s.Y s.g s.h hu hh hb diff).2.2.symm pol sup disp count count' wire faith ReplayOrder.law res
      (SharpBridge.survives s p b c (sampler s)) (SharpGame.identity s p b c (sampler s))
  exact ⟨inc,sub,upper,exp,cap,runs,five k⟩
end

end CredProofs.Applied.KeyedApplication
