import CredProofs.Security.Issuer.KeyedRegistration
import CredProofs.Applied.KeyedApplication
import CredProofs.Security.Concrete.IssuerLaw

/-! §VII.B–C. Every law of nonzero issuer keys, including a fixed point mass. The controller and the scoring rules remain fixed. -/
namespace CredProofs.Applied.KeyedLaw
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section

open SharpFrame SharpGame SharpMounted
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
    [enum : Fintype N] [Nonempty N] (s : Config G N D) (p : Profile)
    (b : Counts) (c : Controller s S T b.post)

theorem priorFree (u v : Law (Prior G N D S)) (t : (built s b c u).Trial) :
    (SharpGame.read s b c u).issuerEvent t → (SharpGame.read s b c v).issuerEvent t := by
  simp only [SharpGame.read,Slots.reader,Slots.compute]
  exact id

theorem keyLaw (keys : Law Frˣ) (profile : p = .keyed ∨ p = .multiple)
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    let old := installation s p b c (sampler s)
    let sh := ReplayOrder.shuffle
    let prior := IssuerLaw.first old keys p b
    let game := built s b c prior
    let x := IssuerLaw.installed old keys p b sh
    let e := SharpGame.read s b c prior
    x.freshUnsupported p b ≤ game.unsupported ∧ game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) (x.residual e sh) (x.exposure p b scalarOrder) ∧
    x.exposure p b scalarOrder ≤ p.exposure b scalarOrder ∧ x.bounded p b ∧
    mean (game.trials sh) game.executions ≤ (p.executions b : Cost) ∧
    (∀ w, x.wins w ↔ x.event 0 w ∨ x.event 1 w ∨ x.event 2 w ∨ x.event 3 w ∨ x.event 4 w) ∧
    x.residual e sh ≤ x.split ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) x.split (x.exposure p b scalarOrder) := by
  intro old sh prior game x e
  have supported : ∀ k, possible keys k → possible old.keys k := fun k _ => full k
  have pol := IssuerLaw.policy old keys p b sh supported
    (SharpBridge.policy s p b c (sampler s) profile hu hh hb diff)
  have sup : x.supply p scalarOrder := by
    intro same
    rcases profile with rfl|rfl <;> cases same
  have disp := IssuerLaw.shows old keys p b sh scalarOrder supported
    (SharpMounted.shows s p b c hu diff gen cyc profile hb)
  have wire : @Installation.wiring _ _ _ game inferInstance enum x p b ell := by
    intro pre
    have eq : p.anticipated = 1 := by rcases profile with rfl|rfl <;> rfl
    rw [eq]
    exact TagLayout.keyed s (Collected.complete c.client (address s)) prior (p.cells b) pre
  have faith := @AppliedService.faithful _ _ game enum x p b pol disp wire
  have count : game.M = p.growth := by rcases profile with rfl|rfl <;> rfl
  have count' : game.q + game.M = b.post + p.extra := by rcases profile with rfl|rfl <;> rfl
  have k : p.1 = true := by rcases profile with rfl|rfl <;> rfl
  have res := SharpSlots.complete s (Collected.complete c.client (address s)) prior (draw N) sh
  have raw := IssuerLaw.survives old keys p b sh supported
    (SharpGame.read s b c (earlier s p b c (sampler s))) (SharpBridge.survives s p b c (sampler s))
    (fun _ _ ⟨_,_,bad⟩ => bad)
  have survives : x.survives p b e sh := by
    refine ⟨fun _ _ _ ⟨_,_,absurd⟩ => absurd,?_⟩
    intro k hk z hz h t ht report
    have result := raw.2 k hk z hz t ht
    exact result (priorFree s b c prior (earlier s p b c (sampler s)) t report)
  obtain ⟨inc,sub,upper,exp,cap,runs,five,_⟩ :=
    @Proved.Prop.afterShows _ _ _ game inferInstance enum p b scalarOrder ell sh e x
      (Security.Issuer.KeyedRegistration.realized id Registration.fieldDraw s.U s.H s.B s.Y s.g s.h id id id)
      prime.pos
      (Registration.sharp_fits s.U s.H s.B s.Y s.g s.h hu hh hb diff).2.2.symm pol sup disp count count' wire faith ReplayOrder.law res
      survives (IssuerLaw.exact_report old keys p b sh)
  exact ⟨inc,sub,upper,exp,cap,runs,five k⟩
end

end CredProofs.Applied.KeyedLaw
