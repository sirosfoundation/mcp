import CredProofs.Results.KeyedApplication
import CredProofs.Security.Concrete.Voucher

/-! §VII.C. The public reporter returns its candidate without the designated test. Only the challenger scores. A single law supplies all five risks and both caps. -/
namespace CredProofs.Results.PublicAttribution
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section

open SharpFrame SharpGame SharpMounted Voucher
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
    [enum : Fintype N] [Nonempty N] (s : Config G N D) (p : Profile)
    (b : Counts) (c : Controller s S T b.post)

theorem blank : Delivery.emptyCase (installation s p b c (sampler s)) := by
  intro k n y
  let d := Collected.complete c.client (address s)
  let a := earlier s p b c (sampler s)
  let peers := Slots.peers (SharpSlots.protocol s) d a (draw N) (oracle G N D) y
    (fun _ => (none,0))
  have miss : peers 0 = none := by
    change (do let _ ← y.2.2 (address s y.1 0)
               let _ ← (none : Option (built s b c a).Run)
               none : Option (Packet G N D)) = none
    simp
  have bad : ¬ ∀ i, (peers i).isSome := fun h => by simpa [miss] using h 0
  change Option.map (SharpAudit.output y.1) (Slots.assemble (SharpSlots.protocol s) y.1 peers) = none
  unfold Slots.assemble
  simp only [dite_eq_right bad,Option.map_none]

theorem reporter :
    let x := installation s p b c (sampler s)
    x.provider =ᵈ bill x <$> published x p b ReplayOrder.shuffle :=
  exact_law _ p b _ (blank s p b c) (SharpGame.identity s p b c (sampler s))

variable {A : Type} {o : Oracle A Word} {r : Replay A Word o}

def split (x : Installation r) (law : Law (Ticket x)) : Cost :=
  let risk := fun i => probability law (x.event i)
  risk 0 + (risk 1 + risk 2) + (risk 3 + risk 4)

theorem five (x : Installation r) (law : Law (Ticket x)) :
    probability law x.wins ≤ split x law := by
  have sub : probability law x.wins ≤ probability law (fun w =>
      (x.event 0 w ∨ x.event 1 w ∨ x.event 2 w) ∨ (x.event 3 w ∨ x.event 4 w)) :=
    Lemmas.Probability.Bind.prob_mono _ fun w _ h => by
      rw [Attribution.cases_five] at h
      tauto
  exact sub.trans ((prEvent_or_le _ _ _).trans (add_le_add
    ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _))) (prEvent_or_le _ _ _)))

theorem unfiltered (profile : p = .keyed ∨ p = .multiple)
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    let prior := earlier s p b c (sampler s)
    let game := built s b c prior
    let x := installation s p b c (sampler s)
    let e := SharpGame.read s b c prior
    let sh := ReplayOrder.shuffle
    let law := fees x p b sh
    let upper := p.total b scalarOrder (Fintype.card N) ((ell : Cost)/Fintype.card Word)
    x.freshUnsupported p b ≤ game.unsupported ∧ game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ upper (probability law x.wins) (x.exposure p b scalarOrder) ∧
    x.exposure p b scalarOrder ≤ p.exposure b scalarOrder ∧
    (∀ w, possible law w → w.calls ≤ p.signing b ∧ w.checks ≤ p.checks b) ∧
    mean (game.trials sh) game.executions ≤ (p.executions b : Cost) ∧
    (∀ w, x.wins w ↔ x.event 0 w ∨ x.event 1 w ∨ x.event 2 w ∨ x.event 3 w ∨ x.event 4 w) ∧
    probability law x.wins ≤ split x law ∧
    game.miss e sh ≤ upper (split x law) (x.exposure p b scalarOrder) := by
  intro prior game x e sh law upper
  obtain ⟨inc,sub,cost,exp,bd,runs,cases5,_,_⟩ :=
    KeyedApplication.attribution s p b c profile hu hh hb diff gen cyc
  have zero : probability (game.trials sh) e.localEvent = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    rintro z _ ⟨_,_,absurd⟩
    exact absurd
  have em := blank s p b c
  have program := SharpGame.identity s p b c (sampler s)
  have changeCost : x.residual e sh ≤ probability law x.wins := by
    rw [Installation.residual,zero,add_zero]
    exact Voucher.upper x p b sh em program x.registration.win
  have mono {a a' : Cost} (h : a ≤ a') : upper a (x.exposure p b scalarOrder) ≤
      upper a' (x.exposure p b scalarOrder) :=
    add_le_add (add_le_add (add_le_add le_rfl h) le_rfl) le_rfl
  have main := cost.trans (mono changeCost)
  exact ⟨inc,sub,main,exp,fees_bound x p b sh em program bd,runs,cases5,five x law,
    main.trans (mono (five x law))⟩
end

end CredProofs.Results.PublicAttribution
