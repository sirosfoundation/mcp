import CredProofs.Applied.PsApplication
import CredProofs.Applied.BbsApplication
import CredProofs.Applied.KeyedApplication

/-! §VII.B–C, tab:three-cores. Each row fixes the issuer law, actual service, reader and reporter. Budgets include all funded attempts and all residual games are evaluated on their specified samples. -/
namespace CredProofs.Applied.RegisteredRows
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section
variable {G N D S Z : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
    [Fintype N] [Nonempty N]
section
variable {H T : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open PublicServiceData

omit [DecidableEq G] in
theorem ps (s : PsPort.Config G H T N D) (b : Counts)
    (c : Controller (PsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hg : s.signBase ≠ 0) (hh : s.h ≠ 0)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicCase.guarantee (PsPort.inputs s) (PsApplication.data s) IssuerKeys.psKeys .ps b c :=
  PsApplication.sampled s b c hb hg hh cyc

theorem bbs (s : BbsPort.Config G H T N D) (b : Counts)
    (c : Controller (BbsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hy : s.Y 0 ≠ 0) (nd : ∀ y, s.e y s.bp = 0 → y = 0)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicCase.guarantee (BbsPort.inputs s)
      (BbsDraw.data s (BbsDisplay.live s) (BbsDisplay.sampler s)) (draw Frˣ) .bbs b c :=
  BbsApplication.afterDraw s _ b c hb hy nd hh cyc
end

open SharpFrame SharpGame SharpMounted
variable (s : Config G N D) (b : Counts) (c : Controller s S Z b.post)

theorem keyed
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    let p : Profile := .keyed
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
      ((ell : Cost)/Fintype.card Word) x.split (x.exposure p b scalarOrder) :=
  KeyedApplication.attribution s .keyed b c (Or.inl rfl) hu hh hb diff gen cyc

theorem multiple
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    let p : Profile := .multiple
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
      ((ell : Cost)/Fintype.card Word) x.split (x.exposure p b scalarOrder) :=
  KeyedApplication.attribution s .multiple b c (Or.inr rfl) hu hh hb diff gen cyc
end

end CredProofs.Applied.RegisteredRows
