import CredProofs.Applied.Held
import CredProofs.Security.Concrete.AuxiliaryIssuer
import CredProofs.Security.Concrete.PartialSource
import CredProofs.Security.Concrete.PsSession

/-! §VII.A, eq:tagged-reuse and eq:held-reuse. Only the auxiliary comparison sees a linked BBS pair. One PS signature is used across the entire observer schedule. -/
namespace CredProofs.Applied.TaggedReuse
open OracleComp ENNReal Schemes Primitives

open Security Security.Concrete Security.Concrete.Scalars Security.Concrete.Registration
open Schemes.Honest Model Concrete.PsBoard Concrete.PsSession
noncomputable section
variable {G H T N D J L E : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
  [AddCommGroup J] [Module Fr J] [AddCommGroup L] [Module Fr L]
  [DecidableEq G] (s : PsPort.Config G H T N D) (b : BbsPort.Config G J L N E)
  (pm : Bool) (k : Frˣ) (pair : G × G)
  (schedule : Schedule G H T N D)

def comparison (_ : PsBoard.Public G H) (x : Witness G) (n : N) :=
  PartialSource.experiment b pm k x.1 n pair

theorem support (g : PsBoard.Public G H) (x : Witness G) (n : N)
    (same : b.toSetup = s.toSetup)
    (link : Visible.linked k.val pair)
    (nz : BbsPort.num b (k.val • b.bp) x.1 ≠ 0)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ok : eligible s pm g x) :
    (comparison b pm k pair g x n).supports (model s pm g n) := by
  obtain ⟨sk,rfl,good,_,_⟩ := ok
  have ha : b.h = s.h := congrArg NativePair.Setup.h same
  have fit : Owners.usable b.scope b.base b.z x.1 := by
    rw [same]
    exact good
  have hb := PartialSource.supports b pm k x.1 n pair link nz (by rw [ha]; exact hh) (by rw [ha]; exact cyc) fit
  change (comparison b pm k pair (publish s pm (PsPort.key s sk) x.1) x n).supports
    (Kept.frontLaw (Kept.dummy b.toSetup pm
      (Kept.hide pm (Pseudonym.nym b.toSetup.z b.toSetup.scope x.1)))) at hb
  rw [same] at hb
  exact hb

local notation "h₀" => session s pm schedule
local notation "b₀" => transfer s pm schedule

theorem draw (g : PsBoard.Public G H) (x : Witness G) (n : N) (t : Board G H T N D)
    (same : b.toSetup = s.toSetup)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ok : eligible s pm g x) :
    (b₀).consistentDraw scalarOrder g x n t (comparison b pm k pair g x n).retained := by
  simp only [comparison,PartialSource.experiment,same]
  exact consistent s pm g n t x schedule ok hh cyc

theorem taggedWith (g : PsBoard.Public G H) (x : Witness G) (n : N) (t : Board G H T N D)
    (same : b.toSetup = s.toSetup) (link : Visible.linked k.val pair)
    (nz : BbsPort.num b (k.val • b.bp) x.1 ≠ 0)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ok : eligible s pm g x) (ht : Oracle.consistent t) :
    distance (PsWallet.actual s pm g n t x) ((b₀).simulation g n t) ≤
      heldFee scalarOrder (PsCharge.prior s pm g n t).card := by
  exact Applied.Held.call (h₀) (b₀) scalarOrder g x n t (comparison b pm k pair g x n)
    (by decide) (PsBoard.scope s pm) (PsCharge.cover s pm g n t ht)
    (support s b pm k pair g x n same link nz hh cyc ok)
    (zero_add _).le (draw s b pm k pair schedule g x n t same hh cyc ok)

theorem adaptiveWith (p : Law PSKeys) (m : Vector6)
    (same : b.toSetup = s.toSetup) (link : Visible.linked k.val pair)
    (nz : BbsPort.num b (k.val • b.bp) m ≠ 0)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (base : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m) :
    let issued := joint s pm p m
    distance ((h₀).real issued) ((h₀).simulated (b₀).simulation (Prod.fst <$> issued)) ≤
      Schemes.Held.exposure (h₀) issued scalarOrder (PsCharge.prior s pm) := by
  refine Applied.Held.held (h₀) (b₀) scalarOrder (joint s pm p m) (comparison b pm k pair)
    (by decide) ⟨PsBoard.scope s pm,?_,?_⟩
  · intro g x hx n t live
    have e := (supported s pm g x p m ok base hx).1
    exact PsCharge.cover s pm g n t (reached s pm g n t x schedule e live)
  · intro g x hx n t _
    obtain ⟨e,he,_⟩ := supported s pm g x p m ok base hx
    exact ⟨support s b pm k pair g x n same link (by rw [he]; exact nz) hh cyc e,
      (zero_add _).le,draw s b pm k pair schedule g x n t same hh cyc e⟩

omit [DecidableEq G] in
theorem tagged (g : PsBoard.Public G H) (x : Witness G) (n : N) (t : Board G H T N D)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ok : eligible s pm g x) (ht : Oracle.consistent t) :
    distance (PsWallet.actual s pm g n t x) ((b₀).simulation g n t) ≤
      heldFee scalarOrder (PsCharge.prior s pm g n t).card := by
  classical
  obtain ⟨aux,key,point,same,link,_,_,_,nz,_⟩ :=
    AuxiliaryIssuer.existsBoth s.toSetup N hh x.1 x.1
  exact taggedWith s aux pm key point schedule g x n t same link nz hh cyc ok ht

omit [DecidableEq G] in
theorem adaptive (p : Law PSKeys) (m : Vector6)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (base : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m) :
    let issued := joint s pm p m
    distance ((h₀).real issued) ((h₀).simulated (b₀).simulation (Prod.fst <$> issued)) ≤
      Schemes.Held.exposure (h₀) issued scalarOrder (PsCharge.prior s pm) := by
  classical
  obtain ⟨aux,key,point,same,link,_,_,_,nz,_⟩ :=
    AuxiliaryIssuer.existsBoth s.toSetup N hh m m
  exact adaptiveWith s aux pm key point schedule p m same link nz hh cyc base ok

end

end CredProofs.Applied.TaggedReuse
