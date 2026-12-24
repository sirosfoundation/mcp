import CredProofs.Security.Concrete.AuxiliaryIssuer
import CredProofs.Security.Concrete.PartialSource
import CredProofs.Security.Concrete.PsRisk

/-! App. E.B. Compare the retained outputs by projecting two real BBS reports at one auxiliary registration. -/
namespace CredProofs.Security.Concrete.MatchedSource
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

open Concrete.SourceLaw Lemmas.Probability.Distance
variable [DecidableEq G] (y : Witness G)

omit [DecidableEq G] in
theorem public_match
    (ok : eligible s pm g x) (ok' : eligible s pm g y) :
    x.1 0 = y.1 0 ∧ hide pm (Pseudonym.nym s.z s.scope x.1) =
      hide pm (Pseudonym.nym s.z s.scope y.1) := by
  obtain ⟨k,rfl,_⟩ := ok
  obtain ⟨j,h,_⟩ := ok'
  exact Prod.mk.inj (congrArg Prod.snd h)

theorem common (b : BbsPort.Config G Fr G N (Fr × N × Fr × (Fin 2 → G))) (k : Frˣ)
    (pair : G × G) (same : b.toSetup = s.toSetup)
    (link : Visible.linked k.val pair)
    (nx : BbsPort.num b (k.val • b.bp) x.1 ≠ 0)
    (ny : BbsPort.num b (k.val • b.bp) y.1 ≠ 0)
    (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (ok : eligible s pm g x) (ok' : eligible s pm g y) :
    BbsMissing.issued b pm k x.1 n =ᵈ BbsMissing.issued b pm k y.1 n := by
  have hc : ∀ v : G, ∃ d : Fr, d • b.h = v := by rw [same]; exact cyc
  have left := privacy b pm k x.1 n pair link nx hc ok.choose_spec.2.1.2.1
  have right := privacy b pm k y.1 n pair link ny hc ok'.choose_spec.2.1.2.1
  obtain ⟨hd,hp⟩ := public_match s pm g x y ok ok'
  rw [← same] at hp
  unfold publicView BbsEmpty.sample at left right
  rw [hd,hp] at left
  exact left.trans right.symm

def compare (b : BbsPort.Config G Fr G N (Fr × N × Fr × (Fin 2 → G)))
    (k : Frˣ) (z : G × G) :=
  {PartialSource.experiment b pm k x.1 n z with simulated := BbsMissing.issued b pm k y.1 n}

include n in
theorem shared (hh : s.h ≠ 0) (cyc : ∀ v : G, ∃ d : Fr, d • s.h = v)
    (ok : eligible s pm g x) (ok' : eligible s pm g y) :
    ∃ src : Source (BbsEmpty.View G Fr N (Fr × N × Fr × (Fin 2 → G))) (Option (Retained G pm)),
      src.supports (frontLaw (PsRebuild.kept s pm y)) ∧ src.error + src.missing ≤ ((2 : Cost)^250)⁻¹ ∧
        src.retained = frontLaw (PsRebuild.kept s pm x) := by
  obtain ⟨b,k,z,same,link,_,_,_,nx,ny⟩ := AuxiliaryIssuer.existsBoth s.toSetup N hh x.1 y.1
  have h := common s pm g n x y b k z same link nx ny cyc ok ok'
  have hc : ∀ v : G, ∃ d : Fr, d • b.h = v := by rw [same]; exact cyc
  have hn : b.h ≠ 0 := by rw [same]; exact hh
  have ux : Owners.usable b.scope b.base b.z x.1 := by rw [same]; exact ok.choose_spec.2.1
  have uy : Owners.usable b.scope b.base b.z y.1 := by rw [same]; exact ok'.choose_spec.2.1
  have hx := PartialSource.supports b pm k x.1 n z link nx hn hc ux
  have hy := PartialSource.supports b pm k y.1 n z link ny hn hc uy
  refine ⟨compare pm n x y b k z,⟨?_,hx.2.1,hx.2.2.1,?_⟩,(zero_add _).le,?_⟩
  · exact (distance_congr h EvalDistEq.rfl).le.trans (distance_self _).le
  · unfold PsRebuild.kept
    rw [← same]
    exact hy.2.2.1
  · simp only [compare,PartialSource.experiment,PsRebuild.kept,same]
end

end CredProofs.Security.Concrete.MatchedSource
