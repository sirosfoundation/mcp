import CredProofs.Security.Issuer.PsRegistration
import CredProofs.Applied.PublicCase
import CredProofs.Security.Concrete.PsDisplay
import CredProofs.Security.Concrete.PsRead

/-! §VII.B. Registered PS with the real service, no issuer exception and only occupied addresses of the current issuer and nonce charged. -/
namespace CredProofs.Applied.PsApplication
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security
open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.PsPort
variable (s : Config G H T N D)

open Concrete.PublicServiceData Concrete.Triad Concrete.PsDisplay Model

def data : PublicServiceData.Data (PsPort.inputs s) PSKeys Unit (Vector6 × (G × G)) where
  reg := reg s
  admitRow _ := admits
  toOut := Sum.elim id Empty.elim
  real := live s
  simulation := sampler s
  count pk n t := PriorCharge.size (PublicPrior.relevant pk n t)

theorem score : PublicBridge.score (PsPort.inputs s) (data s) := by
  intro k log out h
  rcases out with ⟨m,sig⟩|x
  · have yes : Relations.psCheck (pairing s) s.bp (key s k) m sig ∧ m ∉ log := h
    refine ⟨0,?_⟩
    change Relations.psCheck (pairing s) s.bp (key s k) m sig ∧ m ∉ log.map id
    rw [List.map_id]
    exact yes
  · cases x

theorem display (hg : s.signBase ≠ 0) (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicMounted.Local (PsPort.inputs s) (data s) .ps := by
  refine ⟨PsDisplay.finite s,fun k m _ => Readiness.psReady _ _ _ k m,
    PublicPrior.sub,?_⟩
  intro k m ok _ sig paid n t ht
  obtain ⟨auth,eq⟩ := PsPort.issued s k m sig hg paid
  refine ⟨PsDisplay.growth s k m sig n t ok auth eq ht,?_⟩
  intro _ _ _
  exact PsDisplay.prior s k m sig n t ok auth eq hh cyc ht

variable [Fintype N] [Nonempty N] {S Z : Type}
theorem afterDraw (keys : Law PSKeys) (b : Counts)
    (c : Controller (PsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hg : s.signBase ≠ 0) (hh : s.h ≠ 0)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicCase.guarantee (PsPort.inputs s) (data s) keys .ps b c := by
  obtain ⟨fit,card⟩ := ps_fits s.signBase s.bp (pairing s) hg hb
  refine PublicCase.registered _ _ _ _ _ _
    (Security.Issuer.PsRegistration.realized id (draw Frˣ) s.signBase s.bp (pairing s) id id id)
    (.inl rfl) fit card.symm
    (PsRead.credential s) (score s) (fun h => nomatch h) ?_ (display s hg hh cyc)
  exact fun k m sig paid => ⟨sig,(PsPort.issued s k m sig hg paid).1⟩

theorem sampled (b : Counts) (c : Controller (PsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hg : s.signBase ≠ 0) (hh : s.h ≠ 0)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicCase.guarantee (PsPort.inputs s) (data s) IssuerKeys.psKeys .ps b c :=
  afterDraw s _ _ _ hb hg hh cyc
end

end CredProofs.Applied.PsApplication
