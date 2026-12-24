import CredProofs.Security.Issuer.BbsRegistration
import CredProofs.Applied.PublicCase
import CredProofs.Security.Concrete.BbsScoring
import CredProofs.Security.Concrete.PriorCharge

/-! §VII.B. Registered BBS with a general draw of nonzero issuer keys and explicit one-show display premises. -/
namespace CredProofs.Applied.BbsDraw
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

abbrev State (H N D G : Type) := Cache H N D G (First G)
abbrev Show (H N D G : Type) := Outcome H N D G (Body G) (First G)
variable (real : H → Vector6 → G × Fr → N → State H N D G → Law (Show H N D G))
  (sim : H → G × G → Fr → G → N → State H N D G → Law (Show H N D G))
def data : PublicServiceData.Data (BbsPort.inputs s) Frˣ (G × G)
    (PublicScore.Report (G × Fr) BbsPort.Exception) where
  reg := BbsScoring.registration s
  admitRow := PublicService.allowed s.P s.Q s.Y s.domain
  toOut := id
  real := real
  simulation := sim
  count _ _ := PriorCharge.size

theorem provided (hy : s.Y 0 ≠ 0) :
    PublicBridge.provided (BbsPort.inputs s) (data s real sim) .bbs := by
  intro _ k
  have sup := Supplier.supplied s.bp (pairing s) s.P s.Q s.Y s.domain hy k
  refine ⟨sup.1,fun m hm => ?_,sup.2.2⟩
  refine ⟨rfl,rfl,?_⟩
  simp only [data,PublicService.allowed,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨(sup.2.1 m hm).2.2,(sup.1.1 m hm).2⟩

theorem registered [Fintype N] [Nonempty N] {S Z : Type} (keys : Law Frˣ) (b : Counts)
    (c : Controller (BbsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hy : s.Y 0 ≠ 0) (nd : ∀ a, s.e a s.bp = 0 → a = 0)
    (localDisplay : PublicMounted.Local (BbsPort.inputs s) (data s real sim) .bbs) :
    PublicCase.guarantee (BbsPort.inputs s) (data s real sim) keys .bbs b c := by
  obtain ⟨fit,card⟩ := bbs_fits s.bp (pairing s) s.P s.Q s.Y s.domain hb hy
  exact PublicCase.registered _ _ _ _ _ _
    (Security.Issuer.BbsRegistration.realized id fieldDraw s.bp (pairing s) s.P s.Q s.Y s.domain id id id id)
    (.inr rfl) fit card.symm
    (BbsRead.credential s) (BbsScoring.score s nd) (provided s real sim hy)
    (BbsScoring.issued s) localDisplay

end

end CredProofs.Applied.BbsDraw
