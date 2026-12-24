import CredProofs.Results.EntryCost
import CredProofs.Security.Concrete.RangePort

/-! App. D.A. On the original experiment charge acceptance and absence together, without conditioning on a log. The three collection queries precede the three verification queries. -/
namespace CredProofs.Results.RangeJoint
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open RangeFrame RangePort Schemes.Honest
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q d : Nat}
  (s : Config G N D d)
  (client : Slots.Client (Query G N D d) G S T N (Packet G N D d) q)
  (pre : Law (Phase (Query G N D d) Word G S (Row G))) (u : Nat)
local notation "c" => Collected.complete client (Slots.Protocol.key (port s))
local notation "r" => ReplayKit.issued (install s) (c) pre
local notation "e" => ReplayKit.read (install s) (c) pre
local notation "sh" => ReplayOrder.shuffle

def absent (log : List (Row G)) := ∀ l ∈ log, ¬ allowed s l.2

theorem joint (base : ReplayKit.prior (install s) pre u) :
    EntryCost.guarantee (install s) (c) pre u 1 ∧
    probability (r).original (fun z => (r).accepts z.1 z.2 ∧ absent s z.1.1.entitled) ≤
      (u : Cost)/Fintype.card N + ((q+6 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
        probability ((r).trials sh) (e).issuerEvent +
        probability ((r).trials sh) (e).localEvent := by
  have g := EntryCost.privateCase (install s) client pre false u rfl base
  refine ⟨g,?_⟩
  have upper := g.2.2.1.trans g.2.2.2.1
  rw [Nat.mul_one] at upper
  refine le_trans (prEvent_mono _ _ _ ?_) upper
  rintro z ⟨ok,none⟩
  refine ⟨ok,?_⟩
  rintro ⟨a,l,mem,h⟩
  exact none l mem (eligible s _ _ _ _ h)
end

end CredProofs.Results.RangeJoint
