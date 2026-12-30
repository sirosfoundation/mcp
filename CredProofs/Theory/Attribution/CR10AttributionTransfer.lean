import CredProofs.Theory.Requests.CR10Review
import CredProofs.Theory.Attribution.CR10LogCheck

/-! §IV.E. The old reader is admitted on the actual projected wallet.
In T7 the last cost bounds logged miss. Here U bounds unsupported acceptance
and K bounds marginal opening miss. Their sum supplies T7's last cost. -/
namespace CredProofs.LogReview
open Model Model.Installation Primitives

/-- Convert support and opening bounds to the logged bound consumed by S11.
    Full-vector uniqueness is required of the old projected wallet. -/
theorem loggedViaUniqueVector {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (d : Addition f)
    (g : Early s) (T : Type) (cap : Nat) (w : (d.issued g).Wallet T cap)
    (oldPermit : g.Extract (d.system.Parameter × T) → Prop)
    (permit : (d.issued g).Extract T → Prop) (E : g.Extract (d.system.Parameter × T))
    (z : d.star.Rules) (binding : c.Client → Prop) (U K e B : Cost)
    (pub : g.publicVectors) (allowed : oldPermit E)
    (unique : UniqueVector g (d.projectWallet g w))
    (support : g.unsupported (d.projectWallet g w) ≤ U)
    (opening : (s.openedTrial g.key).miss (g.marginal (d.projectWallet g w))
      (g.writer (d.projectWallet g w)) E ≤ K)
    (closed : ∀ l, oldPermit l → d.issueClosed g w l z binding permit)
    (localBound : d.star.Knowledge z e) (bind : c.Binding binding B) :
    ∃ R, permit R ∧ (d.issued g).unsupported w ≤ (d.issued g).miss w R ∧
      (d.issued g).miss w R ≤ U + K + e + B := by
  have prior := (logged_bounds g (d.projectWallet g w) E pub unique).2.trans
    (add_le_add support opening)
  exact CR10Review.loggedWithPriorBound d g T cap w oldPermit permit E z binding
    e B (U + K) pub allowed prior closed localBound bind

end CredProofs.LogReview
