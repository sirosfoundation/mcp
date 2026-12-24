import CredProofs.Results.SignedEntries
import CredProofs.Security.Concrete.PublicTrial

/-! App. D.C–D. The public search has the same execution allowance even without the centre decision. A complete report requires an actual sibling for each slot. -/
namespace CredProofs.Results.ReportCost
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security.Concrete.WideWords Security.Concrete.ReplayKit
open Model Schemes.Honest Security.Concrete.Scalars Security.Concrete.IssuePrefix
open Security.Concrete.SignedPrefix
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat}
  [enum : Fintype N] [Nonempty N] (f : Ready A I R N P E m)
  (d : Slots.Client A I S T N P q) (pre : Law (Phase A Word I S R))
local notation "g" => issued f d pre
local notation "e" => read f d pre
local notation "ord" => ReplayOrder.shuffle
local notation "pub" => PublicTrial.free (g)

theorem blank (pos : 0 < m) (y : (g).Run) :
    Slots.compute f.port d pre (draw N) (oracle A) y (fun _ => (none,0)) = none := by
  let look := Slots.peers f.port d pre (draw N) (oracle A) y (fun _ => (none,0))
  let index : Fin m := ⟨0,pos⟩
  have miss : look index = none := by
    change (do let _ ← y.2.2 (f.port.key y.1 index)
               let _ ← (none : Option (g).Run)
               none : Option P) = none
    simp
  have bad : ¬ ∀ i, (look i).isSome := fun h => by simpa [miss] using h index
  change Slots.assemble f.port y.1 look = none
  exact dite_eq_right bad

theorem price (positive : 0 < m) (keep : (g).Trial → Prop) :
    probability ((g).trials ord) (fun z => keep z ∧ (e).issuerEvent z) ≤
      probability ((pub).trials ord) (fun z => keep z ∧ (e).issuerEvent z) := by
  apply PublicTrial.upper
  rintro x y ⟨_,r,hr,_⟩
  have none := blank f d pre positive y
  cases none.symm.trans hr

theorem spent (limit : Nat) (base : ReplayKit.prior f pre limit) :
    mean ((pub).trials ord) (pub).executions ≤ ((q+m+1 : Nat) : Cost) := by
  have lay : @Replay.layout _ _ _ (pub) inferInstance enum ⟨limit,1,1,ell⟩ :=
    layout f d pre limit 1 le_rfl base
  have law := @AppliedReplay.faithful _ _ _ (pub) inferInstance enum _ lay
  have pay := @Theory.Oracle.Partners.effort _ _ _ (pub) inferInstance enum _ ord lay law ReplayOrder.law
  rw [one_mul,add_comm,← Nat.cast_one,← Nat.cast_add] at pay
  exact pay

end

end CredProofs.Results.ReportCost
