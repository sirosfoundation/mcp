import CredProofs.Applied.AppliedReplay
import CredProofs.Security.Concrete.ReplayKit

/-! App. D.C–D. Apply the registered recovery theorem at the actual charge for answer collection. The two event probabilities refer to this reader on this trial. -/
namespace CredProofs.Applied.EntryCost
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security.Concrete.WideWords Security.Concrete.ReplayKit
open Model Schemes.Honest Security.Concrete.Scalars
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat}
  [enum : Fintype N] [Nonempty N] (f : Ready A I R N P E m)
  (d : Slots.Client A I S T N P q) (pre : Law (Phase A Word I S R))
local notation "g" => issued f d pre
local notation "e" => read f d pre
local notation "ord" => ReplayOrder.shuffle

def guarantee (limit jumps : Nat) : Prop :=
  sameLaw (Prod.fst <$> (g).trials ord) (g).original ∧
  sameLaw (Prod.fst <$> Readers.experiment (g) (e) ord) (g).original ∧
  (g).unsupported ≤ (g).miss (e) ord ∧
  (g).miss (e) ord ≤ ((limit * jumps : Nat) : Cost) / Fintype.card N +
    ((q+m : Nat) : Cost) * ((ell : Cost)/Fintype.card Word) +
    probability ((g).trials ord) (e).issuerEvent +
    probability ((g).trials ord) (e).localEvent ∧
  mean ((g).trials ord) (g).executions ≤ ((q+m+1 : Nat) : Cost)

theorem bound (keyed pm : Bool) (u q₂ : Nat) (count : m = 2 + keyed.toNat + pm.toNat)
    (queries : q = q₂ + keyed.toNat * m) (base : ReplayKit.prior f pre u) :
    guarantee f d pre u (if keyed then 1 else m) := by
  have pos : 1 ≤ if keyed then 1 else m := by split <;> omega
  have lay := layout f d pre u _ pos base
  have faith := @AppliedReplay.faithful _ _ _ (g) inferInstance enum _ lay
  obtain ⟨eq,eq',_,sub,loss,effort⟩ :=
    @Recovery.entries _ _ _ (g) inferInstance enum keyed pm u q₂ ell ord (e)
      count queries lay faith ReplayOrder.law (resolves f d pre ord)
  have size : q₂ + (1 + keyed.toNat) * (g).M = q + m := by
    change q₂ + (1 + keyed.toNat) * m = q + m
    rw [queries]; ring
  rw [size] at loss effort
  refine ⟨eq,eq',sub,loss,effort.trans_eq ?_⟩
  rw [Nat.cast_add (q+m) 1,Nat.cast_one,add_comm]

theorem publicCase (pm : Bool) (u : Nat) (count : m = 2 + pm.toNat)
    (base : ReplayKit.prior f pre u) : guarantee f d pre u m :=
  bound f d pre false pm u q count (by simp) base

theorem privateCase (pm : Bool) (u : Nat) (count : m = 3 + pm.toNat)
    (base : ReplayKit.prior f pre u) :
    guarantee f (Collected.complete d f.port.key) pre u 1 :=
  bound f _ pre true pm u q count (by simp) base

end

end CredProofs.Applied.EntryCost
