import CredProofs.Security.Concrete.RangeChoice

/-! App. E.C. Two requests at a sampled keyed issuer, then one show if both succeed. Keep the signer, both requests and replies, log, initial table, nonce, public front, release, final table, decision and markers. -/
namespace CredProofs.Security.Concrete.RangeExperiment
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeWallet Concrete.RangeIssue Concrete.RangeCharge

variable [DecidableEq G] (left right : G → Holder) (nonce : G → Law N)
  (prior : G → Prior G N D d) (book : G → Finset Word) (i : Nat)

def real (side : Bool) : Law (View G N D d) := do
  let k ← draw Frˣ
  let a := k.val • s.U
  run s k (left a) (right a) (nonce a) (prior a)
    (genuine s k (left a) (right a) (prior a) side)

def fresh : Law (View G N D d) := do
  let k ← draw Frˣ
  let a := k.val • s.U
  run s k (left a) (right a) (nonce a) (fun _ => none)
    (RangeIssue.empty s a (disclose (left a).m))

def publicRun : Law (View G N D d) := do
  let k ← draw Frˣ
  let a := k.val • s.U
  run s k (left a) (right a) (nonce a) (prior a)
    (capped s (prior a) a (disclose (left a).m) (book a) i)

variable (setup : Good s)
    (input : ∀ k : Frˣ, let a := k.val • s.U
      matchPair s (left a) (right a))
include setup input

theorem same_choice :
    real s left right nonce prior false =ᵈ real s left right nonce prior true := by
  apply EvalDistEq.bind_right
  intro k
  exact RangeChoice.choice s k _ _ _ _ setup (input k)

theorem simulate_empty (side : Bool) :
    real s left right nonce (fun _ _ => none) side =ᵈ fresh s left right nonce := by
  apply EvalDistEq.bind_right
  intro k
  exact RangeChoice.fresh s k _ _ _ side setup (input k)

theorem markers_exact (side : Bool)
    (cover : ∀ k : Frˣ, let a := k.val • s.U
      RangeTicket.covered (prior a) (book a)) :
    let p := real s left right nonce prior side
    let q := publicRun s left right nonce prior book i
    let price := mean (draw Frˣ) fun k =>
      (1 - (scalarOrder : Cost)⁻¹)^2 *
        (1 - ((((book (k.val • s.U)).card : Cost)+1)^3)⁻¹)^i
    probability p timeout = 0 ∧ probability q timeout = price ∧ distance p q = price := by
  intro p q price
  have law : Charge p q timeout price := by
    apply RangeCharge.bind
    intro k _
    exact RangeChoice.one_key s k _ _ _ _ side _ i setup (input k) (cover k)
  exact ⟨law.clear,law.hit,exact_tv law⟩
end

end CredProofs.Security.Concrete.RangeExperiment
