import CredProofs.Security.Concrete.RangeIssue

/-! App. E.C. Shared real prefix. The choice of holder affects neither issuance request. Keep the designated decision and both public markers once presentation begins. -/
namespace CredProofs.Security.Concrete.RangeChoice
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeWallet Concrete.RangeMarkers Concrete.RangeIssue Concrete.RangeCharge
open Lemmas.Probability.Expectation Lemmas.Probability.Events
variable [DecidableEq G] (k : Frˣ) (l r : Holder) (nonce : Law N) (t : Prior G N D d)
  (side : Bool) (b : Finset Word) (i : Nat)
local notation "pk" => k.val • s.U
local notation "go" => genuine s k l r t
local notation "test" => run s k l r nonce t
local notation "sim" => capped s t (pk) (disclose l.m) b i

theorem choice (good : Good s) (ok : matchPair s l r) :
    (test) ((go) false) =ᵈ (test) ((go) true) := by
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro a ha
  obtain ⟨hl,hr⟩ := supported s k l r a ha
  rcases a with ⟨_|x,_|y⟩
  · simp only [after]; exact EvalDistEq.rfl
  · simp only [after]; exact EvalDistEq.rfl
  · simp only [after]; exact EvalDistEq.rfl
  apply EvalDistEq.bind_right
  intro n
  exact ((RangeMarkers.same s k l.m l.v x n t r.m r.v y good ok.1.1 hl ok.2.1.1 hr ok.2.2).map some).map _

theorem fresh (good : Good s) (ok : matchPair s l r) :
    run s k l r nonce (fun _ => none) (genuine s k l r (fun _ => none) side) =ᵈ
      run s k l r nonce (fun _ => none) (RangeIssue.empty s (pk) (disclose l.m)) := by
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro a ha
  obtain ⟨hl,hr⟩ := supported s k l r a ha
  rcases a with ⟨_|x,_|y⟩
  · simp only [after]; exact EvalDistEq.rfl
  · simp only [after]; exact EvalDistEq.rfl
  · simp only [after]; exact EvalDistEq.rfl
  apply EvalDistEq.bind_right
  intro n
  cases side
  · exact ((exact_empty s k l.m l.v x n good ok.1.1 hl).map some).map _
  · rw [ok.2.2]
    exact ((exact_empty s k r.m r.v y n good ok.2.1.1 hr).map some).map _

theorem priced (good : Good s) (ok : matchPair s l r) (cov : RangeTicket.covered t b)
    (a : Replies G) (ha : possible (responses s k l r) a) :
    Charge (after s k l r nonce t ((go) side) a) (after s k l r nonce t (sim) a)
      timeout (fee (both a) * RangeRetry.payment b i) := by
  by_cases pair : both a
  · rw [fee_true pair,one_mul]
    obtain ⟨hl,hr⟩ := supported s k l r a ha
    obtain ⟨x,y,h⟩ : ∃ x y, a = (some x,some y) := by
      rcases a with ⟨_|x,_|y⟩ <;> simp [both] at pair ⊢
    subst a
    apply RangeCharge.fixed
    intro n _
    have law : (sim) x y n =ᵈ (do
        let stop ← RangeRetry.expire b i
        if stop then pure none else some <$> RangeIssue.take s k l r t side x y n) := by
      cases side
      · exact exposure s k l.m l.v x n t b i good ok.1.1 hl cov
      · rw [ok.2.2]
        exact exposure s k r.m r.v y n t b i good ok.2.1.1 hr cov
    apply RangeCharge.through _ _ _ _ _ _ (RangeCharge.attempt _ _ b i law)
    intro z
    cases z <;> simp [timeout,showAt,markers]
  · have no : a.1 = none ∨ a.2 = none := by
      rcases a with ⟨_|x,_|y⟩ <;> simp [both] at pair ⊢
    rw [fee_false pair,zero_mul,(refusal s k l r nonce t _ a no).1,
      (refusal s k l r nonce t _ a no).1]
    exact stopped _ _ (by simp [timeout,markers,showAt])

theorem one_key (good : Good s) (ok : matchPair s l r) (cov : RangeTicket.covered t b) :
    Charge ((test) ((go) side)) ((test) (sim)) timeout
      ((1 - (scalarOrder : Cost)⁻¹)^2 * RangeRetry.payment b i) := by
  have law := RangeCharge.bind _ _ _ _ _ (priced s k l r nonce t side b i good ok cov)
  rw [← both_rate s k l r ok,← charge]
  unfold mean at *
  simp only [← mul_assoc,ENNReal.tsum_mul_right] at law
  exact law
end

end CredProofs.Security.Concrete.RangeChoice
