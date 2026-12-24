import CredProofs.Applied.IssuedRecovery
import CredProofs.Security.Concrete.BudgetedSearch

/-! App. D.C. The four reduction terms use a shared finite budget and the same original draw. -/
namespace CredProofs.Applied.BudgetedDate
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security.Concrete.WideWords Security.Concrete.ReplayKit
open Model Schemes.Honest Security.Concrete.Scalars Security.Concrete.IssuePrefix
open Security.Concrete.SignedPrefix
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
  (cfg : SharpFrame.Config G N D)
  (ok : G → G × Registration.Vector6 → Bool) (u s : Nat)

section
variable (b : Plan (SharpFrame.Query G N D) G (G × Registration.Vector6) (G × Fr) S)
  (d : Slots.Client (SharpFrame.Query G N D) G S T N (KeyedDate.Input G N D) q)
local notation "f" => KeyedDate.install cfg
local notation "cl" => Collected.complete d (Slots.Protocol.key (KeyedDate.port cfg))
local notation "src" => SignedPrefix.keyedIssuer cfg (draw Frˣ)
local notation "gate" => policy false ok
local notation "pre" => first (guarded (src) (gate)) u s b
local notation "g" => issued (f) (cl) (pre)
local notation "e" => ReplayKit.read (f) (cl) (pre)
local notation "sh" => ReplayOrder.shuffle
local notation "pub" => PublicTrial.free (g)

def terms (t : Nat) : Cost :=
  ∑ i : Fin 4, probability (BudgetedSearch.stopped (pub) sh t)
    (fun z => ∃ a, z.2.1 = some a ∧ RangeCosts.event cfg d (pre) i (z.1,a))

theorem price (t : Nat) :
    let ran := fun z : (g).Trial => decide ((List.ofFn fun i => (z.2 i).2).sum ≤ t)
    let miss := probability ((g).trials sh) fun z =>
      (g).accepts z.1.1 z.1.2 ∧ ¬ (ran z ∧ (g).recovered (e) z)
    (∀ z, possible (BudgetedSearch.stopped (pub) sh t) z → z.2.2 ≤ t+1) ∧
    SignedEntries.limits (f) (src) (gate) u s b ∧ (g).unsupported ≤ miss ∧
    miss ≤ (u : Cost)/Fintype.card N +
      ((q+6 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
      terms cfg ok u s b d t + ((q+7 : Nat) : Cost)/((t+1 : Nat) : Cost) := by
  intro ran miss
  have h : terms cfg ok u s b d t = RangeCosts.terms cfg d (pre) (fun z => ran z) := by
    apply Finset.sum_congr rfl
    intro i _
    exact BudgetedSearch.capped_event (pub) sh t (RangeCosts.event cfg d (pre) i)
  rw [h]
  exact ⟨BudgetedSearch.cap _ _ _,IssuedRecovery.limited cfg ok u s b d t⟩
end
end

end CredProofs.Applied.BudgetedDate
