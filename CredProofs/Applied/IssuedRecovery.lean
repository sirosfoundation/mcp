import CredProofs.Applied.RangeCosts
import CredProofs.Applied.SignedSeparate

/-! App. D.C–D. Sampled DATE-only and fixed-issuer two-predicate keyed bounds. The latter charges one joint event on the report. The former also has a stopped observation. -/
namespace CredProofs.Applied.IssuedRecovery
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

theorem range :
    SignedEntries.limits (f) (src) (gate) u s b ∧
    sameLaw (Prod.fst <$> (g).trials sh) (g).original ∧
    (g).unsupported ≤ (g).miss (e) sh ∧
    (g).miss (e) sh ≤ (u : Cost)/Fintype.card N +
      ((q+6 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
      RangeCosts.terms cfg d (pre) (fun _ => True) ∧
    mean ((pub).trials sh) (pub).executions ≤ ((q+7 : Nat) : Cost) := by
  obtain ⟨cap,prior⟩ := SignedEntries.paid (f) (src) (gate) u s b (keyedValid cfg _)
  exact ⟨cap,(SignedDate.keyed cfg ok u s b d).2.1,RangeCosts.four cfg d (pre) u prior⟩

theorem limited (t : Nat) :
    let ran := fun z : (g).Trial => decide ((List.ofFn fun i => (z.2 i).2).sum ≤ t)
    let miss := probability ((g).trials sh) fun z =>
      (g).accepts z.1.1 z.1.2 ∧ ¬ (ran z ∧ (g).recovered (e) z)
    SignedEntries.limits (f) (src) (gate) u s b ∧ (g).unsupported ≤ miss ∧
    miss ≤ (u : Cost)/Fintype.card N +
      ((q+6 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
      RangeCosts.terms cfg d (pre) (fun z => ran z) + ((q+7 : Nat) : Cost)/((t+1 : Nat) : Cost) := by
  obtain ⟨cap,prior⟩ := SignedEntries.paid (f) (src) (gate) u s b (keyedValid cfg _)
  exact ⟨cap,RangeCosts.stopped cfg d (pre) u prior t⟩
end

section
variable (hash : SeparatePort.Hash G N G D) (key : Frˣ)
  (b : Plan (SeparateKeyed.Query G N D) G (G × Registration.Vector6) (G × Fr) S)
  (d : Slots.Client (SeparateKeyed.Query G N D) G S T N (SeparateKeyed.Input G N D) q)
local notation "f" => SeparateKeyed.install cfg hash
local notation "cl" => Collected.complete d (Slots.Protocol.key (SeparateKeyed.port cfg hash))
local notation "src" => SignedPrefix.keyedIssuer cfg (pure key)
local notation "gate" => policy true ok
local notation "pre" => first (guarded (src) (gate)) u s b
local notation "g" => issued (f) (cl) (pre)
local notation "e" => ReplayKit.read (f) (cl) (pre)
local notation "sh" => ReplayOrder.shuffle
local notation "pub" => PublicTrial.free (g)

theorem suite :
    SignedEntries.limits (f) (src) (gate) u s b ∧
    (∀ z, possible (pre) z → ∀ r ∈ z.entitled, seedsAt r.2) ∧
    sameLaw (Prod.fst <$> (g).trials sh) (g).original ∧
    (g).unsupported ≤ (g).miss (e) sh ∧
    (g).miss (e) sh ≤ (u : Cost)/Fintype.card N +
      ((q+8 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
      probability ((pub).trials sh) (e).issuerEvent ∧
    mean ((pub).trials sh) (pub).executions ≤ ((q+9 : Nat) : Cost) := by
  obtain ⟨cap,prior⟩ := SignedEntries.paid (f) (src) (gate) u s b (keyedValid cfg _)
  obtain ⟨_,eq,_,sub,bound,_⟩ := SignedSeparate.keyed cfg hash key ok u s b d
  refine ⟨cap,?_,eq,sub,?_,ReportCost.spent (f) (cl) (pre) u prior⟩
  · intro z hz
    simp only [first,possible,mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨j,_,r,paid,rfl⟩ := hz
    intro a ha
    exact seeds (fun i m => ok i (a.1,m)) _ _ ((cap j r paid).2.2.2 a ha).1
  · have zero : (e).localEvent = fun _ => False := by
      funext z
      exact propext ⟨fun ⟨_,_,h⟩ => h,False.elim⟩
    have le := ReportCost.price (f) (cl) (pre) (by decide) (fun _ => True)
    simp only [true_and] at le
    erw [zero,mul_one] at bound
    have empty : probability ((g).trials sh) (fun _ => False) = 0 := by simp [probability]
    erw [empty,add_zero] at bound
    exact bound.trans (add_le_add le_rfl le)
end
end

end CredProofs.Applied.IssuedRecovery
