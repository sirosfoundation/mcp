import CredProofs.Results.EntryCost
import CredProofs.Security.Concrete.SignedPrefix

/-! App. D.C–D. Count all funded calls, preserve the successful log and retain the sampled pre-nonce interaction. The state passed to the final client is its own output. -/
namespace CredProofs.Results.SignedEntries
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security.Concrete.WideWords Security.Concrete.ReplayKit
open Model Schemes.Honest Security.Concrete.Scalars Security.Concrete.IssuePrefix
open Security.Concrete.SignedPrefix
noncomputable section
variable {A I R S T N P E K C : Type} {q m : Nat}
  [enum : Fintype N] [Nonempty N] (f : Ready A I R N P E m)
  (src : Source K I R C) (ok : I → R → Bool)
  (u s : Nat) (b : Plan A I R C S)
local notation "service" => guarded src ok

def limits : Prop := ∀ k z, possible (process (service) k u s b) z →
  z.2.calls ≤ s ∧ z.2.reads ≤ u ∧ z.2.rows.length ≤ z.2.calls ∧
  ∀ r ∈ z.2.rows, ok (src.publish k) r = true ∧ f.port.issued (src.publish k) r

def rule : Ready A I R N P E m where
  port := {f.port with issued := fun i r => ok i r = true ∧ f.port.issued i r}
  owner := f.owner
  index := f.index
  aligned := f.aligned
  issuer := f.issuer
  localTest := f.localTest
  result := f.result

omit [Fintype N] [Nonempty N] in
theorem paid (valid : honest f src) :
    limits f src ok u s b ∧ ReplayKit.prior f (first (service) u s b) u := by
  have certified : honest (rule f ok) (service) := by
    intro k r c seen
    obtain ⟨yes,hs⟩ := accept src ok k r c seen
    exact ⟨yes,valid k r c hs⟩
  refine ⟨?_,?_⟩
  · intro k z seen
    obtain ⟨rd,sg,len,_,all⟩ :=
      run (rule f ok) (service) k u s certified _ _ _ (init _ _ _ _ _) z seen
    exact ⟨sg,rd,len,all⟩
  · intro z hz
    obtain ⟨size,all⟩ := IssuePrefix.prior (rule f ok) (service) u s b certified z hz
    exact ⟨size, fun r hr => (all r hr).2⟩

def publicBound (d : Slots.Client A I S T N (AnswerPacket.Packet P m) q) :=
  limits f src ok u s b ∧
  EntryCost.guarantee (AnswerPacket.declared f) d (first (service) u s b) u m

theorem publicCase (d : Slots.Client A I S T N (AnswerPacket.Packet P m) q)
    (pm : Bool) (count : m = 2 + pm.toNat) (valid : honest f src) :
    publicBound f src ok u s b d := by
  obtain ⟨cap,prior⟩ := paid f src ok u s b valid
  exact ⟨cap,EntryCost.publicCase _ _ _ pm u count prior⟩

def keyedBound (d : Slots.Client A I S T N P q) :=
  limits f src ok u s b ∧ EntryCost.guarantee f
    (Collected.complete d f.port.key) (first (service) u s b) u 1

theorem keyedCase (d : Slots.Client A I S T N P q)
    (pm : Bool) (count : m = 3 + pm.toNat) (valid : honest f src) :
    keyedBound f src ok u s b d := by
  obtain ⟨cap,prior⟩ := paid f src ok u s b valid
  exact ⟨cap,EntryCost.privateCase _ _ _ pm u count prior⟩

end

end CredProofs.Results.SignedEntries
