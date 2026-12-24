import CredProofs.Security.Concrete.SharpSample

/-! §VII.C. The simulator never calls the keyed verifier. Every released packet on its support passes the actual private test, even when resubmitted at the same nonce. -/
namespace CredProofs.Security.Concrete.SharpCheck
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.SharpTrace Concrete.SharpTape Concrete.SharpSample
variable [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
  (n : N) (t : Cache G N D)

theorem shadow_check (v : SharpReply.Tape) (w : Words)
    (h : Ready s k m secret sig) (r : Packet G N D) (y : Words) (u : Cache G N D)
    (sent : record s t (SharpReply.play s (k.val • s.U) m secret sig n v (decode ∘ w)) w =
      (some (r,y),u)) :
    accepts s k.val n r y ∧ ∀ i, u (address s r i) = some (y i) := by
  obtain ⟨rfl,rfl,early,late,hit⟩ := returned _ _ _ _ _ _ _ sent
  refine ⟨SharpReply.valid s k m secret sig n v _ h.ok h.base h.diff h.nz h.signed early ?_,hit⟩
  exact (FamilyTape.gate s.toSetup m v.2.2.1 _ _ v.2.2.2.2.2).mp late

theorem passes (h : Ready s k m secret sig) (r : Packet G N D)
    (w : Words) (b : Option Bool) (u : Cache G N D)
    (seen : possible (notice s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n t)
      ((some (r,w),b),u)) :
    b = some true ∧ accepts s k.val n r w ∧
    (∀ i, u (address s r i) = some (w i)) ∧
    verify s k.val n r u = pure (true,u) := by
  rw [possible,← support_eq_of_evalDistEq (comparison s k m secret sig n t h),
    mem_support_bind_iff] at seen
  obtain ⟨v,_,seen⟩ := seen
  rw [shadow,mem_support_bind_iff] at seen
  obtain ⟨y,_,out⟩ := seen
  have eq := eq_of_mem_support_pure _ out
  let p := SharpReply.play s (k.val • s.U) m secret sig n v (decode ∘ y)
  have recEq : record s t p y = (some (r,w),u) :=
    congrArg (fun z : View G N D => (z.1.1,z.2)) eq.symm
  obtain ⟨yes,hit⟩ := shadow_check s k m secret sig n t v y h r w u recEq
  refine ⟨?_,yes,hit,again s k.val n r u ⟨w,yes,hit⟩⟩
  have eq' : b = (record s t p y).1.map (fun _ => true) :=
    congrArg (fun z : View G N D => z.1.2) eq
  rw [eq',recEq]
  rfl
end

end CredProofs.Security.Concrete.SharpCheck
