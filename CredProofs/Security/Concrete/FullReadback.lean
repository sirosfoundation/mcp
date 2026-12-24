import CredProofs.Security.Concrete.FullJoin

/-! App. E.C. Retrieve precisely the prior or fresh answers at the addresses recomputed from each returned component. -/
namespace CredProofs.Security.Concrete.FullReadback
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m
variable (u : Last G N D)
open Concrete.FullFirst
local notation "run₃" => FullFirst.program s k m secret sig n t
local notation "see₃" => FullFirst.read s k m secret sig n t
local notation "part₃" => response s k m secret sig n

open Concrete.FullJoin
local notation "show₄" => display s k m secret sig n t u

theorem three (a : Stem G N D) (w : Triple) (t' : Cache G N D)
    (h : possible (Lookup.read (oracle G N D).equal true t (addr3 s a)) (w,t')) :
    snapshot s a t' = w := by
  let o := oracle G N D
  simp only [possible,Lookup.read,ite_true,mem_support_bind_iff,Prod.exists,
    mem_support_pure_iff,Prod.mk.injEq] at h
  obtain ⟨x,v,hx,y,z,hy,b,c,hb,rfl,rfl⟩ := h
  obtain ⟨_,x₀⟩ := Four.step o hx
  obtain ⟨ky,y₀⟩ := Four.step o hy
  obtain ⟨kb,b₀⟩ := Four.step o hb
  have x₁ := kb _ _ (ky _ _ x₀)
  have y₁ := kb _ _ y₀
  funext i
  fin_cases i
  · exact congrArg (fun q => q.getD 0) x₁
  · exact congrArg (fun q => q.getD 0) y₁
  · exact congrArg (fun q => q.getD 0) b₀

theorem stored (v : SharpReply.Tape) (f : Front3 G N D) (p : Stem G N D)
    (t' : Cache G N D) (ok : Owners.usable s.scope s.base s.z m)
    (seen : possible (see₃ v) (f,some p,t')) :
    SharpReply.gate s m secret v ∧ f = p.front ∧ p = part₃ v (snapshot s p t') := by
  dsimp only [FullFirst.read] at seen
  split at seen
  · rename_i pass
    simp only [possible,mem_support_bind_iff,Prod.exists,mem_support_pure_iff,
      Prod.mk.injEq,Option.some.injEq] at seen
    obtain ⟨w,z,hit,rfl,rfl,rfl⟩ := seen
    have e := three s t (part₃ v 0) w t' hit
    have h : snapshot s (part₃ v w) t' = w := by
      unfold snapshot at e ⊢
      rw [aligned s k m secret sig n v w 0 ok]
      exact e
    rw [h]
    exact ⟨pass,rfl,rfl⟩
  · simp [possible] at seen

variable (f : Header3 G N D) (y : G)
theorem last (b : FullLast.Mask) (r : PM) (u' : Last G N D)
    (valid : FullLast.valid s f y b)
    (seen : possible (FullLast.program s u f y b) (some r,u')) :
    ∃ a : FullLast.Mask, FullLast.allowed s a ∧
      r = FullLast.reply b a ((u' (addr4 s f y r)).getD 0) := by
  rw [possible,FullLast.program,mem_support_bind_iff] at seen
  obtain ⟨a,_,h⟩ := seen
  unfold FullLast.read at h
  split at h
  · rename_i yes
    simp only [mem_support_bind_iff,Prod.exists,mem_support_pure_iff,Prod.mk.injEq,
      Option.some.injEq] at h
    obtain ⟨w,z,read,rfl,rfl⟩ := h
    refine ⟨a,yes,?_⟩
    rw [FullLast.aligned s f y b a w valid,(Four.step (pmOracle G N D) read).2,Option.getD_some]
  · simp at h
end

end CredProofs.Security.Concrete.FullReadback
