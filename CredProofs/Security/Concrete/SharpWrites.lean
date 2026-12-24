import CredProofs.Security.Concrete.SharpPrior
import CredProofs.Security.Concrete.Footprint

/-! §VII.C. The public audit reads on a valid release contribute no new cells. For finiteness alone we make no assumption on credentials or controller histories. -/
namespace CredProofs.Security.Concrete.SharpWrites
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.SharpTrace Concrete.SharpTape Concrete.SharpSample
variable [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
  (n : N) (t : Cache G N D)

open Concrete.Footprint
omit [DecidableEq G] in
theorem display (q : G × Vector6) (issuer : G) (ht : Oracle.consistent t)
    {z : SharpDisplay.Visible G N D}
    (seen : possible (SharpDisplay.display s issuer q secret sig n t) z) :
    adds t z.2 4 := by
  rw [possible,SharpDisplay.display,mem_support_bind_iff] at seen
  obtain ⟨v,_,seen⟩ := seen
  unfold SharpDisplay.run at seen
  dsimp only at seen
  split at seen
  · split at seen
    · erw [mem_support_bind_iff] at seen
      obtain ⟨⟨w,u⟩,h,r⟩ := seen
      rw [eq_of_mem_support_pure _ r]
      exact four _ _ ht h
    · erw [mem_support_bind_iff] at seen
      obtain ⟨u,h,r⟩ := seen
      rw [eq_of_mem_support_pure _ r]
      exact three _ _ ht h
  · rw [eq_of_mem_support_pure _ seen]
    exact empty _ _ ht

omit [DecidableEq G] in
theorem finite (q : G × Vector6) (ht : Oracle.consistent t)
    {z : View G N D} (seen : possible (live s k q secret sig n t) z) : Oracle.consistent z.2 := by
  rw [possible,live,mem_support_bind_iff] at seen
  obtain ⟨⟨p,u⟩,seen,result⟩ := seen
  have hu : Oracle.consistent u := (display s secret sig n t q _ ht seen).1.1
  cases p with
  | none => rw [eq_of_mem_support_pure _ result]; exact hu
  | some p =>
    simp only [finish,verify,bind_assoc,pure_bind,mem_support_bind_iff,Prod.exists,
      mem_support_pure_iff] at result
    obtain ⟨w,y,one,w',r,two,rfl⟩ := result
    exact (four _ _ (four _ _ hu one).1.1 two).1.1

theorem growth (h : Ready s k m secret sig) (ht : Oracle.consistent t)
    {z : View G N D}
    (seen : possible (live s k (secret • s.H,m) secret sig n t) z) :
    adds t z.2 4 := by
  rw [possible,live,mem_support_bind_iff] at seen
  obtain ⟨⟨p,u⟩,seen,result⟩ := seen
  have bound : adds t u 4 := display s secret sig n t _ _ ht seen
  cases p with
  | none => rw [eq_of_mem_support_pure _ result]; exact bound
  | some p =>
    obtain ⟨_,w,yes,hit⟩ := SharpDisplay.release s k m secret sig n t u p h.ok h.base h.diff
      h.nz h.signed seen
    rw [reads s _ n p u _ yes hit] at result
    rw [eq_of_mem_support_pure _ result]
    exact bound
end

end CredProofs.Security.Concrete.SharpWrites
