import CredProofs.Security.Concrete.RangePort
import CredProofs.Security.Concrete.FullRate

/-! App. D.A. Ordered openings and honest challenge independence for the two distinct disclosures and both independent credential replies. -/
namespace CredProofs.Security.Concrete.RangeWallet
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangePort

abbrev Tape (d : Nat) := (Frˣ × Frˣ) × Fr × Pair × Fr × Response × (Fin d → Fr) × Date.Responses Fr d
abbrev Front (G N D : Type) := Header G N D × Body G
abbrev Prior (G N D : Type) (d : Nat) := Cache (Query G N D d)
abbrev Report (G N D : Type) (d : Nat) :=
  Front G N D × Option (Packet G N D d × Words) × Prior G N D d

def front (p : Packet G N D d) : Front G N D := (p.header,p.body)
def enabled (f : Front G N D) := f.2.blinded ≠ 0 ∧ ∀ j, f.1.commitments j ≠ 0

def play (issuer : G) (m : Values) (v : Frˣ) (sig : G × Fr) (n : N)
    (t : Tape d) (w : Words) : Packet G N D d :=
  let (⟨i,j⟩,shift,ρ,u,r,l,mask) := t
  let z := numerator s (v.val • s.H) m
  let (a,b,y) := Randomization.points z sig i j
  ⟨header s issuer n (disclose m) (commits s m ρ),⟨a,b,y,(v.val+shift) • s.H⟩,
    ScalarMask.response u (v.val+shift) (decode (w 0)),
    ScalarMask.response r (sig.2,i.val,j.val⁻¹,shift,m,ρ) (decode (w 1)),
    Date.make s.g s.h s.lo s.hi (m 3).val (ρ 1) l mask (decode (w 2))⟩

def gate (m : Values) (v : Frˣ) (t : Tape d) :=
  (v.val+t.2.1) • s.H ≠ 0 ∧ ∀ j, commits s m t.2.2.1 j ≠ 0

structure Good : Prop where
  range : Valid s
  hu : s.U ≠ 0
  hh : s.H ≠ 0
  different : s.U ≠ s.H
  blind : s.h ≠ 0
  cyc : ∀ a : G, ∃ z : Fr, z • s.h = a
  gen : ∀ a : G, ∃ z : Fr, z • s.U = a

variable (k : Frˣ) (m : Values) (v : Frˣ) (sig : G × Fr) (n : N)
local notation "pk" => k.val • s.U
local notation "run" => play s (pk) m v sig n

theorem issued [DecidableEq G] (h : possible (issue s k.val (v.val • s.H,m)) (some sig)) :
    k.val + sig.2 ≠ 0 ∧ (k.val + sig.2) • sig.1 = numerator s (v.val • s.H) m ∧
      numerator s (v.val • s.H) m ≠ 0 := by
  simp only [possible,issue,mem_support_bind_iff] at h
  obtain ⟨e,_,h⟩ := h
  split at h
  · simp at h
  · rename_i ok
    simp only [mem_support_pure_iff,Option.some.injEq] at h
    subst sig
    have ne := not_or.mp ok
    exact ⟨ne.2,smul_inv_smul₀ ne.2 _,ne.1⟩

theorem date (t : Tape d) (w : Word) (range : Valid s) (ok : allowed s m) :
    let a := fun c : Fr => Date.make s.g s.h s.lo s.hi (m 3).val (t.2.2.1 1)
      t.2.2.2.2.2.1 t.2.2.2.2.2.2 c
    Date.accepts s.lo s.hi (commits s m t.2.2.1 1) s.g decode w (a (decode w)) ∧
      Date.first s.g s.h (a (decode w)) = Date.first s.g s.h (a 0) := by
  have h := Predicates.Interval.verify decode w _ _ _ s.g s.h (t.2.2.1 1)
    t.2.2.2.2.2.1 t.2.2.2.2.2.2 range.1 range.2.1 ok.1 ok.2 range.2.2.1 range.2.2.2
  rw [ZMod.natCast_zmod_val] at h
  exact h

theorem stable (t : Tape d) (w : Words) :
    first s ((run) t w) = representation s ((run) t w).body t.2.2.2.2.1 := by
  let r : Response := (sig.2,t.1.1.val,t.1.2.val⁻¹,t.2.1,m,t.2.2.1)
  have he : representation s ((run) t w).body r = target s ((run) t w).header ((run) t w).body := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [representation,LinearMap.coe_mk,AddHom.coe_mk,play,Randomization.points,r,
        target,neg_smul,sub_eq_add_neg,add_comm]
    simp only [representation,LinearMap.coe_mk,AddHom.coe_mk,play,Randomization.points,r,
      inv_smul_smul₀ t.1.2.ne_zero,numerator,target,add_smul]
    abel
  change representation s ((run) t w).body (t.2.2.2.2.1 + (decode (w 1) : Fr) • r) -
    (decode (w 1) : Fr) • target s ((run) t w).header ((run) t w).body = _
  rw [map_add,map_smul,he,add_sub_cancel_right]

theorem aligned (t : Tape d) (w y : Words) (range : Valid s) (ok : allowed s m) :
    address s ((run) t w) = address s ((run) t y) := by
  funext i
  fin_cases i
  · have f := Security.Honest.Points.first s.H (v.val+t.2.1) t.2.2.2.1
    exact congrArg (Query.holder ((run) t w).header ((run) t w).body)
      ((f (decode (w 0))).trans (f (decode (y 0))).symm)
  · exact congrArg (Query.validity ((run) t w).header ((run) t w).body)
      ((stable s k m v sig n t w).trans (stable s k m v sig n t y).symm)
  · let f := ((run) t w).header
    exact congrArg (fun x => Query.date (f.issuer,f.digest,f.nonce,s.lo,s.hi,f.commitments 1,x))
      ((date s m t (w 2) range ok).2.trans (date s m t (y 2) range ok).2.symm)

def checks (x : Fr) (n : N) (p : Packet G N D d) (w : Words) :=
  (port s).mandatory (x • s.U) n p ∧ p.body.b = x • p.body.a ∧
    ∀ i, (port s).check (x • s.U) p i (w i)

theorem correct [DecidableEq G] (t : Tape d) (w : Words)
    (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig)) (active : gate s m v t) :
    checks s k.val n ((run) t w) w := by
  obtain ⟨_,auth,nz⟩ := issued s k m v sig hs
  obtain ⟨_,ha,_,hd,hb⟩ := Security.Honest.Points.correct k _ sig t.1.1 t.1.2 nz auth
  refine ⟨⟨rfl,good.different,k.val,good.hu,smul_ne_zero k.ne_zero good.hu,rfl,hb⟩,hb,?_⟩
  intro i
  fin_cases i
  · exact ⟨active.1,rfl⟩
  · exact ⟨ha,hd,active.2,rfl⟩
  · exact (date s m t (w 2) good.range ok).1
end

end CredProofs.Security.Concrete.RangeWallet
