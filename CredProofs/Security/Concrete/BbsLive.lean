import CredProofs.Security.Concrete.Records
import CredProofs.Security.Concrete.Supplier

/-! §VII.B and App. D.E. Ordinary issuance under each supported key, separate from the private auxiliary signature. -/
namespace CredProofs.Security.Concrete.BbsLive
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.Records
noncomputable section

variable {G H D : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  [AddCommGroup H] [Module Fr H]
  (h : H) (pair : G → H → D) (P Q : G) (Y : Fin 6 → G) (domain : H → Fr)

theorem signs (k : Frˣ) (m : Vector6)
    (num : Relations.messageBase P Q Y (domain (k.val • h)) m ≠ 0) :
    ∃ sig, 0 < probability ((bbs h pair P Q Y domain).sign k m) (· = some sig) := by
  let run := (bbs h pair P Q Y domain).sign k m
  have refused : probability run (· = none) = 2 / Fintype.card Fr :=
    Issuer.Refusal.bbs (draw Fr) _ _ _ (atoms Fr) k.ne_zero num
  have lt : 2 / (Fintype.card Fr : Cost) < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num [order,scalarOrder]) (.inl (ENNReal.natCast_ne_top _)),one_mul]
    exact_mod_cast (lt_trans (by decide : 2 < 3) field_order)
  have ex : ∃ w ∈ support run, w ≠ none := by
    by_contra! h
    exact (ne_of_lt lt) (refused.symm.trans ((prEvent_eq_one_iff _ _).mpr h))
  obtain ⟨w,hw,ne⟩ := ex
  obtain ⟨sig,rfl⟩ := Option.ne_none_iff_exists'.mp ne
  exact ⟨sig,(prEvent_pos_iff _ _).mpr ⟨_,hw,rfl⟩⟩

theorem fixed (hy : Y 0 ≠ 0) (k : Frˣ)
    (z : Fr) (scope base : G) (nz : scope ≠ 0) (hb : base ≠ 0) :
    let reg := bbs h pair P Q Y domain
    ∃ m sig, ready z scope base m ∧
      Relations.messageBase P Q Y (domain (reg.publish k)) m ≠ 0 ∧
      0 < probability (reg.sign k m) (· = some sig) := by
  obtain ⟨a,ok⟩ := records z scope base nz hb
  obtain ⟨d,num⟩ := numerator P Q Y (domain (k.val • h)) a hy
  obtain ⟨sig,live⟩ := signs h pair P Q Y domain k (record a d) num
  exact ⟨record a d,sig,ok d,num,live⟩

theorem sampled (hh : h ≠ 0) (hy : Y 0 ≠ 0) (k : Frˣ)
    (z : Fr) (scope base : G) (nz : scope ≠ 0) (hb : base ≠ 0) :
    let reg := bbs h pair P Q Y domain
    reg.fits .bbs ∧ reg.order = scalarOrder ∧
    0 < probability (draw Frˣ) (· = k) ∧ reg.publish k = k.val • h ∧
    domain (reg.publish k) = domain (k.val • h) ∧
    ∃ m sig, ready z scope base m ∧
      Relations.messageBase P Q Y (domain (reg.publish k)) m ≠ 0 ∧
      0 < probability (reg.sign k m) (· = some sig) := by
  obtain ⟨fit,card⟩ := bbs_fits h pair P Q Y domain hh hy
  exact ⟨fit,card,supported_key k,rfl,rfl,fixed h pair P Q Y domain hy k z scope base nz hb⟩

end

end CredProofs.Security.Concrete.BbsLive
