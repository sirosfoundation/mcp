import CredProofs.Security.Concrete.HolderService

/-! §VII.C and App. D.E. A positive first reservation under each supported issuer key, with the exact point and vector recorded together. -/
namespace CredProofs.Security.Concrete.SharpLive
open OracleComp ENNReal Schemes Primitives

open Model Concrete.Scalars Concrete.Registration Concrete.Owners
noncomputable section
variable {A W N T : Type} {G : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  (o : Oracle A W) (U H B : G) (Y : Fin 6 → G) (g b : G)
  (z : Fr) (scope base : G) (k : Frˣ)
  (showAt : (G × Vector6) → Fr → (G × Fr) → N → Table A W → Law (T × Table A W))

open Concrete.HolderService
theorem sampled {D : Type} (context : G → D)
    (hu : U ≠ 0) (hh : H ≠ 0) (hb : b ≠ 0) (different : U ≠ H)
    (nz : scope ≠ 0) (baseNZ : base ≠ 0) :
    let reg := sharp U H B Y g b
    let s := live o U H B Y g b z scope base k showAt 1
    0 < probability (draw Frˣ) (· = k) ∧ reg.fits .keyed ∧ reg.order = scalarOrder ∧
    reg.publish k = k.val • U ∧ context (reg.publish k) = context (k.val • U) ∧
    U ≠ H ∧ (∀ q : G × Vector6, s.admitted q = true → seeds q.2) ∧
    ∃ (m : Vector6) (v : Frˣ) (sig : G × Fr) (j : s.Journal),
      let q := (v.val • H,m)
      m 1 = 1 ∧ m 2 ≠ m 1 ∧ usable scope base z m ∧
      0 < probability (s.enroll m) (· = (q,v.val)) ∧ s.admitted q = true ∧
      0 < probability (s.issue q) (· = some sig) ∧
      0 < probability (s.reserve none s.start ⟨0,Nat.zero_lt_succ 0⟩ m) (· = (.enrolled q true,j)) ∧
      j.cells ⟨0,Nat.zero_lt_succ 0⟩ = .live q v.val (some sig) ∧ j.calls = 1 ∧
      j.successes = [q] ∧ j.entitled = [] ∧ j.table = s.start.table := by
  let s := live o U H B Y g b z scope base k showAt 1
  obtain ⟨fit,_,card⟩ := sharp_fits U H B Y g b hu hh hb different
  obtain ⟨m,w,one,diff,_,hm,_⟩ := dated z scope base nz baseNZ
  obtain ⟨v,num,_⟩ := shared H B Y hh m w
  have drawn := enrolls H v m
  obtain ⟨ok,sig,positiveSig,hSig⟩ := supported o U H B Y g b z scope base k showAt 1 v m hh hm num
  obtain ⟨j,hj,hcell,_,no,yes,calls,table⟩ := First.enrolled s ⟨0,Nat.zero_lt_succ 0⟩
    m (v.val • H,m) v.val sig drawn ok hSig
  refine ⟨supported_key k,fit,card,rfl,rfl,different,fun q ha => ?_,m,v,sig,j,
    one,diff,hm,(prEvent_pos_iff _ _).mpr ⟨_,drawn,rfl⟩,ok,positiveSig,
    (prEvent_pos_iff _ _).mpr ⟨_,hj,rfl⟩,hcell,calls,yes,no,table⟩
  exact (admission q.2).mp (((allowed_iff B Y z scope base q).mp ha).2.2.1)

end

end CredProofs.Security.Concrete.SharpLive
