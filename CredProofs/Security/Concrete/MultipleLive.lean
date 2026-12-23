import CredProofs.Security.Concrete.HolderService
import CredProofs.Security.Concrete.TwoRows

/-! App. D.E. One nonzero holder draw before either message, then two admitted signed vectors with different dates. -/
namespace CredProofs.Security.Concrete.MultipleLive
open OracleComp ENNReal Schemes Primitives

open Model Concrete.Scalars Concrete.Registration Concrete.Owners
noncomputable section
variable {A W N T : Type} {G : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  (o : Oracle A W) (U H B : G) (Y : Fin 6 → G) (g b : G)
  (z : Fr) (scope base : G) (k : Frˣ)
  (showAt : (G × Vector6) → Fr → (G × Fr) → N → Table A W → Law (T × Table A W))
open Concrete.HolderService Schemes.Multiple
variable {Q : Type} (address : Q → Fin 4 → A)

def port (slots holders : Nat) : Port (live o U H B Y g b z scope base k showAt slots) Q where
  holders := holders
  Point := G
  fresh := (fun x : Frˣ => x.val) <$> draw Frˣ
  point := fun h : Fr => h • H
  bindRow := Prod.mk
  address := address

def real (s : Service o) : Access s := ⟨s.admitted,s.issue,s.display⟩

theorem sampled (budget : Counts) (judge : Q → (Fin 4 → W) → Bool)
    (hu : U ≠ 0) (hh : H ≠ 0) (hb : b ≠ 0) (different : U ≠ H)
    (nz : scope ≠ 0) (baseNZ : base ≠ 0) :
    let reg := sharp U H B Y g b
    let s := live o U H B Y g b z scope base k showAt 2
    let p := port o U H B Y g b z scope base k showAt address 2 1
    let run := step s p (real o s) budget judge none
    let u : Fin 1 := 0
    0 < probability (draw Frˣ) (· = k) ∧ reg.fits .multiple ∧ reg.order = scalarOrder ∧
    reg.publish k = k.val • U ∧ (∀ q : G × Vector6, s.admitted q = true → seeds q.2) ∧
    ∃ (m w : Vector6) (v : Frˣ) (a d : G × Fr) (z₀ z₁ z₂ : State s p),
      let q := (v.val • H,m)
      let r := (v.val • H,w)
      m 1 ≠ w 1 ∧ usable scope base z m ∧ usable scope base z w ∧
      s.admitted q = true ∧ s.admitted r = true ∧
      0 < probability (s.issue q) (· = some a) ∧ 0 < probability (s.issue r) (· = some d) ∧
      0 < probability (run (start s p) (.register u)) (· = (.registered (v.val • H),z₀)) ∧
      possible (run z₀ (.enroll u (0 : Fin 2) m)) (.enrolled true,z₁) ∧
      possible (run z₁ (.enroll u (1 : Fin 2) w)) (.enrolled true,z₂) ∧
      (z₀.accounts u).key = some v.val ∧ (z₂.accounts u).key = some v.val ∧
      (z₂.accounts u).live (0 : Fin 2) = some (q,some a) ∧
      (z₂.accounts u).live (1 : Fin 2) = some (r,some d) ∧
      z₂.journal.calls = 2 ∧ z₂.journal.successes = [q,r] ∧ z₂.journal.entitled = [] := by
  let s := live o U H B Y g b z scope base k showAt 2
  let p := port o U H B Y g b z scope base k showAt address 2 1
  obtain ⟨_,fit,card⟩ := sharp_fits U H B Y g b hu hh hb different
  obtain ⟨m,w,_,_,diff,hm,hw⟩ := dated z scope base nz baseNZ
  obtain ⟨v,num,num'⟩ := shared H B Y hh m w
  have drawn : possible p.fresh v.val := by
    change v.val ∈ support ((fun x : Frˣ => x.val) <$> draw Frˣ)
    rw [support_map]
    exact ⟨v,full v,rfl⟩
  obtain ⟨ok,a,pa,ha⟩ := supported o U H B Y g b z scope base k showAt 2 v m hh hm num
  obtain ⟨ok',d,pd,hd⟩ := supported o U H B Y g b z scope base k showAt 2 v w hh hw num'
  obtain ⟨z₀,z₁,z₂,first,next⟩ := TwoRows.two s p (real o s) budget judge (0 : Fin 1)
    (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ 1) v.val drawn m w a d ok ok' ha hd
  refine ⟨supported_key k,fit,card,rfl,fun q ha => ?_,m,w,v,a,d,z₀,z₁,z₂,
    diff,hm,hw,ok,ok',pa,pd,(prEvent_pos_iff _ _).mpr ⟨_,first,rfl⟩,next⟩
  exact (admission q.2).mp (((allowed_iff B Y z scope base q).mp ha).2.2.1)

end

end CredProofs.Security.Concrete.MultipleLive
