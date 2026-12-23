import CredProofs.Security.Concrete.Supplier
import CredProofs.Security.Concrete.Readiness
import CredProofs.Schemes.Accounting

/-! App. D.E. Actual admitted PS and BBS calls, including the nonzero base test on the one auxiliary BBS row. -/
namespace CredProofs.Security.Concrete.PublicService
open OracleComp ENNReal Schemes Primitives

open Model Concrete.Scalars Concrete.Registration
noncomputable section
variable {A W N T Sig : Type} (o : Oracle A W)
    (n : Nat) (showAt : Vector6 → Unit → Sig → N → Table A W → Law (T × Table A W))
    (notice : Vector6 → N → Table A W → Law (T × Table A W))

def live (select : Vector6 → Bool) (sign : Vector6 → Law (Option Sig)) : Service o where
  slots := n
  Input := Vector6
  Request := Vector6
  Secret := Unit
  Credential := Sig
  Nonce := N
  Notice := T
  enroll m := pure (m,())
  admitted := select
  issue q := if select q then sign q else pure none
  display := showAt

theorem delayed (select : Vector6 → Bool) (sign : Vector6 → Law (Option Sig))
    (ready : Law Bool) (δ : Cost) (ok : ∀ q, select q = true → Readiness.prices (sign q) ready δ) :
    let s := live o n showAt select sign
    s.splitting ⟨fun _ => ready,notice⟩ δ := by
  intro s q h
  have he : s.issue q = sign q := ite_eq_left h
  rw [he]
  exact ok q h

variable {G H D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] (h : H) (pair : G → H → D)
theorem psLaw (showPS : Vector6 → Unit → (G × G) → N → Table A W → Law (T × Table A W))
    (g : G) (k : PSKeys) (select : Vector6 → Bool) :
    let reg := ps g h pair
    let s := live o n showPS select (reg.sign k)
    s.splitting ⟨fun _ => reg.ready,notice⟩ 0 :=
  delayed o n showPS notice select _ _ _ (fun q _ => Readiness.psReady g h pair k q)

variable [DecidableEq G] (P Q : G) (Y : Fin 6 → G) (domain : H → Fr)

def allowed (pk : H) (m : Vector6) :=
  admits m && decide (Relations.messageBase P Q Y (domain pk) m ≠ 0)

theorem bbsLaw (showB : Vector6 → Unit → (G × Fr) → N → Table A W → Law (T × Table A W))
    (k : Frˣ) (hy : Y 0 ≠ 0) :
    let reg := bbs h pair P Q Y domain
    let select := allowed P Q Y domain (reg.publish k)
    let s := live o n showB select (reg.sign k)
    reg.supplied k scalarOrder (fun m => id (id m) = m ∧ select m = true) ∧
    s.splitting ⟨fun _ => reg.ready,notice⟩ (2 / scalarOrder) := by
  intro reg select s
  constructor
  · have sup := Supplier.supplied h pair P Q Y domain hy k
    refine ⟨sup.1,fun m hm => ?_,sup.2.2⟩
    refine ⟨rfl,rfl,?_⟩
    simp only [select,allowed,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(sup.2.1 m hm).2.2,(sup.1.1 m hm).2⟩
  · refine delayed o n showB notice select _ _ _ (fun q hq => ?_)
    simp only [select,allowed,Bool.and_eq_true,decide_eq_true_eq] at hq
    exact Readiness.bbsReady h pair P Q Y domain k q hq.2

end

end CredProofs.Security.Concrete.PublicService
