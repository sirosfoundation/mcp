import CredProofs.Security.Concrete.First
import CredProofs.Security.Concrete.Owners
import CredProofs.Security.Issuer.Refusal

/-! §VII.C. The held scalar is sampled in the wallet. Only the point and the six encoded fields are sent to the provider. -/
namespace CredProofs.Security.Concrete.HolderService
open OracleComp ENNReal Schemes Primitives

open Model Concrete.Scalars Concrete.Registration Concrete.Owners
noncomputable section
variable {A W N T : Type} {G : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  (o : Oracle A W) (U H B : G) (Y : Fin 6 → G) (g b : G)
  (z : Fr) (scope base : G) (k : Frˣ)
  (showAt : (G × Vector6) → Fr → (G × Fr) → N → Table A W → Law (T × Table A W))

def allowed (q : G × Vector6) : Bool :=
  if q.1 ≠ 0 ∧ Keyed.numerator B Y q.1 q.2 ≠ 0 ∧ admits q.2 = true ∧
    (q.2 1).val ≤ 40176 ∧ scope ≠ 0 ∧ base ≠ 0 ∧
    Pseudonym.nym z scope q.2 ≠ 0 ∧ Pseudonym.nym z scope q.2 ≠ base then true else false

theorem allowed_iff (q : G × Vector6) :
    allowed B Y z scope base q = true ↔ q.1 ≠ 0 ∧
      Keyed.numerator B Y q.1 q.2 ≠ 0 ∧ usable scope base z q.2 := by
  simp [allowed,usable,Pseudonym.valid]

def live (n : Nat) : Service o where
  slots := n
  Input := Vector6
  Request := G × Vector6
  Secret := Fr
  Credential := G × Fr
  Nonce := N
  Notice := T
  enroll := Keyed.enroll (draw Frˣ) H
  admitted := allowed B Y z scope base
  issue q := if allowed B Y z scope base q then (sharp U H B Y g b).sign k q else pure none
  display := showAt

omit [DecidableEq G] in
theorem enrolls (v : Frˣ) (m : Vector6) :
    possible (Keyed.enroll (draw Frˣ) H m) ((v.val • H,m),v.val) := by
  simp only [possible,Keyed.enroll,mem_support_bind_iff,mem_support_pure_iff]
  exact ⟨v,full v,rfl⟩

theorem supported (n : Nat) (v : Frˣ) (m : Vector6)
    (hh : H ≠ 0) (good : usable scope base z m)
    (num : Keyed.numerator B Y (v.val • H) m ≠ 0) :
    let s := live o U H B Y g b z scope base k showAt n
    let q := (v.val • H,m)
    s.admitted q = true ∧ ∃ sig,
      0 < probability (s.issue q) (· = some sig) ∧ possible (s.issue q) (some sig) := by
  have ok := (allowed_iff B Y z scope base (v.val • H,m)).mpr
    ⟨smul_ne_zero v.ne_zero hh,num,good⟩
  obtain ⟨sig,hit⟩ := positive U H B Y g b k v m num
  obtain ⟨a,hs,eq⟩ := (prEvent_pos_iff _ _).mp hit
  subst a
  refine ⟨ok,sig,?_⟩
  simp only [live,ok,ite_true]
  exact ⟨hit,hs⟩

end

end CredProofs.Security.Concrete.HolderService
