import CredProofs.Schemes.Multiple

/-! App. D.E. Registration and successful enrollment in the same live account. Only the issue operation can add a row. -/
namespace CredProofs.Security.Concrete.RosterStep
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple
noncomputable section
variable {A W Q : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool)

def initial (u : Fin p.holders) (h : s.Secret) : State s p :=
  let z := start s p
  {z with accounts := Function.update z.accounts u {z.accounts u with key := some h}}

theorem register (u : Fin p.holders) (h : s.Secret) (hs : possible p.fresh h) :
    possible (step s p live b judge none (start s p) (.register u))
      (.registered (p.point h),initial s p u h) := by
  simp only [possible,step,start,Roster.register,Option.isSome_none,Bool.false_eq_true,
    ite_false,bind_assoc,pure_bind,mem_support_bind_iff,mem_support_pure_iff]
  exact ⟨h,hs,rfl⟩

def insert (z : State s p) (u : Fin p.holders) (i : Fin s.slots)
    (q : s.Request) (a : s.Credential) : State s p :=
  let r := z.accounts u
  {z with
    journal := {z.journal with calls := z.journal.calls + 1, successes := z.journal.successes ++ [q]}
    used := Function.update z.used u (Function.update (z.used u) i true)
    accounts := Function.update z.accounts u
      {r with live := Function.update r.live i (some (q,some a))}}

theorem enroll (z : State s p) (u : Fin p.holders) (i : Fin s.slots)
    (m : s.Input) (h : s.Secret) (a : s.Credential)
    (registered : Roster.available (z.accounts u) = some h) (unused : z.used u i = false)
    (ok : live.allowed (p.bindRow (p.point h) m) = true)
    (hs : possible (live.sign (p.bindRow (p.point h) m)) (some a)) :
    possible (step s p live b judge none z (.enroll u i m))
      (.enrolled true,insert s p z u i (p.bindRow (p.point h) m) a) := by
  simp only [possible,step,registered,unused,Bool.false_eq_true,ite_false,ok,Bool.not_true,
    call,bind_assoc,pure_bind,mem_support_bind_iff]
  refine ⟨some a,hs,?_⟩
  simp only [Option.isSome_some,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,mem_support_pure_iff]
  rfl

end

end CredProofs.Security.Concrete.RosterStep
