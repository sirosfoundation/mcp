import CredProofs.Schemes.Accounting

/-! §VII.C. Retain the exact first reservation, the published row, the first signing attempt and the unopened secret in its slot. -/
namespace CredProofs.Security.Concrete.First
open OracleComp ENNReal Schemes Primitives

open Model Model.Service
variable {A W : Type} {o : Oracle A W} (s : Service o)

theorem enrolled (i : Fin s.slots) (m : s.Input) (q : s.Request) (h : s.Secret)
    (sig : s.Credential) (draw : possible (s.enroll m) (q,h))
    (ok : s.admitted q = true) (live : possible (s.issue q) (some sig)) :
    ∃ j : s.Journal, possible (s.reserve none s.start i m) (.enrolled q true,j) ∧
      j.cells i = .live q h (some sig) ∧ (∀ t, t ≠ i → j.cells t = .unused) ∧
      j.entitled = [] ∧ j.successes = [q] ∧ j.calls = 1 ∧ j.table = s.start.table := by
  let t : s.Journal := {s.start with calls := 1, successes := [q]}
  let j : s.Journal := {t with cells := Function.update t.cells i (.live q h (some sig))}
  refine ⟨j,?_,Function.update_self ..,fun p ne => Function.update_of_ne ne _ _,rfl,rfl,rfl,rfl⟩
  have signed : possible (s.sign s.start q) (some sig,t) := by
    rw [possible,sign,mem_support_bind_iff]
    exact ⟨_,live,by rw [mem_support_pure_iff]; rfl⟩
  simp only [possible,reserve,start,mem_support_bind_iff]
  refine ⟨(q,h),draw,?_⟩
  simp only [ok,Bool.not_true,Bool.false_eq_true,ite_false,mem_support_bind_iff]
  exact ⟨_,signed,by rw [mem_support_pure_iff]; rfl⟩

end CredProofs.Security.Concrete.First
