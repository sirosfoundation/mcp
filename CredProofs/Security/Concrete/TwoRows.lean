import CredProofs.Security.Concrete.RosterStep

/-! App. D.E. Two successful enrollments at one published holder point leave two full rows on the signing ledger and no entitlements. -/
namespace CredProofs.Security.Concrete.TwoRows
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple
noncomputable section
variable {A W Q : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool)

open Concrete.RosterStep

theorem two (u : Fin p.holders) (i j : Fin s.slots) (ne : i ≠ j)
    (h : s.Secret) (hs : possible p.fresh h) (m w : s.Input)
    (a d : s.Credential)
    (ok : live.allowed (p.bindRow (p.point h) m) = true)
    (ok' : live.allowed (p.bindRow (p.point h) w) = true)
    (ha : possible (live.sign (p.bindRow (p.point h) m)) (some a))
    (hd : possible (live.sign (p.bindRow (p.point h) w)) (some d)) :
    let q := p.bindRow (p.point h) m
    let r := p.bindRow (p.point h) w
    let run := step s p live b judge none
    ∃ z₀ z₁ z₂,
      possible (run (start s p) (.register u)) (.registered (p.point h),z₀) ∧
      possible (run z₀ (.enroll u i m)) (.enrolled true,z₁) ∧
      possible (run z₁ (.enroll u j w)) (.enrolled true,z₂) ∧
      (z₀.accounts u).key = some h ∧ (z₂.accounts u).key = some h ∧
      (z₂.accounts u).live i = some (q,some a) ∧
      (z₂.accounts u).live j = some (r,some d) ∧
      z₂.journal.calls = 2 ∧ z₂.journal.successes = [q,r] ∧ z₂.journal.entitled = [] := by
  let z₀ := initial s p u h
  let z₁ := RosterStep.insert s p z₀ u i (p.bindRow (p.point h) m) a
  let z₂ := RosterStep.insert s p z₁ u j (p.bindRow (p.point h) w) d
  refine ⟨z₀,z₁,z₂,register s p live b judge u h hs,
    enroll s p live b judge z₀ u i m h a ?_ rfl ok ha,
    enroll s p live b judge z₁ u j w h d ?_ ?_ ok' hd,?_,?_,?_,?_,rfl,rfl,rfl⟩ <;>
    simp [z₂,z₁,z₀,initial,RosterStep.insert,start,Roster.available,ne,Ne.symm ne]

end

end CredProofs.Security.Concrete.TwoRows
