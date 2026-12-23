import CredProofs.Security.Concrete.Four

/-! App. D.E. The funded pre-challenge verification branch preserves the signing ledger and writes all four replies even on rejection. -/
namespace CredProofs.Security.Concrete.Verify
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple
noncomputable section
variable {A W Q : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool)

def paid (z : State s p) (t : Table A W) : State s p :=
  {z with journal := {z.journal with table := t},checks := z.checks+1}

theorem funded (z : State s p) (q : Q) (ok : z.checks < b.verify) :
    step s p live b judge none z (.verify q) =
      (do
        let (w,t) ← Four.read o (p.address q) z.journal.table
        pure (.verified (judge q w),paid s p z t)) := by
  have yes := Nat.sub_ne_zero_of_lt ok
  simp [step,Roster.verify,yes,Four.read,paid]

theorem on_cache (z : State s p) (q : Q) (ok : z.checks < b.verify) (w : Fin 4 → W)
    (ht : ∀ i, z.journal.table (p.address q i) = some (w i)) :
    step s p live b judge none z (.verify q) =
      pure (.verified (judge q w),paid s p z z.journal.table) := by
  rw [funded s p live b judge z q ok,Four.cached o ht,pure_bind]

theorem reads (z : State s p) (q : Q) (ok : z.checks < b.verify) (a : Answer s p)
    (u : State s p) (hu : possible (step s p live b judge none z (.verify q)) (a,u)) :
    ∃ w, a = .verified (judge q w) ∧ u = paid s p z u.journal.table ∧
      u.journal.successes = z.journal.successes ∧ u.journal.calls = z.journal.calls ∧
      u.journal.entitled = z.journal.entitled ∧
      Four.keeps z.journal.table u.journal.table ∧
      ∀ i, u.journal.table (p.address q i) = some (w i) := by
  simp only [possible,funded s p live b judge z q ok,mem_support_bind_iff,Prod.exists,
    mem_support_pure_iff] at hu
  obtain ⟨w,t,hw,e⟩ := hu
  cases e
  exact ⟨w,rfl,rfl,rfl,rfl,rfl,Four.support_read o hw⟩

end

end CredProofs.Security.Concrete.Verify
