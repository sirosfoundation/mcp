import CredProofs.Security.Concrete.Verify

/-! App. D.E. One verification, an observer read, a repeat and a rejected verification on the same ledger and persistent table. -/
namespace CredProofs.Security.Concrete.Repeat
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple
noncomputable section
variable {A W Q : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool)
open Concrete.Verify

def again (z : State s p) (q bad : Q) (i : Fin 4) := do
  let (a,t) ← step s p live b judge none z (.verify q)
  let (x,u) ← step s p live b judge none t (.read (p.address q i))
  let (c,v) ← step s p live b judge none u (.verify q)
  let (d,y) ← step s p live b judge none v (.verify bad)
  return ((a,x,c,d),y)

def result (z : State s p) (t : Table A W) : State s p :=
  {z with journal := {z.journal with table := t,reads := z.journal.reads+1}, checks := z.checks+3}

theorem exercise (z : State s p) (q bad : Q) (i : Fin 4) (no : ∀ w, judge bad w = false)
    (credit : z.checks+3 ≤ b.verify) (ticket : z.journal.reads < b.reads) :
    again s p live b judge z q bad i =
      (do
        let (w,t) ← Four.read o (p.address q) z.journal.table
        let bit := judge q w
        let (_,u) ← Four.read o (p.address bad) t
        pure ((Answer.verified bit,Answer.word (w i),Answer.verified bit,Answer.verified false),result s p z u)) := by
  have one : z.checks < b.verify := by omega
  unfold again
  rw [funded s p live b judge z q one]
  simp only [bind_assoc,pure_bind]
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro ⟨w,t⟩ hw
  have ht := (Four.support_read o hw).2
  have at_i : o.step t (p.address q i) = pure (w i,t) := by
    simp [Oracle.step,Oracle.lookup,ht]
  let u := paid s p z t
  let v : State s p := {u with journal := {u.journal with reads := u.journal.reads+1}}
  have reader : step s p live b judge none u (.read (p.address q i)) = pure (.word (w i),v) := by
    simp [step,u,v,paid,not_le.mpr ticket,at_i]
  have cached := on_cache s p live b judge v q (by change z.checks+1 < b.verify; omega) w ht
  have last := funded s p live b judge (paid s p v v.journal.table) bad (by change z.checks+1+1 < b.verify; omega)
  rw [reader,pure_bind,cached,pure_bind,last]
  simp only [bind_assoc,pure_bind,no]
  rfl

end

end CredProofs.Security.Concrete.Repeat
