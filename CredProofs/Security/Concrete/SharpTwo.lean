import CredProofs.Security.Concrete.SharpNotice

/-! §VII.C and App. D.E. One holder registers before the two records. Both releases use the stored secret, and the second inherits the first table. -/
namespace CredProofs.Security.Concrete.SharpTwo
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (c : Config G N D)
open Model Schemes.Multiple Concrete.SharpNotice Concrete.MultipleLive
variable [DecidableEq G] (k : Frˣ)

theorem sampled (budget : Counts) (hu : c.U ≠ 0) (hh : c.H ≠ 0)
    (hg : c.g ≠ 0) (hb : c.h ≠ 0) (different : c.U ≠ c.H)
    (nz : c.scope ≠ 0) (baseNZ : c.base ≠ 0) :
    let reg := sharp c.U c.H c.B c.Y c.g c.h
    let s := service c k 2
    let p := SharpNotice.port c k 2 1
    let run := step s p (real (oracle G N D) s) budget (judge c k.val) none
    let u : Fin 1 := 0
    0 < probability (draw Frˣ) (· = k) ∧ reg.fits .multiple ∧ reg.order = scalarOrder ∧
    reg.publish k = k.val • c.U ∧ (∀ q : G × Vector6, s.admitted q = true → seeds q.2) ∧
    ∃ (m w : Vector6) (v : Frˣ) (a d : G × Fr) (z₀ z₁ z₂ : State s p),
      let q := (v.val • c.H,m)
      let r := (v.val • c.H,w)
      m 1 ≠ w 1 ∧ s.admitted q = true ∧ s.admitted r = true ∧
      0 < probability (s.issue q) (· = some a) ∧ 0 < probability (s.issue r) (· = some d) ∧
      0 < probability (run (start s p) (.register u)) (· = (.registered (v.val • c.H),z₀)) ∧
      possible (run z₀ (.enroll u (0 : Fin 2) m)) (.enrolled true,z₁) ∧
      possible (run z₁ (.enroll u (1 : Fin 2) w)) (.enrolled true,z₂) ∧
      (z₀.accounts u).key = some v.val ∧ (z₂.accounts u).key = some v.val ∧
      (z₂.accounts u).live (0 : Fin 2) = some (q,some a) ∧
      (z₂.accounts u).live (1 : Fin 2) = some (r,some d) ∧
      z₂.journal.calls = 2 ∧ z₂.journal.successes = [q,r] ∧ z₂.journal.entitled = [] ∧
      ∀ i j t, ∃ t₁ t₂, canCheck c k m v.val a i t t₁ ∧ canCheck c k w v.val d j t₁ t₂ := by
  obtain ⟨key,fit,card,pub,seed,m,w,v,a,d,z₀,z₁,z₂,diff,_,_,ok,ok',pa,pd,
    first,second,third,initial,last,one,two,paid,rows,empty⟩ :=
    MultipleLive.sampled (oracle G N D) c.U c.H c.B c.Y c.g c.h c.z c.scope c.base k
      (showAt c k) (fun z => address c z.2) budget (judge c k.val) hu hh hb different nz baseNZ
  refine ⟨key,fit,card,pub,seed,m,w,v,a,d,z₀,z₁,z₂,diff,ok,ok',pa,pd,first,second,third,
    initial,last,one,two,paid,rows,empty,?_⟩
  intro i j t
  obtain ⟨t₁,h₁⟩ := SharpNotice.supported c k hu hg different m v.val a ok pa i t
  obtain ⟨t₂,h₂⟩ := SharpNotice.supported c k hu hg different w v.val d ok' pd j t₁
  exact ⟨t₁,t₂,h₁,h₂⟩

def reject (q : N × Packet G N D) : N × Packet G N D :=
  (q.1,{q.2 with body := {q.2.body with a := 0}})

omit [DecidableEq G] in
theorem never (q : N × Packet G N D) (w : Words) :
    judge c k.val (reject q) w = false := by
  rw [← Bool.not_eq_true,judge_iff]
  exact fun h => h.2.1.2.2.1 rfl

theorem exercise (budget : Counts) (z : State (service c k 2) (SharpNotice.port c k 2 1))
    (q : N × Packet G N D) (i : Fin 4) (credit : z.checks+3 ≤ budget.verify)
    (ticket : z.journal.reads < budget.reads) :
    let s := service c k 2
    let p := SharpNotice.port c k 2 1
    let o := oracle G N D
    Repeat.again s p (real o s) budget (judge c k.val) z q (reject q) i =
      (do
        let (w,t) ← Four.read o (address c q.2) z.journal.table
        let bit := judge c k.val q w
        let (_,u) ← Four.read o (address c (reject q).2) t
        pure ((Answer.verified bit,Answer.word (w i),Answer.verified bit,Answer.verified false),
          Repeat.result s p z u)) :=
  Repeat.exercise _ _ _ _ _ _ _ _ _ (never c k q) credit ticket

end

end CredProofs.Security.Concrete.SharpTwo
