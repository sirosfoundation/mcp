import CredProofs.Security.Concrete.SharpReply

/-! App. D.E. A failed preparation makes no reads. A refused mask leaves three reads in the cache. Releases recheck on the resulting table. -/
namespace CredProofs.Security.Concrete.SharpDisplay
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.SharpReply

abbrev Visible (G N D : Type) := Option (Packet G N D) × Cache G N D

def three {A W : Type} (o : Oracle A W) (a : Fin 4 → A) (t : Table A W) :
    Law (Table A W) := do
  let (_,u) ← o.step t (a 0)
  let (_,v) ← o.step u (a 1)
  let (_,w) ← o.step v (a 2)
  return w

open scoped Classical in
def run (issuer : G) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (u : Cache G N D) (t : SharpReply.Tape) : Law (Visible G N D) :=
  let build := play s issuer m secret sig n t
  let a := address s (build 0)
  let o := oracle G N D
  if gate s m secret t then
    if ready s.toSetup t.2.2.2.2.2 then
      (do let (w,v) ← Four.read o a u; return (some (build (decode ∘ w)),v))
    else (do let v ← three o a u; return (none,v))
  else pure (none,u)

def display (issuer : G) (q : G × Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (u : Cache G N D) := draw SharpReply.Tape >>= run s issuer q.2 secret sig n u

theorem release [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
    (n : N) (u v : Cache G N D) (p : Packet G N D) (ok : Owners.usable s.scope s.base s.z m)
    (hu : s.U ≠ 0) (distinct : s.U ≠ s.H)
    (nz : Keyed.numerator s.B s.Y (secret • s.H) m ≠ 0)
    (signed : possible (Keyed.issue (draw Fr) s.B s.Y k.val (secret • s.H) m) (some sig))
    (seen : possible (display s (k.val • s.U) (secret • s.H,m) secret sig n u) (some p,v)) :
    Four.keeps u v ∧ checkable s k.val n p v := by
  simp only [possible,display,mem_support_bind_iff] at seen
  obtain ⟨t,_,h⟩ := seen
  by_cases early : gate s m secret t
  · by_cases late : ready s.toSetup t.2.2.2.2.2
    · simp only [run,ite_eq_left early,ite_eq_left late,mem_support_bind_iff,Prod.exists,
        mem_support_pure_iff,Prod.mk.injEq,Option.some.injEq] at h
      obtain ⟨w,z,hw,rfl,rfl⟩ := h
      obtain ⟨keep,hit⟩ := Four.support_read (oracle G N D) hw
      refine ⟨keep,w,SharpReply.valid s k m secret sig n t w ok hu distinct nz signed early late,?_⟩
      rw [aligned s _ m secret sig n t w ok]
      exact hit
    · simp [run,early,late] at h
  · simp [run,early] at h

def special : SharpReply.Tape :=
  ((1,1),0,0,0,0,(0,0,![(1,0),(0,0)]))

theorem works (m : Vector6) (secret : Fr)
    (hg : s.g ≠ 0) (hz : secret • s.H ≠ 0) (ok : Owners.usable s.scope s.base s.z m) :
    gate s m secret special ∧ ready s.toSetup special.2.2.2.2.2 := by
  have seeds := (admission m).mp ok.1
  refine ⟨⟨by simpa [special] using hz,fun j => ?_⟩,?_⟩
  · have ne : m (overlap.positions j) ≠ 0 := by
      fin_cases j
      · exact seeds.1
      · exact seeds.2
    simpa [commits_unfold,Relations.commitments,special] using smul_ne_zero ne hg
  · change ((1:Fr)+s.z*0) • s.scope ≠ 0
    simpa using ok.2.2.1

theorem available (issuer : G) (m : Vector6) (secret : Fr) (sig : G × Fr)
    (n : N) (u : Cache G N D) (hg : s.g ≠ 0) (hz : secret • s.H ≠ 0)
    (ok : Owners.usable s.scope s.base s.z m) :
    ∃ p v, possible (display s issuer (secret • s.H,m) secret sig n u) (some p,v) := by
  obtain ⟨early,late⟩ := works s m secret hg hz ok
  let build := play s issuer m secret sig n special
  obtain ⟨⟨w,v⟩,hw⟩ := support_nonempty (Four.read (oracle G N D) (address s (build 0)) u)
  refine ⟨build (decode ∘ w),v,?_⟩
  rw [possible,display,mem_support_bind_iff]
  refine ⟨special,full special,?_⟩
  simp only [run,ite_eq_left early,ite_eq_left late]
  rw [mem_support_bind_iff]
  exact ⟨(w,v),hw,by simp [build]⟩

end

end CredProofs.Security.Concrete.SharpDisplay
