import CredProofs.Security.Holders.Funding

/-! App. D.E. Counts and terminal rows for every response of the delayed controller. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Security.Holders.Paid
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)

open Batch Funding
variable {z : State s p} (hz : within s p live b z) (run : z.journal.stopped = false)
def valid (z : State s p) (a : Move s p) := ∀ y, possible (step s p live b judge (some sim) z a) y →
    ending s p live b y.2

include hz run

theorem same : ending s p live b z := by simp [ending,run,hz]

theorem direct (q : s.Request) : valid s p live b judge sim z (.direct q) := by
  intro y hy
  simp only [possible,step] at hy
  split at hy
  · rw [eq_of_mem_support_pure _ hy]
    exact same s p live b hz run
  · rename_i limit
    simp only [call,bind_assoc,pure_bind] at hy
    erw [mem_support_bind_iff] at hy
    obtain ⟨a,_,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]
    obtain ⟨_,c,v,t,rows,acc⟩ := hz
    simp only [ending,run,Bool.false_eq_true,↓reduceIte]
    exact ⟨Nat.lt_of_not_ge limit,c,v,by dsimp; omega,by simp [rows],acc⟩

theorem register (u : Fin p.holders) : valid s p live b judge sim z (.register u) := by
  intro y hy
  cases key : (z.accounts u).key with
  | some h =>
    simp [possible,step,key] at hy
    subst y
    exact same s p live b hz run
  | none =>
    simp only [possible,step,key,Roster.register,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,bind_assoc,pure_bind] at hy
    erw [mem_support_bind_iff] at hy
    obtain ⟨a,_,hy⟩ := hy
    rw [eq_of_mem_support_pure _ hy]
    simp only [ending,run,Bool.false_eq_true,↓reduceIte]
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,
      replace s p live b hz u (a:={z.accounts u with key := some a}) (hz.2.2.2.2.2 u)⟩

theorem enroll (u : Fin p.holders) (i : Fin s.slots) (m : s.Input) :
    valid s p live b judge sim z (.enroll u i m) := by
  intro y hy
  have inv := same s p live b hz run
  simp only [possible,step] at hy
  split at hy
  · rename_i h opened
    split at hy
    · rw [eq_of_mem_support_pure _ hy]
      exact inv
    · split at hy
      · rw [eq_of_mem_support_pure _ hy]
        exact inv
      · rename_i admitted
        simp only [bind_map_left] at hy
        erw [mem_support_bind_iff] at hy
        obtain ⟨_|_,_,hy⟩ := hy <;> rw [eq_of_mem_support_pure _ hy]
        · exact inv
        · change ending _ _ _ _ {z with used := _, accounts := _}
          simp only [ending,run,Bool.false_eq_true,↓reduceIte]
          refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,
            replace s p live b hz u ?_⟩
          refine ⟨?_,(hz.2.2.2.2.2 u).2⟩
          intro j q a ha
          by_cases eq : j = i
          · simp [eq] at ha
            obtain ⟨rfl,rfl⟩ := ha
            exact ⟨by simpa using admitted,rfl⟩
          · simp only [Function.update_of_ne eq] at ha
            exact (hz.2.2.2.2.2 u).1 j q a ha
  · rw [eq_of_mem_support_pure _ hy]
    exact inv

theorem verify (q : Q) : valid s p live b judge sim z (.verify q) := by
  intro y hy
  by_cases zero : b.verify - z.checks = 0
  · simp [possible,step,Roster.verify,zero] at hy
    subst y
    exact same s p live b hz run
  · simp only [possible,step,Roster.verify,zero,↓reduceIte,bind_assoc,pure_bind,
      mem_support_bind_iff,mem_support_pure_iff] at hy
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hy
    simp only [ending,run,Bool.false_eq_true,↓reduceIte]
    exact ⟨hz.1,hz.2.1,by dsimp; omega,hz.2.2.2⟩

theorem every (act : Move s p) : valid s p live b judge sim z act := by
  cases act with
  | direct q => exact direct s p live b judge sim hz run q
  | register u => exact register s p live b judge sim hz run u
  | enroll u i m => exact enroll s p live b judge sim hz run u i m
  | verify q => exact verify s p live b judge sim hz run q
  | corrupt u => exact done s p live b hz run u
  | read a =>
    intro y hy
    simp only [possible,step] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact same s p live b hz run
    · erw [mem_support_bind_iff] at hy
      obtain ⟨_,_,hy⟩ := hy
      rw [eq_of_mem_support_pure _ hy]; exact same s p live b hz run
  | display u i n =>
    intro y hy
    simp only [possible,step] at hy
    split at hy
    · rw [eq_of_mem_support_pure _ hy]; exact same s p live b hz run
    · split at hy
      · split at hy
        · erw [mem_support_bind_iff] at hy
          obtain ⟨_,_,hy⟩ := hy
          rw [eq_of_mem_support_pure _ hy]; exact same s p live b hz run
        · rw [eq_of_mem_support_pure _ hy]; exact same s p live b hz run
      · rw [eq_of_mem_support_pure _ hy]; exact same s p live b hz run

theorem terminal (n : Nat) (program : Program s p X n) (y : ProgramResult s p X)
    (hy : possible (execute s p live b judge (some sim) n z program) y) :
    y.2.journal.calls ≤ b.direct + b.corrupt ∧ y.2.checks ≤ b.verify ∧
      (y.1 ≠ none → y.2.journal.successes = y.2.journal.entitled) := by
  have here : z.journal.calls ≤ b.direct+b.corrupt :=
    hz.2.2.2.1.trans (Nat.add_le_add hz.1 hz.2.1)
  induction n generalizing z with
  | zero =>
    rw [possible,execute] at hy
    erw [support_map, Set.mem_image] at hy
    obtain ⟨_,_,rfl⟩ := hy
    exact ⟨here,hz.2.2.1,fun _ => hz.2.2.2.2.1⟩
  | succ n ih =>
    rw [possible,execute,mem_support_bind_iff] at hy
    obtain ⟨(v|⟨act,next⟩),_,hy⟩ := hy
    · rw [eq_of_mem_support_pure _ hy]
      exact ⟨here,hz.2.2.1,fun _ => hz.2.2.2.2.1⟩
    · erw [mem_support_bind_iff] at hy
      obtain ⟨⟨w,t⟩,ht,hy⟩ := hy
      have fin : ending s p live b t := every s p live b judge sim hz run act _ ht
      unfold ending at fin
      change y ∈ support (if t.journal.stopped then pure (none,t) else _) at hy
      split at hy
      · rename_i h
        rw [ite_eq_left h] at fin
        rw [eq_of_mem_support_pure _ hy]
        exact ⟨fin.1,fin.2,fun e => False.elim (e rfl)⟩
      · rename_i h
        rw [ite_eq_right h] at fin
        exact ih fin (Bool.eq_false_iff.mpr h) (next w) hy
          (fin.2.2.2.1.trans (Nat.add_le_add fin.1 fin.2.1))

end

end CredProofs.Security.Holders.Paid
