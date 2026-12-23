import CredProofs.Security.Holders.Release
import CredProofs.Security.Holders.Fixed
import CredProofs.Security.Holders.Reservation
import CredProofs.Security.Holders.Notices

/-! §VII.C, App. D.E. Delayed signing for an adaptive controller with multiple credentials per holder and persistent public table. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Security.Holders.Postpone
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)

open Batch Pending

def seen (t : ProgramResult s p X) := s.observe (t.1,t.2.journal)

variable (d : Draw s live) (δ : Cost) (law : splitLaw s live sim d δ)
include law

theorem act {Z : Type} (F G : Kernel s p Z)
    (ih : Pending.next s p live b d δ F G) (z : State s p) (log : List s.Request) (k : Nat)
    (ok : clean s p live z) (run : z.journal.stopped = false)
    (m : Move s p) : transition s p live b judge sim d δ F G z log k m := by
  cases m with
  | direct q => exact Fixed.direct s p live b judge sim d δ F G ih z log k ok run q
  | read a => exact Fixed.read s p live b judge sim d δ F G ih z log k ok run a
  | verify q => exact Fixed.verify s p live b judge sim d δ F G ih z log k ok run q
  | register u => exact Notices.register s p live b judge sim d δ F G ih z log k ok run u
  | display u i n => exact Notices.display s p live b judge sim d δ F G ih z log k ok run u i n
  | enroll u i m => exact Reservation.enroll s p live b judge sim d δ F G ih z log k ok run law u i m
  | corrupt u => exact Release.corrupt s p live b judge sim d δ F G ih z log k ok run u law

theorem postpone (n : Nat) (program : Program s p X n) (z : State s p)
    (ok : clean s p live z) (run : z.journal.stopped = false) (log : List s.Request) (k : Nat) :
    distance
      (do let v ← pad s p live d z.accounts
          seen s p <$> execute s p (Middle.hybrid s live sim) b judge none n (stamp s p z log k v) program)
      (seen s p <$> execute s p live b judge (some sim) n z program) ≤ price s p b δ z := by
  induction n generalizing z log k with
  | zero =>
    change Law X at program
    simp only [execute,Functor.map_map,seen,Service.observe,stamp]
    rw [distance_congr (EvalDistEq.bind_const _ _) EvalDistEq.rfl,distance_self]
    exact zero_le
  | succ n ih =>
    rw [execute]
    simp only [execute,map_bind]
    refine averaged (pad s p live d z.accounts) program _ _ _ ?_
    rintro (v|⟨a,cont⟩) _
    · simp only [map_pure,seen,Service.observe,stamp]
      rw [distance_congr (EvalDistEq.bind_const _ _) EvalDistEq.rfl,distance_self]
      exact zero_le
    · simp only [map_bind]
      refine act s p live b judge sim d δ law _ _ ?_ z log k ok run a
      intro w t ht h log' k'
      simp only [stamp,h,Bool.false_eq_true,↓reduceIte]
      simpa only [stamp,h] using ih (cont w) t ht h log' k'

theorem initial (n : Nat) (program : Program s p X n) :
    distance
      (seen s p <$> execute s p (Middle.hybrid s live sim) b judge none n (start s p) program)
      (seen s p <$> execute s p live b judge (some sim) n (start s p) program) ≤
    (b.corrupt : Cost) * δ := by
  have move := postpone s p live b judge sim d δ law n program (start s p)
    (by simp [clean,start,Funding.inactive]) rfl [] 0
  have eq : (do let v ← pad s p live d (start s p).accounts
                seen s p <$> execute s p (Middle.hybrid s live sim) b judge none n
                  (stamp s p (start s p) [] 0 v) program) =ᵈ
      (seen s p <$> execute s p (Middle.hybrid s live sim) b judge none n (start s p) program) := by
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (pad s p live d (start s p).accounts) _)
    apply EvalDistEq.bind_congr_of_support
    intro v hv
    rw [Pending.first s p live d hv]
    exact EvalDistEq.rfl
  rw [distance_congr eq EvalDistEq.rfl] at move
  simpa only [price,start,Service.start,Nat.sub_zero] using move

end

end CredProofs.Security.Holders.Postpone
