import CredProofs.Security.Holders.Update

/-! §VII.C. Bind the input to the holder point before checking admission. An unsuccessful attempt consumes the slot. -/
namespace CredProofs.Security.Holders.Reservation
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)
open Batch Funding Pending
variable {Z : Type} (d : Draw s live) (δ : Cost) (F G : Kernel s p Z)
    (ih : Pending.next s p live b d δ F G) (z : State s p) (log : List s.Request) (k : Nat)
    (ok : clean s p live z) (run : z.journal.stopped = false)

open Update
def begun (u : Fin p.holders) (i : Fin s.slots) : State s p :=
  {z with used := Function.update z.used u (Function.update (z.used u) i true)}

def yes (u : Fin p.holders) (i : Fin s.slots) (q : s.Request) : State s p :=
  {begun s p z u i with accounts := addSlot s p z.accounts u i (some (q,none))}

def enter (u : Fin p.holders) (i : Fin s.slots) (q : s.Request)
    (w : Option s.Credential) (v : Banks s p) : Law Z :=
  match w with
  | none => F (.enrolled false,stamp s p (begun s p z u i) log (k+1) v)
  | some a => F (.enrolled true,stamp s p (begun s p z u i) (log ++ [q]) (k+1)
      (addSlot s p v u i (some (q,some a))))

include ih ok run

theorem single (law : splitLaw s live sim d δ) (u : Fin p.holders) (i : Fin s.slots)
    (q : s.Request) (ad : live.allowed q = true) :
    distance
      (live.sign q >>= fun w => pad s p live d z.accounts >>= enter s p F z log k u i q w)
      (sim.ready q >>= fun ready => if ready then G (.enrolled true,yes s p z u i q)
        else G (.enrolled false,begun s p z u i)) ≤ price s p b δ z := by
  have E := (show _ =ᵈ _ from (law q ad).1).bind_left
    (fun w => pad s p live d z.accounts >>= enter s p F z log k u i q w)
  rw [distance_congr E EvalDistEq.rfl,bind_assoc]
  refine distance_bind_le_on_support _ _ _ ?_
  rintro (_|_) _
  · simp only [Bool.false_eq_true,↓reduceIte,pure_bind]
    exact ih (.enrolled false) (begun s p z u i) ok run log (k+1)
  · simp only [↓reduceIte,bind_assoc,pure_bind]
    have eq := Update.insert s p live d z u i q ad (fun v =>
      F (.enrolled true,stamp s p (begun s p z u i) (log ++ [q]) (k+1) v))
    exact (distance_congr eq.symm EvalDistEq.rfl).trans_le
      (ih (.enrolled true) (yes s p z u i q) (consistent s p live z ok u i q ad)
        run (log ++ [q]) (k+1))

theorem enroll (law : splitLaw s live sim d δ) (u : Fin p.holders) (i : Fin s.slots) (m : s.Input) :
    transition s p live b judge sim d δ F G z log k (.enroll u i m) := by
  unfold transition
  cases opened : available (z.accounts u) with
  | none =>
    refine (distance_congr ?_ ?_).trans_le (ih .unavailable z ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      simp [stamp,step,(key s p live d z hv u).2.1,opened]
    · simp [step,opened,sameLaw]
  | some h =>
    by_cases used : z.used u i = true
    · refine (distance_congr ?_ ?_).trans_le (ih .unavailable z ok run log k)
      · apply EvalDistEq.bind_congr_of_support
        intro v hv
        simp [stamp,step,(key s p live d z hv u).2.1,opened,used]
      · simp [step,opened,used,sameLaw]
    by_cases ad : live.allowed (p.bindRow (p.point h) m) = true
    · refine (distance_congr ?_ ?_).trans_le (single s p live b sim d δ F G ih z log k
        ok run law u i _ ad)
      · refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap (pad s p live d z.accounts)
          (live.sign (p.bindRow (p.point h) m))
          (fun v w => enter s p F z log k u i (p.bindRow (p.point h) m) w v))
        apply EvalDistEq.bind_congr_of_support
        intro v hv
        simp only [stamp,step,(key s p live d z hv u).2.1,opened,used,↓reduceIte,
          Middle.hybrid,ad,Bool.not_true,Bool.false_eq_true,call,bind_assoc,pure_bind]
        apply EvalDistEq.bind_right
        rintro (_|w) <;> exact EvalDistEq.rfl
      · simp only [sameLaw,step,opened,used,↓reduceIte,ad,Bool.not_true,Bool.false_eq_true,
          bind_assoc,bind_map_left]
        apply EvalDistEq.bind_right
        rintro (_|_) <;> simp [begun,yes,addSlot]
    · have deny := Bool.eq_false_iff.mpr ad
      refine (distance_congr ?_ ?_).trans_le (ih (.enrolled false) (begun s p z u i) ok run log k)
      · apply EvalDistEq.bind_congr_of_support
        intro v hv
        simp [stamp,step,(key s p live d z hv u).2.1,opened,used,Middle.hybrid,deny,begun]
      · simp [step,opened,used,deny,begun,sameLaw]

end

end CredProofs.Security.Holders.Reservation
