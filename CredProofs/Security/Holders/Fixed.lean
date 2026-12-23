import CredProofs.Security.Holders.Pending

/-! §VII.C. Direct calls, explicit reads and four-look-up verification do not inspect pending credentials. -/
namespace CredProofs.Security.Holders.Fixed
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

include ih ok run

theorem direct (q : s.Request) : transition s p live b judge sim d δ F G z log k (.direct q) := by
  by_cases cap : z.journal.direct ≥ b.direct
  · simp only [transition,stamp,step,cap,↓reduceIte,pure_bind]
    exact ih .unavailable z ok run log k
  simp only [transition,stamp,step,cap,↓reduceIte,call,Middle.hybrid,bind_assoc,pure_bind]
  refine averaged (pad s p live d z.accounts) (live.sign q) _ _ _ ?_
  intro y _
  let j := {z.journal with
    direct := z.journal.direct + 1, calls := z.journal.calls + 1,
    successes := if y.isSome then z.journal.successes ++ [q] else z.journal.successes,
    entitled := if y.isSome then z.journal.entitled ++ [q] else z.journal.entitled}
  exact ih (.signed y) {z with journal := j} ok run
    (if y.isSome then log ++ [q] else log) (k+1)

theorem read (a : A) : transition s p live b judge sim d δ F G z log k (.read a) := by
  by_cases cap : z.journal.reads ≥ b.reads
  · simp only [transition,stamp,step,cap,↓reduceIte,pure_bind]
    exact ih .unavailable z ok run log k
  simp only [transition,stamp,step,cap,↓reduceIte,bind_assoc,pure_bind]
  refine averaged (pad s p live d z.accounts) (o.step z.journal.table a) _ _ _ ?_
  rintro ⟨w,t⟩ _
  exact ih (.word w) {z with journal := {z.journal with reads := z.journal.reads+1,table := t}}
    ok run log k

theorem verify (q : Q) : transition s p live b judge sim d δ F G z log k (.verify q) := by
  simp only [transition,stamp,step,bind_assoc]
  refine averaged (pad s p live d z.accounts)
    (Schemes.Roster.verify o p.address judge q z.journal.table (b.verify-z.checks)) _ _ _ ?_
  rintro ⟨_|bit,t,_⟩ _ <;> simp only [pure_bind]
  · exact ih .unavailable z ok run log k
  · exact ih (.verified bit) {z with checks := z.checks+1,journal := {z.journal with table := t}}
      ok run log k

end

end CredProofs.Security.Holders.Fixed
