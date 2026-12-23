import CredProofs.Security.Holders.Unseal

/-! §VII.C. Charge one term per active slot on first release. No charge for a blocked release or a cached answer. -/
namespace CredProofs.Security.Holders.Release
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
variable (u : Fin p.holders) (h : s.Secret)
    (keyed : (z.accounts u).key = some h) (unused : (z.accounts u).cached = none)
    (room : (roster s (z.accounts u)).length ≤ b.corrupt - z.journal.corrupt)

variable (law : splitLaw s live sim d δ)
include ih ok run law

include keyed unused room in
theorem allow : transition s p live b judge sim d δ F G z log k (.corrupt u) := by
  let xs := roster s (z.accounts u)
  let target := fun a => G (finish s p z u h a)
  have he := Unseal.commute s p live b judge sim d F z log k ok u h keyed unused room
  unfold transition
  rw [distance_congr he EvalDistEq.rfl]
  change distance _ (release s p live b z u >>= G) ≤ _
  rw [granted s p live b z u h keyed unused room, bind_map_left]
  refine (triangle _ (Charge.fullBatch s live d z.journal xs >>= target) _).trans ?_
  let tail := ((b.corrupt - (z.journal.corrupt + xs.length) : Nat) : Cost)*δ
  have E : tail + (xs.length : Cost)*δ = price s p b δ z := by
    unfold tail price
    rw [← add_mul,← Nat.cast_add]
    have cap : xs.length ≤ b.corrupt - z.journal.corrupt := room
    congr 2
    omega
  rw [← E]
  refine add_le_add ?_ ((distance_bind_le_of_common_kernel _ _ target).trans
    (Charge.fee s live sim d δ law xs (Funding.ready s live (ok u)) _))
  rw [Charge.fullBatch,bind_map_left]
  refine distance_bind_le_on_support _ _ _ ?_
  intro ys hy
  have len := Sequence.length s live d xs (Funding.ready s live (ok u)) ys hy
  unfold tail
  rw [← len]
  exact Unseal.later s p live b d δ F G ih z log k ok run u h ys

theorem corrupt : transition s p live b judge sim d δ F G z log k (.corrupt u) := by
  cases key : (z.accounts u).key with
  | none =>
    unfold transition
    refine (distance_congr ?_ ?_).trans_le (ih .unavailable z ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      have e : ((stamp s p z log k v).accounts u).key = none :=
        (Update.key s p live d z hv u).1.trans key
      rw [step,no_key _ _ _ _ _ _ e,pure_bind]
    · rw [step,no_key _ _ _ _ _ _ key,pure_bind]; exact EvalDistEq.rfl
  | some h =>
    cases cache : (z.accounts u).cached with
    | some xs =>
      obtain ⟨ys,he⟩ := (ok u).2 xs cache
      rw [he] at cache
      unfold transition
      refine (distance_congr ?_ ?_).trans_le (ih (.released h ys) z ok run log k)
      · apply EvalDistEq.bind_congr_of_support
        intro v hv
        have h₁ : ((stamp s p z log k v).accounts u).key = some h :=
          (Update.key s p live d z hv u).1.trans key
        have h₂ : ((stamp s p z log k v).accounts u).cached = some (saved s ys) :=
          (Update.key s p live d z hv u).2.2.trans cache
        rw [step,cached _ _ _ _ _ _ h h₁ ys h₂,pure_bind]
      · rw [step,cached _ _ _ _ _ _ h key ys cache,pure_bind]; exact EvalDistEq.rfl
    | none =>
      by_cases permit : (roster s (z.accounts u)).length ≤ b.corrupt-z.journal.corrupt
      · exact allow s p live b judge sim d δ F G ih z log k ok run u h key cache permit law
      have low := Nat.lt_of_not_ge permit
      unfold transition
      refine (distance_congr ?_ ?_).trans_le (ih .unavailable z ok run log k)
      · apply EvalDistEq.bind_congr_of_support
        intro v hv
        let y := stamp s p z log k v
        have h₁ : (y.accounts u).key = some h := (Update.key s p live d z hv u).1.trans key
        have h₂ : (y.accounts u).cached = none := (Update.key s p live d z hv u).2.2.trans cache
        obtain ⟨t,ht,eq⟩ := preserved s p live d z hv u
        obtain ⟨ys,ro,len⟩ := Sequence.supported s live d _ (ok u) t ht
        have less : b.corrupt - y.journal.corrupt < (roster s (y.accounts u)).length := by
          change b.corrupt - z.journal.corrupt < (roster s (v u)).length
          rw [eq,ro,saved,List.length_map,len]; exact low
        rw [step,denied _ _ _ _ _ _ h h₁ h₂ less,pure_bind]
      · rw [step,denied _ _ _ _ _ _ h key cache low,pure_bind]; exact EvalDistEq.rfl

end

end CredProofs.Security.Holders.Release
