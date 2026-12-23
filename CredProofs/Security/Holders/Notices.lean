import CredProofs.Security.Holders.Update

/-! §VII.D. Register at most once per holder. All simulated displays depend on the enrolled request and the current table. -/
namespace CredProofs.Security.Holders.Notices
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

include ih ok run

theorem register (u : Fin p.holders) :
    transition s p live b judge sim d δ F G z log k (.register u) := by
  unfold transition
  cases opened : (z.accounts u).key with
  | some h =>
    refine (distance_congr ?_ ?_).trans_le (ih (.registered (p.point h)) z ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      simp [stamp,step,(key s p live d z hv u).1,opened]
    · simp [step,opened,sameLaw]
  | none =>
    let new := fun h => {z with accounts := Function.update z.accounts u {z.accounts u with key := some h}}
    let left := fun (v : Banks s p) => p.fresh >>= fun h =>
      F (.registered (p.point h),stamp s p z log k (Function.update v u {v u with key := some h}))
    let right := fun h => G (.registered (p.point h),new h)
    refine (distance_congr (p' := pad s p live d z.accounts >>= left)
      (q' := p.fresh >>= right) ?_ ?_).trans_le ?_
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      simp [stamp,step,(key s p live d z hv u).1,opened,Schemes.Roster.register,left]
    · simp [step,opened,Schemes.Roster.register,right,new,sameLaw]
    · refine averaged (pad s p live d z.accounts) p.fresh _ _ _ ?_
      intro h _
      have safe : clean s p live (new h) :=
        Pending.put s p live ok u (a:={z.accounts u with key := some h}) (ok u)
      exact (distance_congr (renew s p live d z u h (fun v =>
        F (.registered (p.point h),stamp s p z log k v))).symm EvalDistEq.rfl).trans_le
        (ih (.registered (p.point h)) (new h) safe run log k)

theorem display (u : Fin p.holders) (i : Fin s.slots) (n : s.Nonce) :
    transition s p live b judge sim d δ F G z log k (.display u i n) := by
  unfold transition
  let saved := {z.journal with trail := z.journal.trail ++ [n]}
  let paid := {saved with displays := z.journal.displays+1}
  let assigned := {z with journal := paid}
  by_cases cap : z.journal.displays ≥ b.shows
  · simp only [stamp,step,cap,↓reduceIte,pure_bind]
    exact ih .unavailable {z with journal := saved} ok run log k
  cases h : available (z.accounts u) with
  | none =>
    refine (distance_congr ?_ ?_).trans_le (ih .unavailable assigned ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      simp [stamp,step,(key s p live d z hv u).2.1,h,cap,assigned,paid,saved]
    · simp [step,h,cap,assigned,paid,saved,sameLaw]
  | some a =>
    cases hc : (z.accounts u).live i with
    | none =>
      refine (distance_congr ?_ ?_).trans_le (ih .unavailable assigned ok run log k)
      · apply EvalDistEq.bind_congr_of_support
        intro v hv
        obtain ⟨t,ht,eq⟩ := preserved s p live d z hv u
        have at_i := Lemmas.Probability.Independent.possible_coord_of_possible_independent
          (Y := fun _ => Cell s) (fun j => slot s live d ((z.accounts u).live j)) ht i
        rw [hc,slot] at at_i
        have e : (v u).live i = none := by rw [eq]; exact eq_of_mem_support_pure _ at_i
        simp [stamp,step,(key s p live d z hv u).2.1,h,cap,e,assigned,paid,saved]
      · simp [step,h,cap,hc,assigned,paid,saved,sameLaw]
    | some row =>
      obtain ⟨q,y⟩ := row
      let applied := fun (t : s.Notice × Table A W) =>
        {z with journal := {paid with
          table := t.2,visits := z.journal.visits ++ [(q,n,z.journal.table)],shown := z.journal.shown ++ [t.1]}}
      let left := fun v => sim.notice q n z.journal.table >>= fun t =>
        F (.shown t.1,stamp s p (applied t) log k v)
      let right := fun t => G (.shown t.1,applied t)
      refine (distance_congr (p' := pad s p live d z.accounts >>= left)
        (q' := sim.notice q n z.journal.table >>= right) ?_ ?_).trans_le ?_
      · apply EvalDistEq.bind_congr_of_support
        intro v hv
        obtain ⟨t,ht,eq⟩ := preserved s p live d z hv u
        have at_i := Lemmas.Probability.Independent.possible_coord_of_possible_independent
          (Y := fun _ => Cell s) (fun j => slot s live d ((z.accounts u).live j)) ht i
        rw [hc,slot,dite_eq_left ((ok u).1 i q y hc).1,support_map] at at_i
        obtain ⟨w,_,hw⟩ := at_i
        have e : (v u).live i = some (q,some w) := by rw [eq]; exact hw.symm
        simp [stamp,step,(key s p live d z hv u).2.1,h,cap,e,paid,saved,Middle.hybrid,left,applied]
      · simp [step,h,cap,hc,right,paid,saved,applied,sameLaw]
      · refine averaged (pad s p live d z.accounts) (sim.notice q n z.journal.table) _ _ _ ?_
        intro t _
        exact ih (.shown t.1) (applied t) ok run log k

end

end CredProofs.Security.Holders.Notices
