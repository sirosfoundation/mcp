import CredProofs.Security.Holders.Pending

/-! §VII.C. Refreshing a single holder or slot preserves all other pending draws. -/
namespace CredProofs.Security.Holders.Update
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

variable {v : Banks s p}

theorem preserved (hv : possible (pad s p live d z.accounts) v) (u : Fin p.holders) :
    ∃ t, possible (load s live d (z.accounts u).live) t ∧
      v u = {z.accounts u with live := t} := by
  have hu : possible (build s live d (z.accounts u)) (v u) :=
    Lemmas.Probability.Independent.possible_coord_of_possible_independent (Y := fun _ => Bank s)
      (fun j => build s live d (z.accounts j)) hv u
  rw [possible,build,support_map] at hu
  obtain ⟨t,ht,eq⟩ := hu
  exact ⟨t,ht,eq.symm⟩

theorem key (hv : possible (pad s p live d z.accounts) v) (u : Fin p.holders) :
    (v u).key = (z.accounts u).key ∧ available (v u) = available (z.accounts u) ∧
    (v u).cached = (z.accounts u).cached := by
  obtain ⟨_,_,e⟩ := preserved s p live d z hv u
  rw [e]; exact ⟨rfl,rfl,rfl⟩

theorem renew (u : Fin p.holders) (h : s.Secret) (f : Banks s p → Law Z) :
    (pad s p live d (Function.update z.accounts u {z.accounts u with key := some h}) >>= f) =ᵈ
      (do let w ← pad s p live d z.accounts
          f (Function.update w u {w u with key := some h})) := by
  refine (Pending.update s p live d _ _ _ _).trans ?_
  refine EvalDistEq.trans ?_ (pull s p live d z.accounts u _).symm
  simp only [Function.update_self,Function.update_idem]
  exact EvalDistEq.rfl

def addSlot (v : Banks s p) (u : Fin p.holders) (i : Fin s.slots) (y : Cell s) :=
  Function.update v u {v u with live := Function.update (v u).live i y}

theorem insert (u : Fin p.holders) (i : Fin s.slots) (q : s.Request) (a : live.allowed q = true)
    (f : Banks s p → Law Z) :
    (pad s p live d (addSlot s p z.accounts u i (some (q,none))) >>= f) =ᵈ
      (do let y ← d q a
          let w ← pad s p live d z.accounts
          f (addSlot s p w u i (some (q,some y)))) := by
  unfold addSlot
  refine (Pending.update s p live d _ _ _ _).trans ?_
  refine (Pending.change s live d (z.accounts u).live i (some (q,none)) _).trans ?_
  simp only [slot,a,↓reduceDIte,bind_map_left]
  refine EvalDistEq.bind_right _ fun y => ?_
  refine EvalDistEq.trans ?_ (pull s p live d z.accounts u _).symm
  simp only [Function.update_self,Function.update_idem]
  exact EvalDistEq.rfl

include ok in
theorem consistent (u : Fin p.holders) (i : Fin s.slots) (q : s.Request)
    (a : live.allowed q = true) :
    ∀ v, inactive s live (addSlot s p z.accounts u i (some (q,none)) v) := by
  refine Pending.put s p live ok u ⟨?_,(ok u).2⟩
  intro j w r e
  by_cases same : j = i
  · simp only [same,Function.update_self,Option.some.injEq,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    exact ⟨a,rfl⟩
  exact (ok u).1 j w r (by simpa only [Function.update_of_ne same] using e)

end

end CredProofs.Security.Holders.Update
