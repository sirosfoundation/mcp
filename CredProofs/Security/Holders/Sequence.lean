import CredProofs.Security.Holders.Update

/-! §VII.C. Reveal all active credentials in exactly the slot order used by the issuer. No sampling with replacement. -/
namespace CredProofs.Security.Holders.Sequence
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)

open Batch Funding Pending
variable {Z : Type} (d : Draw s live)

def select (t : Slots s) (is : List (Fin s.slots)) : List (Item s) :=
  is.filterMap fun i => (t i).map (fun r => (i,r))

def sample : List (Item s) → Law (List (Signed s))
  | [] => pure []
  | (i,q,_)::xs => if h : live.allowed q = true then do
      let w ← d q h
      let t ← sample xs
      return (i,q,w)::t
    else pure []

theorem length (xs : List (Item s)) (ok : pending s live xs) (ys : List (Signed s))
    (hy : possible (sample s live d xs) ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [possible,sample] at hy; subst ys; rfl
  | cons u us ih =>
    obtain ⟨i,q,a⟩ := u
    have ad : live.allowed q = true := (ok _ List.mem_cons_self).1
    simp only [possible,sample,ad,↓reduceDIte,mem_support_bind_iff,mem_support_pure_iff] at hy
    obtain ⟨_,_,t,ht,rfl⟩ := hy
    rw [List.length_cons,List.length_cons,ih (fun u h => ok u (List.mem_cons_of_mem _ h)) _ ht]

theorem outside (is : List (Fin s.slots)) (i : Fin s.slots) (h : i ∉ is) (v : Cell s)
    (t : Slots s) : select s (Function.update t i v) is = select s t is := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    rw [List.mem_cons,not_or] at h
    obtain ⟨ne,absent⟩ := h
    have e := ih absent
    unfold select at *
    rw [List.filterMap_cons,List.filterMap_cons,Function.update_of_ne (Ne.symm ne),e]

theorem joint (a : Bank s) (ok : inactive s live a) (is : List (Fin s.slots))
    (uniq : is.Nodup) (f : List (Item s) → Law Z) :
    (load s live d a.live >>= fun t => f (select s t is)) =ᵈ
      (sample s live d (select s a.live is) >>= fun ys => f (saved s ys)) := by
  induction is generalizing f with
  | nil =>
    simp only [select,List.filterMap_nil,sample,pure_bind]
    exact EvalDistEq.bind_const _ _
  | cons i is ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp uniq
    have E := Pending.change s live d a.live i (a.live i)
      (fun t => f (select s t (i::is)))
    rw [Function.update_eq_self] at E
    refine E.trans ?_
    have step (v : Cell s) (t : Slots s) :
        select s (Function.update t i v) (i::is) =
        match v with
        | none => select s t is
        | some y => (i,y)::select s t is := by
      cases v <;> simp only [select,List.filterMap_cons,Function.update_self,Option.map_none,Option.map_some]
      · exact outside s is i absent _ _
      · rw [show List.filterMap _ is = _ from outside s is i absent _ _]; rfl
    simp only [step]
    cases e : a.live i with
    | none =>
      have skip : select s a.live (i::is) = select s a.live is := by simp [select,e]
      rw [skip,slot,pure_bind]
      exact ih uniq f
    | some row =>
      obtain ⟨q,y⟩ := row
      have take : select s a.live (i::is) = (i,q,y)::select s a.live is := by simp [select,e]
      have ad := (ok.1 i q y e).1
      simp only [take,slot,ad,↓reduceDIte,bind_map_left,sample,bind_assoc,pure_bind]
      apply EvalDistEq.bind_right
      intro w
      exact ih uniq (fun xs => f ((i,q,some w)::xs))

theorem all (a : Bank s) (ok : inactive s live a) (f : List (Item s) → Law Z) :
    (load s live d a.live >>= fun t => f (roster s {a with live := t})) =ᵈ
      (sample s live d (roster s a) >>= fun ys => f (saved s ys)) :=
  joint s live d a ok _ (List.nodup_finRange _) f

theorem supported (a : Bank s) (ok : inactive s live a) (t : Slots s) (ht : possible (load s live d a.live) t) :
    ∃ ys, roster s {a with live := t} = saved s ys ∧ ys.length = (roster s a).length := by
  have E := all s live d a ok (pure : List (Item s) → Law _)
  have he : possible (sample s live d (roster s a) >>= fun ys => pure (saved s ys))
      (roster s {a with live := t}) := by
    rw [possible,← support_eq_of_evalDistEq E,mem_support_bind_iff]
    exact ⟨t,ht,by simp⟩
  rw [possible,mem_support_bind_iff] at he
  obtain ⟨ys,hy,h⟩ := he
  exact ⟨ys,eq_of_mem_support_pure _ h,length s live d _ (ready s live ok) ys hy⟩

end

end CredProofs.Security.Holders.Sequence
