import CredProofs.Security.Concrete.PublicTrial
import CredProofs.Lemmas.Probability.Rate

/-! App. D.C. Stop before executing a rerun with no budget left. Exhaustion differs from a completed incompatible search. The remaining counter is shared by all roles, including zero-cost searches. -/
namespace CredProofs.Security.Concrete.BudgetedSearch
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay
noncomputable section
open scoped Classical
variable {A W : Type} {o : Oracle A W}
    (r : Replay A W o) (sh : W → Law (List W))

def mask {X : Type} (number : X → Nat) (budget : Nat) (x : X) :=
  if number x ≤ budget then some x else none

def seek (x : r.Context) (w : r.Words) (i : Fin r.M) (j : Fin (r.q+r.M)) :
    List W → Nat → Option r.Attempt
  | [],_ => some (none,0)
  | _::_,0 => none
  | v::tail,t+1 =>
    let z := r.run x (Function.update w j v)
    if r.location z i = some j ∧ r.checked x z i then
      some (if r.compatible i (w j) v then some z else none,1)
    else (seek x w i j tail t).map fun a => (a.1,a.2+1)

theorem seek_eq (x : r.Context) (w : r.Words) (i : Fin r.M) (j : Fin (r.q+r.M))
    (xs : List W) (t : Nat) :
    seek r x w i j xs t = mask Prod.snd t (r.search x w i j xs) := by
  induction xs generalizing t with
  | nil => simp [seek,mask,search]
  | cons v xs ih =>
    cases t with
    | zero =>
      rw [seek,search]
      split <;> simp [mask]
    | succ t =>
      rw [seek,search]
      dsimp only
      split
      · simp [mask]
      · rw [ih]
        simp only [mask,Nat.succ_le_succ_iff]
        split <;> rfl

def step (x : r.Context) (w : r.Words) (i : Fin r.M) (t : Nat) :
    Law (Option r.Attempt) := do
  let y := r.run x w
  if ¬ r.accepts x y then return some (none,0)
  if x.1.table (r.address y.1 i) ≠ none then return some (none,0)
  let some j := r.location y i | return some (none,0)
  return seek r x w i j (← sh (w j)) t

theorem step_eq (x : r.Context) (w : r.Words) (i : Fin r.M) (t : Nat) :
    step r sh x w i t = mask Prod.snd t <$> r.find sh x w i := by
  simp only [step,Replay.find]
  by_cases a : r.accepts x (r.run x w)
  · by_cases b : x.1.table (r.address (r.run x w).1 i) = none
    · simp only [a,b,not_true_eq_false,ne_eq,ite_false]
      cases r.location (r.run x w) i with
      | none => simp [mask]
      | some j => simp only [map_bind,map_pure,seek_eq]
    · simp [a,b,mask]
  · simp [a,mask]

variable {X : Type}
def count {n : Nat} (u : Fin n → X × Nat) := (List.ofFn fun i => (u i).2).sum

def allocate : (n : Nat) → (Fin n → Nat → Law (Option (X × Nat))) →
    Nat → Law (Option (Fin n → X × Nat))
  | 0,_,_ => pure (some (fun i => Fin.elim0 i))
  | n+1,run,t => do
    let some a ← run 0 t | return none
    let v ← allocate n (fun i => run i.succ) (t-a.2)
    return v.map (Fin.cases (motive := fun _ => X × Nat) a)

theorem allocate_eq (n : Nat) (f : Fin n → Law (X × Nat)) (t : Nat) :
    allocate n (fun i k => mask Prod.snd k <$> f i) t =ᵈ
      mask count t <$> independent n (X:=fun _ => X × Nat) f := by
  induction n generalizing t with
  | zero => simp [allocate,independent,mask,count]
  | succ n ih =>
    simp only [allocate,bind_map_left,independent,map_bind,map_pure]
    apply EvalDistEq.bind_right
    intro a
    let F := fun i : Fin n => f i.succ
    let b := independent n (X:=fun _ => X × Nat) F
    have eq (u : Fin n → X × Nat) :
        count (Fin.cases (motive:= fun _ => X × Nat) a u) = a.2 + count u := by
      simp [count,List.ofFn_succ]
    by_cases h : a.2 ≤ t
    · rw [mask,ite_eq_left h]
      refine ((ih F (t-a.2)).bind_left _).trans ?_
      rw [bind_map_left]
      apply EvalDistEq.bind_right
      intro u
      simp only [mask,eq,show count u ≤ t-a.2 ↔ a.2 + count u ≤ t by omega]
      split <;> exact EvalDistEq.rfl
    · rw [mask,ite_eq_right h]
      refine EvalDistEq.trans (EvalDistEq.bind_const b _).symm ?_
      apply EvalDistEq.bind_right
      intro u
      rw [mask,eq,ite_eq_right (by omega)]

def stopped (t : Nat) := do
  let x ← r.contexts
  let w ← ProbComp.sampleIID (r.q+r.M) o.fresh
  let a ← allocate r.M (step r sh x w) t
  return ((x,r.run x w),a,1 + (a.map count).getD t)

theorem prefix_law (t : Nat) :
    stopped r sh t =ᵈ (fun z : r.Trial =>
      (z.1, if decide (count z.2 ≤ t) then some z.2 else none, 1 + min t (count z.2))) <$>
      r.trials sh := by
  simp only [stopped,trials,map_bind,map_pure]
  apply EvalDistEq.bind_right
  intro x
  apply EvalDistEq.bind_right
  intro w
  rw [show step r sh x w = fun i k => mask Prod.snd k <$> r.find sh x w i from
    funext fun i => funext (step_eq r sh x w i)]
  refine ((allocate_eq _ (r.find sh x w) t).bind_left _).trans ?_
  rw [bind_map_left]
  apply EvalDistEq.bind_right
  intro v
  by_cases h : count v ≤ t
  · simp [mask,h]
  · simp [mask,h,min_eq_left (le_of_not_ge h)]
theorem capped_event (t : Nat) (E : r.Trial → Prop) :
    probability (stopped r sh t) (fun z => ∃ a, z.2.1 = some a ∧ E (z.1,a)) =
      probability (r.trials sh) (fun z => decide (count z.2 ≤ t) ∧ E z) := by
  refine ((prefix_law r sh t).prEvent_eq _).trans ?_
  rw [prEvent_map]
  apply Lemmas.Probability.Rate.pointwise
  intro z _
  by_cases h : count z.2 ≤ t <;> simp [h]

theorem cap (t : Nat) :
    ∀ z, possible (stopped r sh t) z → z.2.2 ≤ t+1 := by
  intro z hz
  have hc := (prefix_law r sh t).prEvent_eq (· = z)
  have pos := (prEvent_pos_iff (stopped r sh t) (· = z)).mpr ⟨z,hz,rfl⟩
  rw [hc,prEvent_map] at pos
  obtain ⟨a,_,rfl⟩ := (prEvent_pos_iff _ _).mp pos
  change 1 + min t (count a.2) ≤ t + 1
  omega
end

end CredProofs.Security.Concrete.BudgetedSearch
