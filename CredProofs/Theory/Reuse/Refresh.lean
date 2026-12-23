import CredProofs.Theory.Composition.Privacy

/-! App. E. Refresh an opening at every selected position where the values agree. The public commitment parameters are kept. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Theory.Reuse.Refresh
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance Lemmas.Probability.Independent
open CredProofs.Theory.Composition.Privacy
variable (c : Commitment) {N : Nat} (keep : Fin N → Bool) (pad : c.Coin)

abbrev Panel (c : Commitment) (N : Nat) := c.Parameter × (Fin N → c.Word × c.Coin)

def mark (u : c.Parameter) (j : Fin N) (m : c.Message) (r : c.Coin) : c.Word × c.Coin :=
  (c.commit u m r, if keep j then r else pad)

def record (u : c.Parameter) (a : Fin N → c.Message) (ρ : Fin N → c.Coin) :
    Fin N → c.Word × c.Coin :=
  fun i => mark c keep pad u i (a i) (ρ i)

def records (a : Fin N → c.Message) : Law (Panel c N) := do
  let u ← c.setup
  return (u,record c keep pad u a (← c.tape N))

def renew (i : Fin N) (m : c.Message) (z : Panel c N) : ProbComp (Panel c N) :=
  (fun r => (z.1,Function.update z.2 i (c.commit z.1 m r,r))) <$> c.fresh

theorem refresh_update (a : Fin N → c.Message) (i : Fin N) (u : c.Parameter) (t : Fin N → c.Coin) (r : c.Coin) :
    Function.update (record c keep pad u a t) i (c.commit u (a i) r,r) =
      record c (Function.update keep i true) pad u a (Function.update t i r) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,record,mark,ite_true]
  · simp only [Function.update_of_ne h,record,mark]

theorem refreshed (a : Fin N → c.Message) (i : Fin N) :
    (records c keep pad a >>= renew c i (a i)) =ᵈ
      records c (Function.update keep i true) pad a := by
  simp only [records,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def,renew]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  have h := (resample (S := fun _ : Fin N => c.Coin)
    (fun _ => c.fresh) i).map
      (fun r => (u,record c (Function.update keep i true) pad u a r))
  simpa only [refresh_update c keep pad a i,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind,tape_eq_independent] using h

theorem refresh_cost (a b : Fin N → c.Message) (i : Fin N) (eq : a i = b i) :
    distance (records c (Function.update keep i true) pad a)
      (records c (Function.update keep i true) pad b) ≤
    distance (records c keep pad a) (records c keep pad b) := by
  refine (distance_congr (refreshed c keep pad a i).symm
    (refreshed c keep pad b i).symm).trans_le ?_
  rw [eq]
  exact distance_bind_le_of_common_kernel _ _ _


/-- The observer sees the common parameters and all commitments. -/
def shownVector (a : Fin N → c.Message) : ProbComp (c.Parameter × (Fin N → c.Word)) :=
  do
    let u ← c.setup
    let ρ ← c.tape N
    return (u, fun i => c.commit u (a i) (ρ i))

theorem noRecord (a : Fin N → c.Message) :
    records c (fun _ => false) pad a =
      (fun z => (z.1,fun j => (z.2 j,pad))) <$> shownVector c a := by
  simp only [records,shownVector,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def]
  rfl

theorem forgetRecord (a : Fin N → c.Message) :
    (fun z => (z.1,fun j => (z.2 j).1)) <$> records c keep pad a =
      shownVector c a := by
  simp only [records,shownVector,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def]
  rfl

theorem liftRecords (a b : Fin N → c.Message) (agree : ∀ i, keep i = true → a i = b i) :
    distance (records c keep pad a) (records c keep pad b) ≤
      distance (shownVector c a) (shownVector c b) := by
  let sel := fun (s : Finset (Fin N)) (j : Fin N) => if j ∈ s then keep j else false
  have H (s : Finset (Fin N)) :
      distance (records c (sel s) pad a) (records c (sel s) pad b) ≤
        distance (shownVector c a) (shownVector c b) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : sel ∅ = fun _ => false := by funext j; simp [sel]
      rw [e,noRecord,noRecord]
      exact distance_map _ _ _
    | @insert i s hi ih =>
      have eq : sel (insert i s) = Function.update (sel s) i (keep i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [sel]
        · simp [sel,h]
      rw [eq]
      cases ci : keep i with
      | true => exact (refresh_cost c (sel s) pad a b i (agree i ci)).trans ih
      | false =>
        have same : Function.update (sel s) i false = sel s := by
          have e : sel s i = false := by simp [sel,hi]
          rw [← e,Function.update_eq_self]
        rw [same]
        exact ih
  simpa [sel] using H Finset.univ

end CredProofs.Theory.Reuse.Refresh
