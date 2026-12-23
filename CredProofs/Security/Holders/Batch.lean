import CredProofs.Schemes.Multiple
import CredProofs.Lemmas.Probability.Events
import CredProofs.Lemmas.Probability.Refresh

/-! §VII.C, App. D.E. A release scans active slots in order. A cached reply neither charges a call nor adds a row. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Security.Holders.Batch
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)

abbrev Item := Fin s.slots × s.Request × Option s.Credential
abbrev Signed := Fin s.slots × s.Request × s.Credential
abbrev Bank := Account s.slots s.Secret (s.Request × Option s.Credential)
abbrev Response := Answer s p × State s p
abbrev ProgramResult (X : Type) := Option X × State s p

def roster (a : Bank s) : List (Item s) :=
  (List.finRange _).filterMap fun i => (a.live i).map (fun r => (i,r))
def saved (xs : List (Signed s)) : List (Item s) :=
  xs.map fun y => (y.1,y.2.1,some y.2.2)
def sealed (h : s.Secret) (xs : List (Signed s)) : Bank s :=
  ⟨some h,some (saved s xs.reverse),fun _ => none⟩
def charge (j : s.Journal) (xs : List (Signed s)) :=
  {j with corrupt := j.corrupt + xs.length, entitled := j.entitled ++ xs.map (fun y : Signed s => y.2.1)}
def settle (z : State s p) (u : Fin p.holders) (h : s.Secret)
    (j : s.Journal) (xs : List (Signed s)) : Response s p :=
  (.released h xs.reverse,
    {z with journal := charge s j xs, accounts := Function.update z.accounts u (sealed s h xs)})
def finish (z : State s p) (u : Fin p.holders) (h : s.Secret)
    (res : Option (List (Signed s)) × s.Journal) : Response s p :=
  match res.1 with
  | none => (.unavailable,{z with journal := res.2})
  | some xs => settle s p z u h res.2 xs

theorem filled (j : s.Journal) (xs : List (Signed s)) :
    fill s live j (saved s xs) = pure (some xs,j) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [saved,List.map_cons]
    simp only [fill,pure_bind]
    rw [show List.map _ ys = saved s ys from rfl,ih,pure_bind]
    rfl

variable (z : State s p) (u : Fin p.holders) (h : s.Secret)

theorem no_key (key : (z.accounts u).key = none) :
    release s p live b z u = pure (.unavailable,z) := by
  simp [release,drain,key]

theorem cached (key : (z.accounts u).key = some h) (xs : List (Signed s))
    (ok : (z.accounts u).cached = some (saved s xs)) :
    release s p live b z u = pure (.released h xs,z) := by
  have E : (saved s xs).reverse = saved s xs.reverse := List.map_reverse.symm
  simp only [release,drain,key,ok,E,filled,pure_bind]
  simp

theorem denied (key : (z.accounts u).key = some h) (open_ : (z.accounts u).cached = none)
    (low : b.corrupt - z.journal.corrupt < (roster s (z.accounts u)).length) :
    release s p live b z u = pure (.unavailable,z) := by
  unfold roster at low
  simp only [release,drain,key,open_,gt_iff_lt,low,↓reduceIte]

theorem granted (key : (z.accounts u).key = some h) (open_ : (z.accounts u).cached = none)
    (room : (roster s (z.accounts u)).length ≤ b.corrupt - z.journal.corrupt) :
    release s p live b z u =
      finish s p z u h <$> fill s live z.journal (roster s (z.accounts u)) := by
  have no := Nat.not_lt_of_le room
  unfold roster at no
  simp only [release,drain,key,open_,gt_iff_lt,no,↓reduceIte,List.reverse_reverse]
  rw [map_eq_bind_pure_comp]
  congr 1
  funext y
  rcases y with ⟨_|xs,j⟩
  · rfl
  · rfl

end

end CredProofs.Security.Holders.Batch
