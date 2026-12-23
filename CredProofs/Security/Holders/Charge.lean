import CredProofs.Security.Holders.Sequence

/-! §VII.D. Replace an ordered batch one draw at a time. Stop on the first refusal and keep every earlier success. -/
namespace CredProofs.Security.Holders.Charge
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)

open Batch Funding Pending Sequence
variable {Z : Type} (d : Draw s live) (δ : Cost) (law : splitLaw s live sim d δ)

abbrev Outcome := Option (List (Signed s)) × s.Journal

def posted (j : s.Journal) (ys : List (Signed s)) : s.Journal :=
  {j with
    calls := j.calls + ys.length, successes := j.successes ++ ys.map (fun v => v.2.1)}

def more (j : s.Journal) (q : s.Request) :=
  {j with calls := j.calls + 1, successes := j.successes ++ [q]}

theorem posted_cons (j : s.Journal) (i : Fin s.slots) (q : s.Request)
    (w : s.Credential) (ys : List (Signed s)) :
    posted s j ((i,q,w)::ys) = posted s (more s j q) ys := by
  simp [posted,more,Nat.add_assoc,add_comm 1]

def fullBatch (j : s.Journal) (xs : List (Item s)) : Law (Outcome s) :=
  (fun ys => (some ys,posted s j ys)) <$> sample s live d xs

def runTail (j : s.Journal) (i : Fin s.slots) (q : s.Request) (tail : Law (Outcome s)) :
    Option s.Credential → Law (Outcome s)
  | none => pure (none,{j with calls := j.calls+1,stopped := true})
  | some w => do
    let (a,t) ← tail
    return (a.map (fun ys => (i,q,w)::ys),t)

theorem real (j : s.Journal) (i : Fin s.slots) (q : s.Request) (xs : List (Item s)) :
    fill s live j ((i,q,none)::xs) =
    live.sign q >>= runTail s j i q (fill s live (more s j q) xs) := by
  simp only [fill,call,bind_assoc,pure_bind]
  congr 1
  funext w
  cases w <;> rfl

theorem ideal (j : s.Journal) (i : Fin s.slots) (q : s.Request) (a : live.allowed q = true)
    (xs : List (Item s)) : fullBatch s live d j ((i,q,none)::xs) =
    (some <$> d q a) >>= runTail s j i q (fullBatch s live d (more s j q) xs) := by
  simp only [fullBatch,sample,a,↓reduceDIte,map_bind,map_pure,bind_map_left,runTail,posted_cons]
  simp [map_eq_bind_pure_comp]

include law in
theorem fee (xs : List (Item s)) (ok : pending s live xs) (j : s.Journal) :
    distance (fullBatch s live d j xs) (fill s live j xs) ≤ (xs.length : Cost) * δ := by
  induction xs generalizing j with
  | nil => simp [fullBatch,sample,fill,posted,distance_self]
  | cons x xs ih =>
    obtain ⟨i,q,a⟩ := x
    obtain ⟨ad,e⟩ := ok _ List.mem_cons_self
    change a = none at e
    subst a
    have h := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)) (more s j q)
    rw [ideal s live d j i q ad,real,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine distance_bind_le_add_of_uniform_bound _ _ _ _ (law q ad).2 ?_
    rintro (_|w)
    · rw [runTail,runTail,distance_self]; exact zero_le
    · simp only [runTail]
      exact (distance_bind_le_of_common_kernel _ _ _).trans h

end

end CredProofs.Security.Holders.Charge
