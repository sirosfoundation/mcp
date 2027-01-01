import CredProofs.Theory.Oracle.Extension.Example
import CredProofs.Theory.Oracle.Original

/-! Compare the actual optional partner on the very same accepted centre,
then the unconditional miss probabilities. Neither statement conditions
the two experiments on separate events. -/
namespace CredProofs.ReplayExtension.Example
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section

open Lemmas.Probability.Independent Lemmas.Probability.Bind

theorem unequal (w : Fin 2 → Bool) (hw : w 0 = false) :
    X.accepts x (X.run x w) ∧ Y.accepts x (Y.run x (cut w)) ∧
    probability (X.find sh x w 0) (fun a => a.1 = none) = 1 ∧
    probability (Y.find sh x (cut w) 0) (fun a => a.1 = none) = 0 := by
  refine ⟨(accepts w).mpr hw,prior _,?_⟩
  rw [first w hw,early]
  simp [probability]

abbrev oldMiss (gate : Unit → List Unit → Unit → Prop) : Y.Trial → Prop :=
  failure g (project id d) (pure init) (pure ()) o gate
abbrev newMiss (gate : Unit → List Unit → Unit → Prop) : X.Trial → Prop :=
  failure f d (pure init) (pure ()) o gate
abbrev added : X.Trial → Prop := lost f d (pure init) (pure ()) o
abbrev conflict : X.Trial → Prop := clash f d (pure init) (pure ()) o link

theorem oldZero (gate : Unit → List Unit → Unit → Prop) (hg : gate () [()] ()) :
    probability (Y.trials sh) (oldMiss gate) = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz
  have ctx : Y.contexts = pure x := by simp only [Replay.contexts,Y,fixed,project,d,pure_bind]
  simp only [Replay.trials,ctx,pure_bind,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨w,_,v,hv,rfl⟩ := hz
  have a := possible_coord_of_possible_independent _ hv (0 : Fin 1)
  rw [early,mem_support_pure_iff] at a
  intro miss
  apply miss.2
  let ws := peers g (project id d) (pure init) (pure ()) o (Y.run x w) v
  have avail : ws = fun _ => some () := by
    funext j
    have ej : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change (do
      let u ← (Y.run x w).2.2 0
      let t ← (v 0).1
      let b ← t.2.2 0
      nextPacket (.inr () : A ⊕ Unit) u (.inr t.1) b) = some ()
    rw [a,atY]
    rfl
  refine ⟨(),?_,(),hg,trivial⟩
  change assemble g () ws = some ()
  rw [avail]
  exact all g () (fun _ => ())

abbrev good (z : X.Trial) := X.accepts z.1.1 z.1.2

theorem facts (gate : Unit → List Unit → Unit → Prop) (z : X.Trial)
    (hz : possible (X.trials sh) z) (ok : good z) :
    newMiss gate z ∧ ¬ added z ∧ ¬ conflict z := by
  have ctx : X.contexts = pure x := by simp only [Replay.contexts,X,fixed,d,pure_bind]
  simp only [possible,Replay.trials,ctx,pure_bind,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨w,_,v,hv,rfl⟩ := hz
  have hw := (accepts w).mp ok
  have a := possible_coord_of_possible_independent _ hv (0 : Fin 2)
  have b := possible_coord_of_possible_independent _ hv (1 : Fin 2)
  rw [first w hw,mem_support_pure_iff] at a
  rw [another w hw,mem_support_pure_iff] at b
  let ws := peers f d (pure init) (pure ()) o (X.run x w) v
  have no : ws 0 = none := by
    change (do
      let u ← (X.run x w).2.2 0
      let t ← (v 0).1
      let b ← t.2.2 0
      nextPacket (.inr () : A ⊕ Unit) u (.inr t.1) b) = none
    rw [a,atX]
    rfl
  refine ⟨⟨ok,?_⟩,?_,?_⟩
  · rintro ⟨e,he,_⟩
    change assemble f () ws = some e at he
    unfold assemble at he
    split at he
    · rename_i allHere
      have hh := allHere 0
      rw [no] at hh
      contradiction
    · contradiction
  · intro l
    apply l.2
    let u := Function.update w (1:Fin 2) (!w 1)
    refine ⟨X.run x u,congrArg Prod.fst b,ok.2 (1:Fin 2),?_,rfl,rfl,w 1,u 1,atX w 1,atX u 1,?_⟩
    · exact (checked u 1).mpr (by simp)
    · change w 1 ≠ u 1
      simp [u]
  · rintro ⟨_,_,_,h⟩
    exact h

theorem half : probability (X.trials sh) good = (2 : Cost)⁻¹ := by
  have h := (Theory.Oracle.Original.marginal X sh).prEvent_eq
    (fun z => X.accepts z.1 z.2)
  rw [prEvent_map] at h
  unfold probability good
  rw [h]
  have ctx : X.contexts = pure x := by simp only [Replay.contexts,X,fixed,d,pure_bind]
  simp only [Replay.original,ctx,pure_bind,ProbComp.sampleIID,draws]
  change probability ((fun w => (x,X.run x w)) <$> independent 2 (X := fun _ => Bool)
    (fun _ => o.fresh)) (fun z => X.accepts z.1 z.2) = _
  unfold probability
  rw [prEvent_map]
  simp only [accepts]
  have eq := (coordinate_law (n:=2) (Y:=fun _ => Bool) (fun _ => o.fresh) 0).prEvent_eq
    (· = false)
  rw [prEvent_map] at eq
  exact eq.trans (Theory.Reuse.Coins.fair_at false)

theorem amounts (gate : Unit → List Unit → Unit → Prop) (hg : gate () [()] ()) :
    probability (Y.trials sh) (oldMiss gate) = 0 ∧
    probability (X.trials sh) (newMiss gate) = (2 : Cost)⁻¹ ∧
    probability (X.trials sh) added = 0 ∧ probability (X.trials sh) conflict = 0 := by
  refine ⟨oldZero _ hg,?_,?_,?_⟩
  · rw [← half]
    exact le_antisymm (prob_mono _ fun _ _ h => h.1)
      (prob_mono _ fun z hz h => (facts gate z hz h).1)
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz l =>
      (facts gate z hz l.1).2.1 l
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz c =>
      (facts gate z hz c.1).2.2 c

theorem strict (gate : Unit → List Unit → Unit → Prop) (hg : gate () [()] ()) :
    probability (Y.trials sh) (oldMiss gate) + probability (X.trials sh) added +
      probability (X.trials sh) conflict < probability (X.trials sh) (newMiss gate) := by
  obtain ⟨l,r,a,b⟩ := amounts gate hg
  rw [l,r,a,b]
  norm_num

def zero (_ : Unit) (_ : List Unit) (_ _ : Unit) : Prop := False
abbrev fullReader := reader f d (pure init) (pure ()) o zero zero
abbrev priorReader := reader g (project id d) (pure init) (pure ()) o zero zero

/-- Both exact event-cost bounds fail. The two clients are literally the
same null-query program, admitted here by equality with that program. -/
theorem c3 :
    (project id d = d ∧ X.q = 0 ∧ Y.q = 0) ∧
    Y.miss priorReader sh + probability (X.trials sh) added +
      probability (X.trials sh) conflict < X.miss fullReader sh ∧
    (let openGate := fun (_ : Unit) (_ : List Unit) (_ : Unit) => True
     probability (Y.trials sh) (oldMiss openGate) + probability (X.trials sh) added +
       probability (X.trials sh) conflict < probability (X.trials sh) (newMiss openGate)) :=
  ⟨⟨rfl,rfl,rfl⟩,strict logGate (by simp [logGate]),strict _ trivial⟩

end
end CredProofs.ReplayExtension.Example
