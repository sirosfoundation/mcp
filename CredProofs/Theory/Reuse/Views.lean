import CredProofs.Paper.Generic.Transfer
import CredProofs.Paper.Generic.Privacy
import CredProofs.Theory.Composition.Privacy

/-! §VI.B and App. E. Keep every predicate parameter, response and refusal. Delay only the independent core coins. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Theory.Reuse.Views
open OracleComp ENNReal Model Model.Installation Primitives

open CredProofs.Theory.Composition Lemmas.Probability.Distance
variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (s : Installation f a)

abbrev Parts (f : Family c L N) (ms : f.Members) := f.Parameters ms × f.Answers ms

def shown {ms : f.Members} (u : c.Parameter) (C : Fin N → c.Word)
    (r : Parts f ms) : f.Retained ms := (u,C,r)

def putCore (z : f.Retained s.members) (h : s.core.View) : s.View :=
  ((z.1,h.1,z.2.2.1),z.2.1,h.2,z.2.2.2)

variable (x : Statement f I) (w : Witness f a)

def predicates (u : c.Parameter) (ρ : Fin N → c.Coin) : Law (Parts f s.members) :=
  f.view s.members u (x.2,commitments u x.2 w.messages ρ) (familyWitness x.2 w ρ)

def actual (u : c.Parameter) (ρ : Fin N → c.Coin) : Law s.core.View :=
  s.core.real u (coreInput x (commitments u x.2 w.messages ρ)) (coreWitness w ρ)

def paired (head : c.Parameter → (Fin N → c.Coin) → Law s.core.View) : Law s.View := do
  let u ← c.setup
  let ρ ← c.tape N
  let r ← predicates s x w u ρ
  let h ← head u ρ
  return putCore s (shown (f := f) (ms := s.members) u (commitments u x.2 w.messages ρ) r) h

theorem real_paired : s.real x w =ᵈ paired s x w (actual s x w) := by
  apply (Completeness.real_view_same_law_as_prepared_view s x w).trans
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine EvalDistEq.bind_right (c.tape N) fun ρ => ?_
  exact EvalDistEq.bind_bind_swap (actual s x w u ρ) (predicates s x w u ρ)
    (fun h r => pure ((u,h.1,r.1),commitments u x.2 w.messages ρ,h.2,r.2))

theorem kept_real :
    (s.retain <$> s.real x w) =ᵈ (do
      let u ← c.setup
      let ρ ← c.tape N
      let r ← predicates s x w u ρ
      return shown (f := f) (ms := s.members) u (commitments u x.2 w.messages ρ) r) := by
  apply ((real_paired s x w).map s.retain).trans
  simp only [paired,map_bind,map_pure,retain,putCore]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine EvalDistEq.bind_right (c.tape N) fun ρ => ?_
  exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _

variable (d : c.Message) (head : s.core.Simulator) (rest : f.Simulator s.members)

theorem kept_dummy :
    (s.retain <$> s.simulated (s.dummy d head rest) x) =ᵈ (do
      let u ← c.setup
      let ρ ← c.tape N
      let C := fun i => c.commit u d (ρ i)
      let r ← f.simulation s.members rest u (x.2,C)
      return shown (f := f) (ms := s.members) u C r) := by
  apply ((Privacy.dummy_law s d head rest x).map s.retain).trans
  simp only [Privacy.publicProofs,map_bind,map_pure,retain]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine EvalDistEq.bind_right (c.tape N) fun ρ => ?_
  exact EvalDistEq.bind_const _ _

theorem restore_at (z : f.Retained s.members) :
    s.restore head x z = do
      let h ← s.core.simulated head z.1 (coreInput x z.2.1)
      return putCore s z h := by
  simp only [restore,System.simulated,putCore,bind_assoc,pure_bind]

theorem reconstructs_dummy : Paper.Lem.restoreDummy := by
  intro c I L N f a s d head rest x
  apply (Privacy.dummy_law s d head rest x).trans
  apply EvalDistEq.trans _ (((kept_dummy s x d head rest).bind_left (s.restore head x)).symm)
  simp only [bind_assoc,pure_bind,restore_at]
  refine EvalDistEq.bind_right c.setup fun u => ?_
  refine EvalDistEq.bind_right (c.tape N) fun ρ => ?_
  let C := fun i => c.commit u d (ρ i)
  exact EvalDistEq.bind_bind_swap (s.core.simulated head u (coreInput x C))
    (f.simulation s.members rest u (x.2,C)) (fun h r => pure ((u,h.1,r.1),C,h.2,r.2))

theorem restore_real (k : a.Key) (ok : s.eligible k x w) {δ : Cost} (hc : s.corePrivate head δ) :
    distance (s.real x w) ((s.retain <$> s.real x w) >>= s.restore head x) ≤ δ := by
  have H := (kept_real s x w).bind_left (s.restore head x)
  apply (distance_congr (real_paired s x w) H).trans_le
  simp only [paired,bind_assoc,pure_bind,restore_at]
  refine distance_bind_le_on_support c.setup _ _ fun u hu => ?_
  refine distance_bind_le_on_support (c.tape N) _ _ fun ρ _ => ?_
  refine distance_bind_le_on_support (predicates s x w u ρ) _ _ fun r _ => ?_
  let C := commitments u x.2 w.messages ρ
  let z : f.Retained s.members := (u,C,r)
  have localBound := hc k u _ _ hu ok.1.1 (Openings.local_relations_of_eligible s k x w ok u ρ).1
  simpa only [map_eq_bind_pure_comp, Function.comp_def, actual, shown, z, C] using
    (distance_map (putCore s z) _ _).trans localBound

end CredProofs.Theory.Reuse.Views
