import CredProofs.Theory.Append.Assembly

/-! §IV.E. Route B with the earlier opening-preserving reader. All the
probabilities below score the unfiltered extended submission. -/
namespace CredProofs.Theory.Append.Knowledge
open OracleComp Model Model.Installation Primitives

theorem read_one {whole part : Challenge} (m : Selection.Projection whole part)
    {T : Type} (t : Law T) (p : whole.Writer T) (l : part.Reader (m.Other × T))
    (h : m.faithful) :
    part.run (m.tape t) (m.writer p) l =ᵈ (do
      let x ← whole.draw
      let v ← t
      return ((m.split x).1,m.select x (p x v),← m.read l x v)) := by
  let k := fun z : part.Public × m.Other => do
    let v ← t
    let a ← l z.1 (z.2,v)
    return (z.1,m.writer p z.1 (z.2,v),a)
  have he := (show (m.split <$> whole.draw) =ᵈ _ from h.1).bind_left k
  symm
  refine EvalDistEq.trans ?_ (he.trans ?_)
  · simp only [k,bind_map_left]
    refine EvalDistEq.bind_congr_of_support _ fun x hx => ?_
    simp only [Selection.Projection.writer,h.2 x hx]
    exact EvalDistEq.rfl
  · simp only [k,Challenge.run,Selection.Projection.tape,bind_assoc,pure_bind]
    exact EvalDistEq.rfl

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
  (key : I → a.Key) {T : Type} (t : Law T) (p : (d.install s).Writer T)
  (l : d.Old s key T) (r : d.New s T)

abbrev Trace (T : Type) := (d.install s).Parameters × T ×
  Option (Evidence f a) × Option d.star.Witness

def trace : Law (Trace d s T) := do
  let h ← (d.install s).setup
  let v ← t
  return (h,v,← d.both s key l r h v)

def left (z : Trace d s T) :=
  (d.keepSetup s z.1,d.keepSubmission s (p z.1 z.2.1),z.2.2.1)

def right (z : Trace d s T) :=
  (z.1.2.2 0,d.starSubmission s z.1 (p z.1 z.2.1),z.2.2.2)

def out (z : Trace d s T) := (z.1,p z.1 z.2.1,d.combine z.2.2)

noncomputable def candidate (z : Trace d s T) :=
  (z.1.1,d.report (p z.1 z.2.1).1.2 z.2.2)

theorem trace_map {R : Type} (obs : Trace d s T → R) :
    obs <$> trace d s key t l r = (do
      let h ← (d.install s).setup
      let v ← t
      let o ← d.both s key l r h v
      return obs (h,v,o)) := by
  simp only [trace,map_bind,map_pure]

theorem marginals :
    (s.openedTrial key).run ((d.left s key).tape t) ((d.left s key).writer p) l =ᵈ
      left d s p <$> trace d s key t l r ∧
    d.star.run ((d.right s key).tape t) ((d.right s key).writer p) r =ᵈ
      right d s p <$> trace d s key t l r := by
  obtain ⟨hl,hr⟩ := Projection.appendProjection d s key
  constructor
  · refine (read_one (d.left s key) t p l hl).trans ?_
    erw [trace_map]
    simp only [Addition.both,bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun h => EvalDistEq.bind_right t fun v => ?_
    refine EvalDistEq.bind_right _ fun x => ?_
    exact (EvalDistEq.bind_const _ _).symm
  · refine (read_one (d.right s key) t p r hr).trans ?_
    erw [trace_map]
    simp only [Addition.both,bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun h => EvalDistEq.bind_right t fun v => ?_
    exact (EvalDistEq.bind_const _ _).symm

theorem candidate_law :
    (do let u ← c.setup; return (u, ← d.client s key t p l r u)) =
      candidate d s p <$> trace d s key t l r := by
  simp only [Addition.client,candidate,trace,setup,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind]
  rfl

theorem output_law :
    ((d.install s).openedTrial key).run t p (d.reader s key l r) =
      out d s p <$> trace d s key t l r := by
  simp only [Challenge.run,openedTrial,Addition.reader,trace,out,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,pure_bind]

theorem miss_le :
    ((d.install s).openedTrial key).miss t p (d.reader s key l r) ≤
      (s.openedTrial key).miss ((d.left s key).tape t) ((d.left s key).writer p) l +
      d.star.miss ((d.right s key).tape t) ((d.right s key).writer p) r +
      c.advantage (d.client s key t p l r) := by
  obtain ⟨hl,hr⟩ := marginals d s key t p l r
  unfold Challenge.miss Commitment.advantage probability
  erw [output_law,prEvent_map,hl.prEvent_eq,prEvent_map,hr.prEvent_eq,prEvent_map,
      candidate_law,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
  refine prEvent_mono _ _ _ fun z miss => ?_
  obtain ⟨prev,fresh⟩ := Projection.appendAcceptanceProjection d s key z.1 (p z.1 z.2.1) miss.1
  by_cases old : succeeds ((s.openedTrial key).valid (left d s p z).1 (left d s p z).2.1) z.2.2.1
  · by_cases extra : succeeds (d.star.valid (right d s p z).1 (right d s p z).2.1) z.2.2.2
    · exact Or.inr ((Assembly.recovered_or_conflict d s key z.1 (p z.1 z.2.1) z.2.2
        miss.1 old extra).resolve_left miss.2)
    · exact Or.inl (Or.inr ⟨fresh,extra⟩)
  · exact Or.inl (Or.inl ⟨prev,old⟩)

theorem appendOpenedKnowledge : Paper.Append.appendOpenedKnowledge := by
  intro c I L N f a d s key q b z binding K e B old star bind close T t p eligible
  obtain ⟨pl,pr,ok⟩ := close T t p eligible
  obtain ⟨l,il,bl⟩ := old _ _ _ pl
  obtain ⟨r,ir,br⟩ := star _ _ _ pr
  obtain ⟨keep,client⟩ := ok l r il ir
  exact ⟨_,keep,(miss_le d s key t p l r).trans
    (add_le_add (add_le_add bl br) (bind _ client))⟩

end CredProofs.Theory.Append.Knowledge
