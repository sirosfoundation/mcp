import CredProofs.Paper.Generic.Bridge

/-! §III.C and App. B.A. Compare every occurrence, including repeated slots. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Theory.Composition.Openings
open OracleComp ENNReal Model Model.Installation Primitives

theorem local_relations_of_eligible : Paper.Lem.conversion := by
  intro c I L N f a s k x w h u ρ
  exact ⟨⟨h.2.1,h.2.2.1,fun _ => rfl⟩,fun i => ⟨h.2.2.2 i,fun _ => rfl⟩⟩

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L}

theorem mem_conflicts_iff_exists_disagreement (q : f.Request) (v : CoreWitness c a N)
    (ws : f.Witness) (z : c.Opening × c.Opening) :
    z ∈ comparisons q v ws ∧ z.1.1 ≠ z.2.1 ↔ ∃ i j,
      ((v.messages (f.selected q i j), v.coins (q.slots i j)),
        ((ws i).values j, (ws i).coins j)) = z ∧ z.1.1 ≠ z.2.1 := by
  simp only [comparisons,List.mem_flatten,List.mem_ofFn, Family.selected,Function.comp_apply,
    exists_exists_eq_and, exists_and_right]

theorem combine_opens_or_reports_distinct_messages (u : c.Parameter) (q : f.Request)
    (C : Fin N → c.Word) (v : CoreWitness c a N) (ws : f.Witness)
    (h : agreement u q C v ws) :
    sameValues q v ws ∨ succeeds (c.conflict u) (firstConflict q (some v,some ws)) := by
  classical
  let test := fun z : c.Opening × c.Opening => decide (z.1.1 ≠ z.2.1)
  cases eq : (comparisons q v ws).find? test with
  | none =>
    left
    intro i j
    by_contra clash
    have mem := (mem_conflicts_iff_exists_disagreement q v ws
      ((v.messages (f.selected q i j),v.coins (q.slots i j)),
        ((ws i).values j,(ws i).coins j))).mpr ⟨i,j,rfl,Ne.symm clash⟩
    exact List.find?_eq_none.mp eq _ mem.1 (decide_eq_true mem.2)
  | some z =>
    right
    have diff : z.1.1 ≠ z.2.1 := of_decide_eq_true (List.find?_some (p := test) eq)
    obtain ⟨i,j,ident,_⟩ := (mem_conflicts_iff_exists_disagreement q v ws z).mp
      ⟨List.mem_of_find?_eq_some eq,diff⟩
    refine ⟨z,eq,diff,?_⟩
    rw [← ident]
    exact (h i j).2.symm.trans (h i j).1.symm

theorem opens_or_conflict_of_local_relations : Paper.Lem.assembly := by
  intro c I L N f a k u x C v ws auth ok
  have h : agreement u x.2 C v ws :=
    fun i j => ⟨((ok i).2 j).symm,auth.2.2 (x.2.slots i j)⟩
  refine ⟨h,?_⟩
  rcases combine_opens_or_reports_distinct_messages u x.2 C v ws h with same | conflict
  · left
    refine ⟨(⟨v.messages,v.credential,fun i => (ws i).auxiliary⟩,v.coins),rfl,
      ⟨auth.1,auth.2.1,?_⟩,funext auth.2.2⟩
    intro i
    have val : (ws i).values = v.messages ∘ f.selected x.2 i := funext (same i)
    have sat : (f.member i).holds (f.selected x.2 i) (x.2.input i)
        (ws i).values (ws i).auxiliary := (ok i).1
    rw [val] at sat
    exact sat
  · exact Or.inr conflict

theorem same_values_or_conflict_and_comparison_count : Paper.Lem.agreement := by
  intro c I L N f a u q C v ws h
  constructor
  · rcases combine_opens_or_reports_distinct_messages u q C v ws h with same | conflict
    · refine Or.inl ⟨same,?_⟩
      intro inj i j
      have eq := (h i j).1.trans (h i j).2
      rw [same i j] at eq
      exact inj _ eq
    · exact Or.inr conflict
  · simp [comparisons,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem extends_same_record_or_conflict : Paper.Lem.extendRecord := by
  intro c I L N f a p k u row x C e r he hm hr
  by_cases same : r.values = e.1.messages ∘ x.2.positions ∘ p.slots
  · exact Or.inl ⟨he,hm,same ▸ hr.2.2.1⟩
  · right
    have someDiff : ∃ i, r.values i ≠ e.1.messages (x.2.positions (p.slots i)) := by
      by_contra! h
      exact same (funext h)
    obtain ⟨i,diff⟩ := someDiff
    refine ⟨i,Ne.symm diff,?_⟩
    have eq := hr.2.2.2 i
    rw [he.2] at eq
    exact eq

end CredProofs.Theory.Composition.Openings
