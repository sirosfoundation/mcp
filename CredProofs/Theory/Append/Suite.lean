import CredProofs.Theory.Append.Projection
import CredProofs.Theory.Composition.Extension

/-! §IV.E. Route A. First close the enlarged suite against its old joint
and new native challenges. Compare to the authenticated vector once. -/
namespace CredProofs.Theory.Append.Suite
open Model Model.Installation Model.Selection Primitives OracleComp
open CredProofs.Theory.Composition

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (d : Addition f) (ms : f.Members)

theorem keepAccept (h : (d.family.game (d.members ms)).Public)
    (z : (d.family.game (d.members ms)).Output)
    (ok : (d.family.game (d.members ms)).accepts h z) :
    (f.game ms).accepts ((d.previous ms).split h).1 ((d.previous ms).select h z) :=
  ⟨ok.1,Projection.form d ok.2.1,fun j => ok.2.2 j.succ⟩

theorem newAccept (h : (d.family.game (d.members ms)).Public)
    (z : (d.family.game (d.members ms)).Output)
    (ok : (d.family.game (d.members ms)).accepts h z) :
    d.star.accepts ((d.additional ms).split h).1 ((d.additional ms).select h z) := by
  refine ⟨(ok.2.1.2.2.2 0).2,?_⟩
  change d.system.accepts () (h.2 0) z.1 _ _
  erw [ok.1]
  exact ok.2.2 0

theorem appendBlocks_wired : Paper.Append.appendBlocks_wired := by
  intro c L N f d ms
  constructor
  · intro i
    fin_cases i
    · exact Projection.previous_faithful d ms
    · exact Projection.additional_faithful d ms
  intro h _ z ok
  constructor
  · intro i
    fin_cases i
    · exact keepAccept d ms h z ok
    · exact newAccept d ms h z ok
  intro outs success
  obtain ⟨w,hw,old⟩ := success 0
  obtain ⟨r,hr,extra⟩ := success 1
  refine ⟨d.assemble w r,?_,?_⟩
  · change (do return d.assemble (← outs 0) (← outs 1)) = some _
    rw [hw,hr]
    rfl
  · intro i
    change Fin (f.count + 1) at i
    cases i using Fin.cases with
    | zero =>
      change d.family.localRelation h.1 0 _ _
      erw [← ok.1]
      exact extra
    | succ j => exact old j

theorem qualified (q : (d.family.game (d.members ms)).Rules) b z (F e : Cost)
    (cl : (d.blocks ms).closes q (d.rules ms b z))
    (previous : (f.game ms).Knowledge b F) (next : d.star.Knowledge z e) :
    (d.blocks ms).qualifies q ![F,e] := by
  refine ⟨appendBlocks_wired d ms, d.rules ms b z, cl, ?_⟩
  intro i
  fin_cases i
  · exact previous
  · exact next

theorem appendKnowledge : Paper.Append.appendKnowledge := by
  intro c L N f d ms q b z F e cl old star
  exact Extension.two_blocks _ (d.blocks ms) q F e (qualified d ms q b z F e cl old star)

theorem appendSuitePresentation : Paper.Append.appendSuitePresentation := by
  intro c I L N f a d s key bs q b z C F e B cl old star core bind admission
  rw [add_assoc C F e]
  exact Knowledge.ordinary_at (d.install s) key bs q C (F + e) B
    ⟨core,appendKnowledge d s.members bs.family b z F e cl old star,bind⟩ admission

theorem appendSuiteIssuance : Paper.Append.appendSuiteIssuance := by
  intro c I L N f a s d g T cap w bs b z permit client C F e B pub cl old star core bind admission
  rw [add_assoc C F e]
  exact Issuance.issue_at (d.issued g) w bs permit client C (F + e) B pub
    ⟨core,appendKnowledge d s.members bs.family b z F e cl old star,bind⟩ admission

theorem additionalComparisons (q : d.family.Request) (v : CoreWitness c a N)
    (w : f.Witness) (r : d.star.Witness) :
    (comparisons q v (d.assemble w r)).length =
      (comparisons (d.prior q) v w).length + d.rule.arity := by
  simp only [comparisons,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    List.length_ofFn]
  change (∑ i : Fin (f.count + 1), (d.family.member i).arity) = _
  rw [Fin.sum_univ_succ, Nat.add_comm]
  rfl

end CredProofs.Theory.Append.Suite
