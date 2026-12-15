-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Interface
import Socket.Proofs.Joint

/-! # Coupling the actual outputs on one original presentation

The first result needs no promise about admitted messages. It compares
the full openings even for unauthenticated raw data. Only the second result
uses the promise to discharge the guarded relations. -/

namespace Socket.Credential.Frame
variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L}
  [Field F] [AddCommGroup G] [Module F G] (X : Frame I G Msg Out P)

/-- Evidence consists of two distinct openings of a commitment in the
retained plugin view, in a pair taken from the two actual output lists. -/
def Conflict (o : Out) (v : Vector F L I.Auth) (r : X.Results) (a c : F × F) : Prop :=
  ∃ p ops w, r p = .inl (ops,w) ∧
    (a,c) ∈ ops.zip ((X.wire p o).map fun b => v.ops.getD b (0,0)) ∧
    ∃ d ∈ (X.meaning p).commits (X.statement p o),
      Opens X.pg d a ∧ Opens X.pg d c ∧ PedRel X.pg a c

def PluginFault (o : Out) (r : X.Results) : Prop :=
  ∃ p b, r p = .inr b ∧ (X.meaning p).breaks (X.statement p o) b

/-- All cases are tied to the exact public extractor outputs. -/
def Alternative (k : I.Key) (o : Out) (e : I.Result) (r : X.Results) : Prop :=
  (∃ b, e = .inr b ∧ I.failed k (I.domain (I.pk k)) b) ∨
  X.PluginFault o r ∨
  ∃ v a c, e = .inl v ∧ X.Conflict o v r a c

private theorem shared {D : List G} {u w : List (F × F)} {a c : F × F}
    (hu : List.Forall₂ (Opens X.pg) D u) (hw : List.Forall₂ (Opens X.pg) D w)
    (h : (a,c) ∈ u.zip w) : ∃ d ∈ D, Opens X.pg d a ∧ Opens X.pg d c := by
  induction hu generalizing w with
  | nil => simp at h
  | @cons d y ds ys hd _ ih =>
    cases hw with
    | cons hdc ht =>
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · cases h; exact ⟨_,List.mem_cons_self,hd,hdc⟩
      · obtain ⟨p,hp,h₁,h₂⟩ := ih ht h
        exact ⟨p,List.mem_cons_of_mem _ hp,h₁,h₂⟩

theorem wired_values (o : Out) (v : Vector F L I.Auth) (w : X.Wired o)
    (opens : List.Forall₂ (Opens X.pg) (X.commitments o) v.ops)
    (values : v.ops.map Prod.fst = (X.indices o).map v.values) (p : Fin P) :
    ((X.wire p o).map (fun b => v.ops.getD b (0,0))).map (fun x => some x.1) =
      (X.wire p o).map (fun b => ((X.indices o)[b]?).map v.values) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro b hb
  have bound : b < v.ops.length := opens.length_eq ▸ (w p).1 b hb
  have eq := congrArg (fun l => l[b]?) values
  simp only [List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some] at eq
  simpa only [Function.comp_apply, List.getD_eq_getElem _ _ bound] using eq

/-- Agreement or an explicit checked alternative. No raw log, existential
issuance hypothesis or unguarded plugin relation is used. -/
theorem conditional (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (bound : X.BoundTo k o) (w : X.Wired o)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r) :
    (∃ v, e = .inl v ∧ X.CoreHolds k o (.inl v) ∧
      I.verifies k (I.domain (I.pk k)) v.values v.witness ∧ X.Aligned o v r) ∨
    X.Alternative k o e r := by
  classical
  have dom : X.context o = I.domain (I.pk k) := bound.2.trans (congrArg _ bound.1)
  cases e with
  | inr b => exact Or.inr (Or.inl ⟨b,rfl,dom ▸ (show I.failed k (X.context o) b from hc)⟩)
  | inl v =>
    by_cases alt : X.Alternative k o (.inl v) r
    · exact Or.inr alt
    obtain ⟨opens, values, _, auth⟩ := (show _ ∧ _ ∧ _ ∧ _ from hc)
    refine Or.inl ⟨v,rfl,hc,?_,fun p => ?_⟩
    · rw [← dom]; exact auth
    have localP := hp p
    cases ex : r p with
    | inr b =>
      rw [ex] at localP
      exact False.elim (alt (.inr (.inl ⟨p,b,ex,localP⟩)))
    | inl ow =>
      obtain ⟨ops,y⟩ := ow
      rw [ex] at localP
      obtain ⟨op,rel⟩ := (show _ ∧ _ from localP)
      have byCore := forall₂_wire opens (w p).1
      rw [← (w p).2] at byCore
      have agree : ops = (X.wire p o).map (fun b => v.ops.getD b (0,0)) := by
        apply eq_of_zip_eq (op.length_eq.symm.trans byCore.length_eq)
        intro a c hmem
        by_contra diff
        obtain ⟨d,mem,ha,hc⟩ := X.shared op byCore hmem
        exact alt (.inr (.inr ⟨v,a,c,rfl,p,ops,y,ex,hmem,d,mem,ha,hc,pedRel_of_opens ha hc diff⟩))
      refine ⟨ops,y,rfl,agree,?_,op,rel⟩
      rw [agree]
      exact X.wired_values o v w opens values p

end Socket.Credential.Frame
