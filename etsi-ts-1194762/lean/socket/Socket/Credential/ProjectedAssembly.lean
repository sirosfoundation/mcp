-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicWitness

/-! # Assembling local witnesses without an issuance log

In this variant every authenticated vector satisfies the domain guards
for the modules. Issuance-only promises require the separate theorem
using the successful log. Components may use arbitrary local knowledge
extractors. The rule here refers only to the actual local outputs. -/

namespace Socket.Credential.Frame

variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L}
  [Field F] [AddCommGroup G] [Module F G] (X : Frame I G Msg Out P)

/-- Local extraction misses include explicit alternative returns. -/
def CoreWitness (k : I.Key) (o : Out) (e : I.Result) : Prop :=
  X.CoreHolds k o e ∧ ∃ v, e = .inl v

def PluginWitness (p : Fin P) (o : Out) (e : (X.meaning p).Result) : Prop :=
  (X.meaning p).Holds X.pg (X.statement p o) e ∧ ∃ v, e = .inl v

def ExplainsPublicly (R : X.PublicRelation) (o : Out) (e : I.Result) (r : X.Results) : Prop :=
  ∃ u, X.assembleWitness o e r = some u ∧ X.ExactReturns o e r u ∧ X.PublicHolds R o u

/-- Conditions on an accepted public layout and its chosen issuer.
They concern all authenticated vectors, without passing a log predicate. -/
structure PublicLayout (R : X.PublicRelation) (k : I.Key) (o : Out) : Prop where
  impl : X.Implements R k
  bound : X.BoundTo k o
  wired : X.Wired o
  shape : X.SetLayout o
  domain : ∀ (m : Fin L → F) (a : I.Auth), I.verifies k (I.domain (I.pk k)) m a → X.Domains o m

/-- A binding challenger can form the common commitment itself.
The two messages, not just the two opening pairs, differ. -/
def BindingSuccess (pg : PedGens G) (z : Option ((F × F) × (F × F))) : Prop :=
  ∃ a c, z = some (a,c) ∧ a.1 ≠ c.1 ∧
    a.1 • pg.Y0 + a.2 • pg.Y1 = c.1 • pg.Y0 + c.2 • pg.Y1

def comparedOpenings (o : Out) (v : Vector F L I.Auth) (r : X.Results) : List ((F × F) × (F × F)) :=
  (List.finRange P).flatMap fun p =>
    match r p with
    | .inr _ => []
    | .inl (ops,_) => ops.zip ((X.wire p o).map fun b => v.ops.getD b (0,0))

variable [DecidableEq F] [DecidableEq G]

/-- Search over the public wires and the actual extractor returns only. -/
def bindingReport (o : Out) (e : I.Result) (r : X.Results) : Option ((F × F) × (F × F)) :=
  match e with
  | .inr _ => none
  | .inl v => (X.comparedOpenings o v r).find? fun y =>
    decide (y.1.1 ≠ y.2.1 ∧ y.1.1 • X.pg.Y0 + y.1.2 • X.pg.Y1 = y.2.1 • X.pg.Y0 + y.2.2 • X.pg.Y1)

theorem bindingReport_of_conflict (o : Out) (v : Vector F L I.Auth) (r : X.Results)
    (wire : X.Wired o) (nonzero : X.pg.Y1 ≠ 0) {a c : F × F} (h : X.Conflict o v r a c) :
    BindingSuccess X.pg (X.bindingReport o (.inl v) r) := by
  obtain ⟨_,different,_,_,_,_,_,ha,hc⟩ :=
    (X.conflict_iff_messageConflict o v r a c wire nonzero).mp h
  obtain ⟨p,ops,w,hp,hz,_⟩ := h
  have mem : (a,c) ∈ X.comparedOpenings o v r := by
    refine List.mem_flatMap.mpr ⟨p,List.mem_finRange _,?_⟩
    rw [hp]
    exact hz
  simp only [bindingReport]
  generalize hs : List.find? _ _ = report
  cases report with
  | none =>
    exact False.elim (List.find?_eq_none.mp hs _ mem
      (decide_eq_true ⟨different,Eq.trans (Eq.symm ha) hc⟩))
  | some pair =>
    obtain ⟨x,y⟩ := pair
    have test := List.find?_some hs
    exact ⟨x,y,rfl,of_decide_eq_true test⟩

theorem projectedAssembly (R : X.PublicRelation) (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (valid : X.PublicLayout R k o) (nonzero : X.pg.Y1 ≠ 0)
    (core : X.CoreWitness k o e) (others : ∀ p, X.PluginWitness p o (r p)) :
    X.ExplainsPublicly R o e r ∨ BindingSuccess X.pg (X.bindingReport o e r) := by
  rcases X.publicComposition R k o e r valid.impl valid.bound valid.wired valid.shape
      core.1 (fun p => (others p).1) (fun v _ => valid.domain v.values v.witness) with ok | alt
  · exact Or.inl ok
  · right
    rcases alt with ⟨b,hb,_⟩ | ⟨p,b,hb,_⟩ | ⟨v,a,c,hv,conflict⟩
    · obtain ⟨_,hv⟩ := core.2
      cases hb.symm.trans hv
    · obtain ⟨_,hv⟩ := (others p).2
      cases hb.symm.trans hv
    · rw [hv]
      exact X.bindingReport_of_conflict o v r valid.wired nonzero conflict

end Socket.Credential.Frame
