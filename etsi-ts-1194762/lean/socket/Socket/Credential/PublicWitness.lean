-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IndexedComposition

/-! # Assembling a witness for committed disclosure and additional relations

The function below uses the retained output and the actual extractor
returns. Its arguments include neither an issuer secret nor a log. The
word "public" describes the relation checked on a candidate witness. A
verifier does not receive the extracted witness. No efficiency, privacy,
or context-binding property is inferred from this algebraic statement. -/

namespace Socket.Credential.Frame

variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L}

/-- A public credential verifier and a predicate for each ordered module. -/
structure PublicRelation (X : Frame I G Msg Out P) where
  verify : I.Public → I.Domain → (Fin L → F) → I.Auth → Prop
  predicate : (p : Fin P) → X.Statement p → List F → (X.meaning p).Wit → Prop

structure CompositeWitness (X : Frame I G Msg Out P) where
  core : Vector F L I.Auth
  blind : Fin L → F
  aux : (p : Fin P) → (X.meaning p).Wit

variable (X : Frame I G Msg Out P)

/-- Set-shaped public inputs. Different modules may still overlap. -/
def SetLayout (o : Out) : Prop :=
  (X.indices o).Nodup ∧ ((X.disclosed o).map Prod.fst).Nodup ∧
  ((X.disclosed o).map Prod.fst).Disjoint (X.indices o) ∧
  ∀ p, (X.selectedCoordinates o p).Nodup

def readAux (r : X.Results) (p : Fin P) : Option (X.meaning p).Wit :=
  (r p).getLeft?.map Prod.snd

/-- Use the opening at the signed coordinate's first occurrence.
Unused coordinates are filled with zero. -/
def readBlinding [Zero F] (o : Out) (v : Vector F L I.Auth) (j : Fin L) : F :=
  (v.ops.getD ((X.indices o).idxOf j) (0,0)).2

/-- A deterministic output map. It performs no membership or secret tests. -/
def assembleWitness [Zero F] (o : Out) (e : I.Result) (r : X.Results) :
    Option X.CompositeWitness :=
  match e with
  | .inr _ => none
  | .inl v =>
    if h : ∀ p, (X.readAux r p).isSome then
      some ⟨v, X.readBlinding o v, fun p => (X.readAux r p).get (h p)⟩
    else none

/-- The extra local implications required for the chosen *public* relations.
In particular, a private scoring rule need not imply public verification. -/
def Implements (R : X.PublicRelation) (k : I.Key) : Prop :=
  (∀ m a, I.verifies k (I.domain (I.pk k)) m a → R.verify (I.pk k) (I.domain (I.pk k)) m a) ∧
  (∀ p s ops w, (X.meaning p).iss s (ops.map Prod.fst) → (X.meaning p).rel s ops w →
    R.predicate p s (ops.map Prod.fst) w)

variable [Field F] [AddCommGroup G] [Module F G]

/-- Committed disclosure together with every selected predicate. All
statements refer to the same retained output. The issuer test uses only
the public key and context. Each module obtains a subset in its own order. -/
def PublicHolds (R : X.PublicRelation) (o : Out) (u : X.CompositeWitness) : Prop :=
  let m := u.core.values
  let op := fun j => (m j, u.blind j)
  X.SetLayout o ∧ X.Wired o ∧
  R.verify (X.pkOf o) (X.context o) m u.core.witness ∧
  (∀ a ∈ X.disclosed o, m a.1 = X.enc a.2) ∧
  List.Forall₂ (Opens X.pg) (X.commitments o) ((X.indices o).map op) ∧
  ∀ p, let ids := X.selectedCoordinates o p
       let s := X.statement p o
       ids.length = (X.wire p o).length ∧ (∀ j ∈ ids, j ∈ X.indices o) ∧
       List.Forall₂ (Opens X.pg) ((X.meaning p).commits s) (ids.map op) ∧
       R.predicate p s (ids.map m) (u.aux p)

/-- The assembled witness retains the actual credential and each actual
module witness together with its complete returned openings. -/
def ExactReturns (o : Out) (e : I.Result) (r : X.Results) (u : X.CompositeWitness) : Prop :=
  let op := fun j => (u.core.values j, u.blind j)
  e = .inl u.core ∧ u.core.ops = (X.indices o).map op ∧
  ∀ p, r p = .inl ((X.selectedCoordinates o p).map op, u.aux p)

omit [AddCommGroup G] [Module F G] in
private theorem readBlinding_eq (o : Out) (v : Vector F L I.Auth) (ρ : Fin L → F)
    (eq : v.ops = (X.indices o).map fun j => (v.values j, ρ j))
    (ids : List (Fin L)) (mem : ∀ j ∈ ids, j ∈ X.indices o) :
    ids.map (fun j => (v.values j, X.readBlinding o v j)) =
      ids.map (fun j => (v.values j, ρ j)) := by
  apply List.map_congr_left
  intro j hj
  simp only [readBlinding, eq, List.getD, List.getElem?_map,
    List.getElem?_idxOf (mem j hj), Option.map_some, Option.getD_some]

theorem assemble_joint (R : X.PublicRelation) (k : I.Key) (o : Out)
    (v : Vector F L I.Auth) (r : X.Results)
    (impl : X.Implements R k) (bound : X.BoundTo k o)
    (wired : X.Wired o) (shape : X.SetLayout o) (h : X.JointWitness k o v r) :
    ∃ u, X.assembleWitness o (.inl v) r = some u ∧
      X.ExactReturns o (.inl v) r u ∧ X.PublicHolds R o u := by
  obtain ⟨auth, disc, ρ, ops, opened, modules⟩ := h
  have total : ∀ p, (X.readAux r p).isSome := by
    intro p
    obtain ⟨_, _, _, w, actual, _⟩ := modules p
    rw [readAux, actual]
    rfl
  let aux := fun p => (X.readAux r p).get (total p)
  let u : X.CompositeWitness := ⟨v, X.readBlinding o v, aux⟩
  have base := X.readBlinding_eq o v ρ ops (X.indices o) (fun _ h => h)
  have each (p : Fin P) :
      let ids := X.selectedCoordinates o p
      let s := X.statement p o
      let pairs := ids.map fun j => (v.values j, X.readBlinding o v j)
      r p = .inl (pairs, aux p) ∧
      List.Forall₂ (Opens X.pg) ((X.meaning p).commits s) pairs ∧
      R.predicate p s (ids.map v.values) (aux p) := by
    dsimp only
    obtain ⟨_, mem, domain, w, actual, opened', rel⟩ := modules p
    have read : aux p = w := by
      apply Option.get_of_eq_some
      rw [readAux, actual]
      rfl
    rw [X.readBlinding_eq o v ρ ops _ mem, read]
    refine ⟨actual, opened', ?_⟩
    have mapeq : ((X.selectedCoordinates o p).map (fun j => (v.values j, ρ j))).map Prod.fst =
        (X.selectedCoordinates o p).map v.values := by rw [List.map_map]; rfl
    rw [← mapeq] at domain ⊢
    exact impl.2 p _ _ _ domain rel
  refine ⟨u, ?_, ⟨rfl, ops.trans base.symm, fun p => (each p).1⟩,
    shape, wired, ?_, disc, ?_, ?_⟩
  · rw [assembleWitness, dite_eq_left total]
  · rw [bound.2, bound.1]
    exact impl.1 _ _ auth
  · exact base.symm ▸ opened
  · exact fun p => ⟨(modules p).1, (modules p).2.1, (each p).2⟩

/-- Composition from local obligations only. For unguarded predicates
the domain implication is immediate. The alternative tests the actual
evidence for a core failure, plugin failure, or conflicting openings. -/
theorem publicComposition (R : X.PublicRelation) (k : I.Key) (o : Out)
    (e : I.Result) (r : X.Results) (impl : X.Implements R k)
    (bound : X.BoundTo k o) (wired : X.Wired o) (shape : X.SetLayout o)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r)
    (domain : ∀ v, e = .inl v → I.verifies k (I.domain (I.pk k)) v.values v.witness →
      X.Domains o v.values) :
    (∃ u, X.assembleWitness o e r = some u ∧ X.ExactReturns o e r u ∧ X.PublicHolds R o u) ∨
      X.Alternative k o e r := by
  rcases X.indexedConditional k o e r bound wired shape.1 hc hp domain with ⟨v,hv,h⟩ | alt
  · subst e
    exact Or.inl (X.assemble_joint R k o v r impl bound wired shape h)
  · exact Or.inr alt

/-- In the policy version, the challenger can separately identify the
successful raw record explaining exactly this assembled public witness.
The output map is identical to the one in the log-free theorem. -/
theorem publicAttribution (R : X.PublicRelation) (k : I.Key) (o : Out)
    (e : I.Result) (r : X.Results) (impl : X.Implements R k)
    (log : List (Fin L → Msg)) (logged : ∀ M ∈ log, X.admits M)
    (link : ∀ M, X.admits M → X.Linked M o)
    (bound : X.BoundTo k o) (wired : X.Wired o) (shape : X.SetLayout o)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r) :
    (∃ u, X.assembleWitness o e r = some u ∧ X.ExactReturns o e r u ∧ X.PublicHolds R o u ∧
      ∃ M, X.scan log u.core.values = some M ∧ M ∈ log ∧ X.admits M ∧
        u.core.values = X.enc ∘ M ∧ (∀ a ∈ X.disclosed o, M a.1 = a.2)) ∨
    X.Forgery k log e ∨ X.Collision o log ∨ X.Alternative k o e r := by
  rcases X.indexedAttribution k o e r log logged link bound wired shape.1 hc hp with
    ⟨v, M, hv, scan, mem, adm, eq, disc, h⟩ | other
  · subst e
    obtain ⟨u, out, actual, holds⟩ := X.assemble_joint R k o v r impl bound wired shape h
    have same : v = u.core := Sum.inl.inj actual.1
    exact Or.inl ⟨u, out, actual, holds, M, same ▸ scan, mem, adm, same ▸ eq, disc⟩
  · exact Or.inr other

end Socket.Credential.Frame
