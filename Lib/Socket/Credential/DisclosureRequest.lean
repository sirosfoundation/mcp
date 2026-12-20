-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ProjectedExperiment

/-! # Committed disclosure and additional relations on common openings

The relation follows Vision §3.1. The scalar vector is indexed by the
credential, and each module selects a subset of the committed coordinates.
Two modules can share coordinates. A verifier context is fixed by the
request. The component programs also receive the full commitment vector.

The signature check is an arbitrary public relation. No issuer state or
issuance guarantee occurs here. The log-based theorem is for applications
whose domain conditions require the issuer's admission policy. -/
namespace Socket.Credential.Disclosure

open Independent

structure Request (F PK Cred Context : Type) (L N P : ℕ) where
  context : Context
  verify : PK → (Fin L → F) → Cred → Prop
  revealed : List (Fin L × F)
  committed : Fin N → Fin L
  width : Fin P → ℕ
  select : (p : Fin P) → Fin (width p) → Fin N
  Aux : Fin P → Type
  predicate : (p : Fin P) → List F → Aux p → Prop
  unique : Function.Injective committed
  distinct : (revealed.map Prod.fst).Nodup
  disjoint : (revealed.map Prod.fst).Disjoint (List.ofFn committed)
  subset : ∀ p, Function.Injective (select p)

namespace Request

variable {F G PK Cred Context : Type} {L N P : ℕ} (X : Request F PK Cred Context L N P)

/-- Every branch uses the same public key as the authentication test. -/
def scheme : Scheme F L where
  Key := PK
  Public := PK
  Domain := Context
  Auth := Cred
  Failure := Unit
  pk := id
  domain _ := X.context
  verifies pk _ := X.verify pk
  failed _ _ _ := False

structure Witness where
  messages : Fin L → F
  credential : Cred
  aux : ∀ p, X.Aux p

def Valid (pk : PK) (w : X.Witness) : Prop :=
  X.verify pk w.messages w.credential ∧
  (∀ a ∈ X.revealed, w.messages a.1 = a.2) ∧
  ∀ p, X.predicate p (List.ofFn (w.messages ∘ X.committed ∘ X.select p)) (w.aux p)

abbrev Output (PK G : Type) (N : ℕ) (Y : Fin (P+1) → Type) :=
  PK × Layout.Transcript G N Y

variable (Y : Fin (P+1) → Type)

def frame (pg : PedGens G) : Frame X.scheme G F (Output PK G N Y) P where
  pg := pg
  enc := id
  admits _ := True
  pkOf o := o.1
  context _ := X.context
  commitments o := List.ofFn o.2.1
  indices _ := List.ofFn X.committed
  disclosed _ := X.revealed
  Statement p := Fin (X.width p) → G
  statement p o := o.2.1 ∘ X.select p
  meaning p := {
    commits := List.ofFn
    iss := fun _ _ => True
    Wit := X.Aux p
    rel := fun _ ops w => X.predicate p (ops.map Prod.fst) w
    Brk := Unit
    breaks := fun _ _ => False }
  wire p _ := (List.ofFn (X.select p)).map Fin.val

def publicRelation (pg : PedGens G) : (X.frame Y pg).PublicRelation where
  verify pk _ := X.verify pk
  predicate p _ := X.predicate p

theorem coordinates (pg : PedGens G) (o : Output PK G N Y) (p : Fin P) :
    (X.frame Y pg).selectedCoordinates o p = List.ofFn (X.committed ∘ X.select p) := by
  change (((List.ofFn (X.select p)).map Fin.val).filterMap fun j =>
    (List.ofFn X.committed)[j]?) = _
  rw [List.filterMap_map]
  have ok : ((fun j => (List.ofFn X.committed)[j]?) ∘ Fin.val) =
      (some ∘ X.committed : Fin N → Option (Fin L)) := by
    funext j
    simp [List.getElem?_ofFn]
  rw [ok,List.filterMap_eq_map,List.map_ofFn]

theorem setLayout (pg : PedGens G) (o : Output PK G N Y) : (X.frame Y pg).SetLayout o := by
  refine ⟨List.nodup_ofFn_ofInjective X.unique,X.distinct,X.disjoint,fun p => ?_⟩
  rw [X.coordinates Y pg o p]
  exact List.nodup_ofFn_ofInjective (X.unique.comp (X.subset p))

variable [AddCommGroup G]

theorem wiring (pg : PedGens G) (o : Output PK G N Y) : (X.frame Y pg).Wired o := by
  intro p
  constructor
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    change i.val < (List.ofFn o.2.1).length
    simp
  · change List.ofFn (o.2.1 ∘ X.select p) =
      ((List.ofFn (X.select p)).map Fin.val).map (fun b => (List.ofFn o.2.1).getD b 0)
    rw [List.map_map,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    simp [List.getD,List.getElem?_ofFn]

theorem publicLayout (pg : PedGens G) (pk : PK) (o : Output PK G N Y) (same : o.1 = pk) :
    (X.frame Y pg).PublicLayout (X.publicRelation Y pg) pk o :=
  ⟨⟨fun _ _ h => h,fun _ _ _ _ _ h => h⟩,⟨same,rfl⟩,
    X.wiring Y pg o,X.setLayout Y pg o,fun _ _ _ _ => trivial⟩

/-- An authentication witness and all auxiliary witnesses are read
directly from the assembled output. -/
def readWitness (pg : PedGens G) (u : (X.frame Y pg).CompositeWitness) : X.Witness :=
  ⟨u.core.values,u.core.witness,u.aux⟩

variable [Field F] [Module F G]

/-- Recover exactly the public relation. The randomizers are assigned
to committed coordinates. Unused and revealed positions need none. -/
theorem readWitness_valid (pg : PedGens G) (o : Output PK G N Y)
    (u : (X.frame Y pg).CompositeWitness)
    (h : (X.frame Y pg).PublicHolds (X.publicRelation Y pg) o u) :
    X.Valid o.1 (X.readWitness Y pg u) ∧
      o.2.1 = commitments pg (u.core.values ∘ X.committed) (u.blind ∘ X.committed) := by
  obtain ⟨_,_,sig,disc,ops,plugins⟩ := h
  refine ⟨⟨sig,disc,fun p => ?_⟩,?_⟩
  · have ok := (plugins p).2.2.2
    rw [X.coordinates Y pg o p,List.map_ofFn] at ok
    exact ok
  · change List.Forall₂ (Opens pg) (List.ofFn o.2.1)
      ((List.ofFn X.committed).map fun i => (u.core.values i,u.blind i)) at ops
    rw [List.map_ofFn,List.forall₂_iff_get] at ops
    funext i
    have result := ops.2 i.val (by simp) (by simp)
    simp only [List.get_eq_getElem,List.getElem_ofFn] at result
    exact result

end Request
end Socket.Credential.Disclosure
