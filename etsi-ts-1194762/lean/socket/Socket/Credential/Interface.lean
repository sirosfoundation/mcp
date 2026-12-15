-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Contract

/-! # Public recovery interface for a credential over ordered Pedersen openings

One original presentation fixes all public projections. An authentication
witness is checked against an issuer key and a domain. Only the challenger's
tests see key material. No signing algorithm or issuance log occurs here. -/

namespace Socket.Credential

/-- The two tests belong to a credential scheme. The public extractor
never receives a key sample. A failure is useful only at the separately
accounted advantage of producing evidence accepted by its test. -/
structure Scheme (F : Type) (L : ℕ) where
  Key : Type
  Public : Type
  Domain : Type
  Auth : Type
  Failure : Type
  pk : Key → Public
  domain : Public → Domain
  verifies : Key → Domain → (Fin L → F) → Auth → Prop
  failed : Key → Domain → Failure → Prop

structure Vector (F : Type) (L : ℕ) (A : Type) where
  ops : List (F × F)
  values : Fin L → F
  witness : A

variable {F G Msg Out : Type} {L P : ℕ}

abbrev Scheme.Result (I : Scheme F L) := Vector F L I.Auth ⊕ I.Failure

/-- Public wiring and issuer policy. Each wire selects a commitment
position, which in turn selects a signed coordinate. -/
structure Frame (I : Scheme F L) (G Msg Out : Type) (P : ℕ) where
  pg : PedGens G
  enc : Msg → F
  admits : (Fin L → Msg) → Prop
  pkOf : Out → I.Public
  context : Out → I.Domain
  commitments : Out → List G
  indices : Out → List (Fin L)
  disclosed : Out → List (Fin L × Msg)
  Statement : Fin P → Type
  statement : (p : Fin P) → Out → Statement p
  meaning : (p : Fin P) → Meaning F G (Statement p)
  wire : Fin P → Out → List ℕ

namespace Frame
variable {I : Scheme F L} (X : Frame I G Msg Out P)

abbrev Results := (p : Fin P) → (X.meaning p).Result

def BoundTo (k : I.Key) (o : Out) : Prop :=
  X.pkOf o = I.pk k ∧ X.context o = I.domain (X.pkOf o)

def Linked (M : Fin L → Msg) (o : Out) : Prop :=
  ∀ p, (X.meaning p).iss (X.statement p o)
    ((X.wire p o).filterMap fun b => ((X.indices o)[b]?).map fun i => X.enc (M i))

variable [Field F] [AddCommGroup G] [Module F G]

def Wired (o : Out) : Prop :=
  ∀ p, (∀ b ∈ X.wire p o, b < (X.commitments o).length) ∧
    (X.meaning p).commits (X.statement p o) =
      (X.wire p o).map fun b => (X.commitments o).getD b 0

/-- Core and plugin obligations concern only their own returned values. -/
def CoreHolds (k : I.Key) (o : Out) : I.Result → Prop
  | .inr e => I.failed k (X.context o) e
  | .inl v =>
    List.Forall₂ (Opens X.pg) (X.commitments o) v.ops ∧
    v.ops.map Prod.fst = (X.indices o).map v.values ∧
    (∀ a ∈ X.disclosed o, v.values a.1 = X.enc a.2) ∧
    I.verifies k (X.context o) v.values v.witness

def PluginsHold (o : Out) (r : X.Results) : Prop :=
  ∀ p, (X.meaning p).Holds X.pg (X.statement p o) (r p)

/-- Recover the ordered plugins on the exact openings, including blinders. -/
def Aligned (o : Out) (v : Vector F L I.Auth) (r : X.Results) : Prop :=
  ∀ p, ∃ ops w, r p = .inl (ops,w) ∧
    ops = (X.wire p o).map (fun b => v.ops.getD b (0,0)) ∧
    ops.map (fun x => some x.1) = (X.wire p o).map
      (fun b => ((X.indices o)[b]?).map v.values) ∧
    List.Forall₂ (Opens X.pg) ((X.meaning p).commits (X.statement p o)) ops ∧
    ((X.meaning p).iss (X.statement p o) (ops.map Prod.fst) →
      (X.meaning p).rel (X.statement p o) ops w)

def Satisfies (M : Fin L → Msg) (o : Out) : Prop :=
  (∀ a ∈ X.disclosed o, M a.1 = a.2) ∧ ∀ p, ∃ ops w,
    ops.map (fun x => some x.1) = (X.wire p o).map
      (fun b => ((X.indices o)[b]?).map fun i => X.enc (M i)) ∧
    List.Forall₂ (Opens X.pg) ((X.meaning p).commits (X.statement p o)) ops ∧
    (X.meaning p).rel (X.statement p o) ops w

end Frame
end Socket.Credential
