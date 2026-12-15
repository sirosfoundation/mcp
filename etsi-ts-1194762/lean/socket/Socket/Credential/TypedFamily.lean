-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedGuarantees
import Socket.Credential.SequenceComposition

/-! # Uniform families of the two direct algorithms

The proof family may change all dimensions, the signature scheme,
commitments, predicate relations and algorithms with the security
parameter. Each public statement supplies its own disclosures, positions
and verifier context. This result is conditional on the explicit classes
of programs and the average role game. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed

open Independent OracleComp OracleSpec ENNReal MeasureTheory Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Description where
  F : Type
  R : Type
  U : Type
  G : Type
  PK : Type
  A : Type
  Context : Type
  [msgEq : DecidableEq F]
  L : ℕ
  N : ℕ
  P : ℕ
  width : Fin P → ℕ
  Public : Fin P → Type
  Aux : Fin P → Type
  S₀ : Type
  Y₀ : Type
  S : Fin P → Type
  Y : Fin P → Type
  c : Commitment F R U G
  dummy : F
  verify : PK → (Fin L → F) → A → Prop
  phi : ∀ i, (Fin (width i) → Fin L) → Public i → List F → Aux i → Prop
  core : Algorithms U S₀ (CoreStatement F G Context PK L N) Y₀ (AuthWitness F A R L N)
  plugins : ∀ i, Algorithms U (S i) (PredicateStatement G Context (Public i) L N (width i))
      (Y i) (EvidenceAt F R (Aux i) (width i))

namespace Description

attribute [local instance] msgEq
variable (d : Description)

def point : Point where
  F := d.F
  R := d.R
  U := d.U
  G := d.G
  PK := d.PK
  A := d.A
  Context := d.Context
  I := Statement d.F d.Context d.L d.N d.width d.Public
  L := d.L
  N := d.N
  P := d.P
  S := Slots d.S₀ d.S
  X := Slots (CoreStatement d.F d.G d.Context d.PK d.L d.N)
    (fun i => PredicateStatement d.G d.Context (d.Public i) d.L d.N (d.width i))
  Y := Slots d.Y₀ d.Y
  W := Slots (AuthWitness d.F d.A d.R d.L d.N)
    (fun i => EvidenceAt d.F d.R (d.Aux i) (d.width i))
  request := request d.verify d.phi
  commit := d.c
  dummy := d.dummy
  methods := methods (coreSystem d.c d.verify d.core) (pluginSystems d.c d.phi d.plugins)
  ports := ports _ d.c (fun _ _ => True) _ _ (corePort d.c d.verify d.phi d.core)
    (pluginPorts d.c d.verify d.phi d.plugins) (fun _ => trivial)

abbrev protocol := algorithms d.c d.verify d.phi d.core d.plugins d.dummy
abbrev Reader (T : Type) := Individual.Extractor Unit
  (d.U × Parameters (Slots d.S₀ d.S)) T ((Fin d.L → d.F) × d.A × Parameters d.Aux)
abbrev task := game d.c d.verify d.phi d.core d.plugins

end Description

namespace Family
variable (d : ℕ → Description)

abbrev args := fun n => (d n).point
abbrev Outputs (T : ℕ → Type) := ∀ n, (d n).Reader (T n)

structure Policy where
  joint : ∀ T, Sequence.Writers (args d) T → Prop
  localClient : ∀ D, Sequence.Locals (args d) D → Prop
  recover : ∀ T, Sequence.Writers (args d) T → Outputs d T → Prop
  read : ∀ D, Sequence.Locals (args d) D → Sequence.LocalReaders (args d) D → Prop
  bind : Sequence.Reporters (args d) → Prop

variable (a : Policy d)

def strip {T : ℕ → Type} (e : Sequence.Readers (args d) T) : Outputs d T :=
  fun n => Typed.read (d n).c (d n).verify (d n).phi (d n).core (d n).plugins (e n)

def rules : Sequence.Policy (args d) where
  joint := a.joint
  localClient := a.localClient
  recover _ p e := a.recover _ p (strip d e)
  read := a.read
  bind := a.bind

def Knowledge : Prop :=
  ∀ T b, a.joint T b → ∃ r, a.recover T b r ∧
    negligible fun n => (d n).task.error (pure ()) (b n) (r n)

def Perfect : Prop := ∀ n, (d n).protocol.Complete
def Statistical : Prop := ∃ δ, negligible δ ∧ ∀ n, (d n).protocol.Private (δ n)

theorem knowledge (ok : Sequence.Knowledge (args d) (rules d a)) : Knowledge d a := by
  intro T b hb
  obtain ⟨r, hr, small⟩ := ok T b hb
  refine ⟨strip d r,hr,negligible_of_eventuallyLE ?_ small⟩
  exact Eventually.of_forall fun n => Typed.miss (d n).c (d n).verify (d n).phi
    (d n).core (d n).plugins (b n) (r n)

theorem composition
    (poly : Cslib.PolynomiallyBounded fun n => (d n).P+1)
    (closure : Sequence.Closed (args d) (rules d a))
    (readers : Sequence.RandomRole (args d) (rules d a))
    (binding : Sequence.Secure (args d) (rules d a))
    (hide : ∀ n, (d n).c.PublicHiding)
    (h : ∀ n i, ((d n).point.methods i).proof.Complete)
    (δ : Sequence.Rates (args d)) (small : negligible (Sequence.mean (args d) δ))
    (priv : ∀ n i, ((d n).point.methods i).proof.Private (δ n i)) :
    Perfect d ∧ Knowledge d a ∧ Statistical d := by
  obtain ⟨ok,k,err,smallErr,sim⟩ :=
    Sequence.compose (args d) (rules d a) poly closure readers binding hide h δ small priv
  exact ⟨fun n => perfect (d n).c (d n).verify (d n).phi
      (d n).core (d n).plugins (d n).dummy (ok n),
    knowledge d a k,err,smallErr,fun n => private_view (d n).c (d n).verify
      (d n).phi (d n).core (d n).plugins (d n).dummy _ (sim n)⟩

end Family

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
