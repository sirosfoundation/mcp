-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.CompositeKnowledge
import Socket.Credential.ReplaceAuthentication

/-! # Building the joint game directly from local methods

A method knows only its own public statement, verifier and witness.
A port states how to supply that statement and how to transfer honest
and extracted witnesses. Commitments and their ordered views are
computed once. Setup and verification agreement hold by construction. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I : Type} {L N P : ℕ}
    (q : I → Request F PK A Context L N P) (c : Commitment F R U G)
    {S X Y W : Fin (P+1) → Type}

structure Method (U S X Y W : Type) where
  setup : ProbComp S
  relation : U → X → W → Prop
  check : U → S → X → Y → Prop
  prove : S → U → X → W → ProbComp Y
  simulated : ProbComp S
  simulate : S → U → X → ProbComp Y

namespace Method

variable {U S X Y W : Type} (a : Method U S X Y W)

def task : Individual.Task U S X Y W where
  setup _ := id <$> a.setup
  check := a.check
  relation := a.relation

def proof : SystemProof a.task where
  setup := a.setup
  independent _ := by simp [task]
  prove := a.prove
  simulated := a.simulated
  simulate := a.simulate

end Method

structure Port (i : Fin (P+1)) {S X Y W : Type} (a : Method U S X Y W) where
  input : I → PK → (Fin N → G) → X
  write : ∀ x, Evidence (q x) R i → W
  read : ∀ x, W → Evidence (q x) R i
  honest : ∀ u x pk v t, Local (q x) c u pk i v t.1 t.2 →
    a.relation u (input x pk v) (write x t)
  extract : ∀ u x pk v w, a.relation u (input x pk v) w →
    Local (q x) c u pk i v (read x w).1 (read x w).2

variable (a : ∀ i, Method U (S i) (X i) (Y i) (W i))
    (p : ∀ i, Port q c i (a i))

def ceremony := Ceremony.publicDraw U (fun i => (a i).setup)

def build : Protocol F R U G PK A Context I L N P S S Y (ceremony a) where
  request := q
  system x := {
    params := (ceremony a).params
    prove u pk i h v o w :=
      (a i).prove h u ((p i).input x pk v.1.2) ((p i).write x (o,w))
    check u pk i h v := (a i).check u h ((p i).input x pk v.1.2) }
  same _ := rfl

def installed (i : Fin (P+1)) : Installed (build q c a p) c i (a i).task where
  statement := (p i).input
  decode := (p i).read
  params _ := rfl
  accept _ _ _ _ _ _ h := h
  sound := (p i).extract
  proof := (a i).proof
  encode := (p i).write
  valid := (p i).honest
  backwards _ _ _ _ _ _ h := h
  prove _ _ _ _ _ _ _ := .rfl

theorem verify_iff (x : I) (u : U) (pk : PK) (v : Fin N → G)
    (h : Parameters S) (y : Parameters Y) :
    accepted (q x) ((build q c a p).system x) u pk (v,Independent.zip h y) ↔
      ∀ i, (a i).check u (h i) ((p i).input x pk v) (y i) := Iff.rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
