-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.IndexedComposition
import Socket.Credential.Pair

/-! A credential can need several challenges. The two readers take only
their own public evidence. Admission and the successful log enter later. -/

namespace Socket.Credential.Blocks
open Star

variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L}
    [Field F] [AddCommGroup G] [Module F G]

/-- A public credential reader. The keyed test is evaluated by the scorer. -/
structure Core (X : Frame I G Msg Out P) (C : Type) where
  read : Out → C → I.Result
  accepts : I.Key → Out → Prop
  evidence : Out → C → Prop
  sound : ∀ k o c, accepts k o → evidence o c →
    X.BoundTo k o ∧ X.CoreHolds k o (read o c)

/-- Joint qualification refers only to the meanings and local statements. -/
structure Family (X : Frame I G Msg Out P) (R : Type) where
  read : Out → R → X.Results
  evidence : Out → R → Prop
  sound : ∀ o r, evidence o r → X.PluginsHold o (read o r)

variable {C R : Type} {X : Frame I G Msg Out P}
    (K : Core X C) (A : Family X R) (k : I.Key) (o : Out) (c : C) (r : R)

theorem knowledge (accepted : K.accepts k o) (auth : K.evidence o c)
    (plugins : A.evidence o r) (wired : X.Wired o) (unique : (X.indices o).Nodup)
    (domains : ∀ v, K.read o c = .inl v →
      I.verifies k (I.domain (I.pk k)) v.values v.witness → X.Domains o v.values) :
    (∃ v, K.read o c = .inl v ∧ X.JointWitness k o v (A.read o r)) ∨
      X.Alternative k o (K.read o c) (A.read o r) := by
  obtain ⟨b,h⟩ := K.sound k o c accepted auth
  exact X.indexedConditional k o _ _ b wired unique h (A.sound o r plugins) domains

theorem issued (accepted : K.accepts k o) (auth : K.evidence o c)
    (plugins : A.evidence o r) (wired : X.Wired o) (unique : (X.indices o).Nodup)
    (log : List (Fin L → Msg)) (admitted : ∀ M ∈ log, X.admits M)
    (link : ∀ M, X.admits M → X.Linked M o) :
    (∃ v M, K.read o c = .inl v ∧ X.scan log v.values = some M ∧ M ∈ log ∧
      X.admits M ∧ v.values = X.enc ∘ M ∧ (∀ a ∈ X.disclosed o, M a.1 = a.2) ∧
      X.JointWitness k o v (A.read o r)) ∨
    X.Forgery k log (K.read o c) ∨ X.Collision o log ∨
    X.Alternative k o (K.read o c) (A.read o r) := by
  obtain ⟨b,h⟩ := K.sound k o c accepted auth
  exact X.indexedAttribution k o _ _ log admitted link b wired unique h (A.sound o r plugins)

end Socket.Credential.Blocks
