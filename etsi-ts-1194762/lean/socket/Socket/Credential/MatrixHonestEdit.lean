-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixPrivacyEdit
import Socket.Credential.MatrixConditional

/-! # Removal and replacement on the domain of the target request -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Shared
variable (d : Description) (e f : Extra d)
local notation "Old" => (install d e)
local notation "New" => (install d f)

theorem coveredFailure (x : Stmt d) (pk : d.PK) (v : Visible.Witness d)
    (cover : CoveredAt d e x pk v) (F : ℝ≥0∞) (safe : (Old).protocol.Failure F) :
    Reliability.whole d x pk v ≤ F := by
  obtain ⟨y,w,ok,rfl,rfl⟩ := cover
  have bound : Reliability.whole Old y pk w ≤ F := safe () (y,pk) w ok
  rw [rejection_split] at bound
  exact le_trans le_self_add bound

theorem removeFailure (F : ℝ≥0∞) (old : (Old).protocol.Failure F)
    (cover : ∀ x pk v, d.task.relation () (x,pk) v → CoveredAt d e x pk v) :
    d.protocol.Failure F := by
  rintro ⟨⟩ ⟨x,pk⟩ v ok
  exact coveredFailure d e x pk v (cover x pk v ok) F old

theorem changeFailure (F δ : ℝ≥0∞) (old : (Old).protocol.Failure F)
    (cover : CoversChange d e f) (localOk : FailureOn d f δ) (hf : F ≤ 1) (hd : δ ≤ 1) :
    (New).protocol.Failure (F + (1-F) * δ) := by
  rintro ⟨⟩ ⟨x,pk⟩ v ok
  exact conditionalAt d f x pk v ok F δ
    (coveredFailure d e _ pk _ (cover x pk v ok) F old) localOk hf hd

theorem changeHonest (F δ ε σ : ℝ≥0∞)
    (old : (Old).protocol.Failure F) (privateOld : (Old).protocol.Private ε)
    (cover : CoversChange d e f) (localOk : FailureOn d f δ)
    (localSim : (extraSystem d f).proof.Private σ) (hf : F ≤ 1) (hd : δ ≤ 1) :
    (New).protocol.Failure (F + (1-F) * δ) ∧ (New).protocol.Private (ε + σ) :=
  ⟨changeFailure d e f F δ old cover localOk hf hd,
   changePrivacy d e f ε σ privateOld cover localSim⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
