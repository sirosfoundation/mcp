-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixRemoval

/-! # Remove and change a predicate on the covered domain -/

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

/-- Comparison witnesses are for the proof only. No private data is passed to the simulator. -/
def CoveredAt (x : Stmt d) (pk : d.PK) (v : Visible.Witness d) : Prop :=
  ∃ (y : Stmt Old) (w : Visible.Witness Old),
    (Old).task.relation () (y,pk) w ∧ prior d e y = x ∧ before d e w = v

theorem coveredPrivate (x : Stmt d) (pk : d.PK) (v : Visible.Witness d)
    (cover : CoveredAt d e x pk v) (ε : ℝ≥0∞) (old : (Old).protocol.Private ε) :
    distance (d.protocol.honest () (x,pk) v) (d.protocol.fake () (x,pk)) ≤ ε := by
  obtain ⟨y,w,ok,rfl,rfl⟩ := cover
  exact removeAt d e y pk w ε ok old

theorem removePrivacy (ε : ℝ≥0∞) (old : (Old).protocol.Private ε)
    (cover : ∀ x pk v, d.task.relation () (x,pk) v → CoveredAt d e x pk v) :
    d.protocol.Private ε := by
  rintro ⟨⟩ ⟨x,pk⟩ v ok
  exact coveredPrivate d e x pk v (cover x pk v ok) ε old

/-- Only target inputs need comparisons. The entire middle domain may be larger. -/
def CoversChange : Prop :=
  ∀ x pk v, (New).task.relation () (x,pk) v →
    CoveredAt d e (prior d f x) pk (before d f v)

theorem changePrivacy (ε δ : ℝ≥0∞) (old : (Old).protocol.Private ε)
    (cover : CoversChange d e f) (localSim : (extraSystem d f).proof.Private δ) :
    (New).protocol.Private (ε + δ) := by
  rintro ⟨⟩ ⟨x,pk⟩ v ok
  let : MeasurableSpace (Visible.Full New) := ⊤
  refine (measureETVDist_congr EvalDistEq.rfl (standard_agrees d f x pk)).trans_le ?_
  exact pointwise d f x pk v (standard d) ε δ ok
    (coveredPrivate d e _ pk _ (cover x pk v ok) ε old) localSim

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
