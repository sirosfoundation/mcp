-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixPrivacyEdit
import Socket.Credential.MatrixHonestEdit

/-! # Limit new local privacy to reachable commitment parameters -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Shared
variable (d : Description) (e f : Extra d)
local notation "D" => (install d e)
def PrivateOn (δ : ℝ≥0∞) : Prop :=
  ∀ u ∈ support d.c.setup, ∀ x a, (extraSystem d e).task.relation u x a →
    distance ((extraSystem d e).proof.honest u x a) ((extraSystem d e).proof.fake u x) ≤ δ

theorem onSupport (z : Stmt D) (pk : d.PK) (w : Visible.Witness D)
    (ε δ : ℝ≥0∞) (ok : (D).task.relation () (z,pk) w)
    (old : distance (d.protocol.honest () (prior d e z,pk) (before d e w))
      (d.protocol.fake () (prior d e z,pk)) ≤ ε) (safe : PrivateOn d e δ) :
    distance ((D).protocol.honest () (z,pk) w) ((D).protocol.fake () (z,pk)) ≤ ε + δ := by
  let : MeasurableSpace (Visible.Full D) := ⊤
  refine (measureETVDist_congr (real_law d e z pk w) (standard_law d e z pk)).trans_le ?_
  refine Session.Increment.extend _ (showOld d e z w) _ _ δ ?_ _ ε ?_
  · intro t ht
    have hu : t.1 ∈ support d.c.setup := by
      simp only [start,mem_support_bind_iff,mem_support_pure_iff] at ht
      obtain ⟨u,hu,r,_,a,_,b,_,h⟩ := ht
      subst t
      exact hu
    let v := showOld d e z w t
    let j : Fin (d.P+1) := 0
    exact (distance_map (insert d e v) _ _).trans
      (safe t.1 hu (predicateInput z j v.2.1) (evidence D z w.1 w.2.2 t.2.1 j)
        ⟨fun _ => rfl,ok.2.2 j⟩)
  · let : MeasurableSpace (Visible.Full d) := ⊤
    exact (measureETVDist_congr (start_law d e z pk w) EvalDistEq.rfl).trans_le old

theorem changeOnSupport (ε δ : ℝ≥0∞) (old : (D).protocol.Private ε)
    (cover : CoversChange d e f) (localSim : PrivateOn d f δ) :
    (install d f).protocol.Private (ε + δ) := by
  rintro ⟨⟩ ⟨x,pk⟩ v ok
  exact onSupport d f x pk v ε δ ok (coveredPrivate d e _ pk _ (cover x pk v ok) ε old) localSim

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
