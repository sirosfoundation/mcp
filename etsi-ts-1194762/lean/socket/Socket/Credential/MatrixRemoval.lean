-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementProtocol

/-! # Forgetting the added proof in both public experiments -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Shared
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Issue.Stmt (install d e)) (pk : d.PK)

theorem erased_fake :
    erase d e <$> (D).protocol.fake () (z,pk) =ᵈ d.protocol.fake () (prior d e z,pk) := by
  refine (((standard_agrees d e z pk).trans
    (simulated d e z pk (standard d))).map (erase d e)).trans ?_
  rw [map_bind]
  let q := (standard d).run d (prior d e z) pk
  refine EvalDistEq.trans ?_ (show q >>= pure =ᵈ q by rw [bind_pure])
  refine EvalDistEq.bind_right q fun v => ?_
  unfold add
  erw [Functor.map_map, map_eq_bind_pure_comp]
  simp only [Function.comp_def,erase_insert]
  exact EvalDistEq.bind_const _ _

theorem removeAt (w : Visible.Witness D) (ε : ℝ≥0∞)
    (ok : (D).task.relation () (z,pk) w) (safe : (D).protocol.Private ε) :
    distance (d.protocol.honest () (prior d e z,pk) (before d e w))
      (d.protocol.fake () (prior d e z,pk)) ≤ ε := by
  let : MeasurableSpace (Visible.Full d) := ⊤
  refine (measureETVDist_congr (projection d e z pk w) (erased_fake d e z pk)).symm.trans_le ?_
  exact (distance_map (erase d e) _ _).trans (safe () (z,pk) w ok)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
