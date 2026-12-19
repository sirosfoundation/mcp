-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IncrementBound
import Socket.Credential.IncrementSimulation
import Socket.Credential.IncrementReal

/-! # Privacy under addition on existing committed positions

The old guarantee is for the whole view. Only the added predicate needs
a local guarantee. Fix the two algorithms before quantifying over the
extended statements and witnesses. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue Exchange.Shared
attribute [local instance] Description.msgEq

variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Issue.Stmt (install d e)) (pk : d.PK)
variable (w : Visible.Witness (install d e))

abbrev extraSystem := pluginSystems (D).c (D).phi (D).plugins (0 : Fin (d.P+1))

theorem oneOpening (ok : (D).task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (extraSystem d e).proof.Private δ) (t : State d) :
    distance (real d e z w t) (add d e z (showOld d e z w t)) ≤ δ := by
  let v := showOld d e z w t
  exact (distance_map (insert d e v) _ _).trans
    (atRole D z w.1 w.2.2 (0 : Fin (d.P+1)) (ok.2.2 _) t.1 t.2.1 δ safe)

/-- Only simulate the new predicate on an honest prior view. -/
theorem hybrid (ok : (D).task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (extraSystem d e).proof.Private δ) :
    distance ((D).protocol.honest () (z,pk) w)
      (d.protocol.honest () (prior d e z,pk) (before d e w) >>= add d e z) ≤ δ := by
  let : MeasurableSpace (Visible.Full D) := ⊤
  refine (measureETVDist_congr (real_law d e z pk w)
    ((start_law d e z pk w).symm.bind_left (add d e z))).trans_le ?_
  exact Session.Increment.hybrid _ _ _ _ δ
    (fun t _ => oneOpening d e z pk w ok δ safe t)

/-- The old simulation bound need hold only for this projected input. -/
theorem pointwise (s : Public d) (ε δ : ℝ≥0∞) (ok : (D).task.relation () (z,pk) w)
    (old : distance (d.protocol.honest () (prior d e z,pk) (before d e w))
      (s.run d (prior d e z) pk) ≤ ε) (safe : (extraSystem d e).proof.Private δ) :
    distance ((D).protocol.honest () (z,pk) w) ((extend d e s).run D z pk) ≤ ε + δ := by
  let : MeasurableSpace (Visible.Full D) := ⊤
  refine (measureETVDist_congr (real_law d e z pk w) (simulated d e z pk s)).trans_le ?_
  refine Session.Increment.extend _ (showOld d e z w) _ _ δ
    (fun t _ => oneOpening d e z pk w ok δ safe t) _ ε ?_
  let : MeasurableSpace (Visible.Full d) := ⊤
  exact (measureETVDist_congr (start_law d e z pk w) EvalDistEq.rfl).trans_le old

theorem privacy (s : Public d) (ε δ : ℝ≥0∞)
    (old : s.Accurate d ε) (safe : (extraSystem d e).proof.Private δ) :
    (extend d e s).Accurate D (ε + δ) :=
  fun x k a h => pointwise d e x k a s ε δ h (old _ _ _ (prior_valid d e x k a h)) safe

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
