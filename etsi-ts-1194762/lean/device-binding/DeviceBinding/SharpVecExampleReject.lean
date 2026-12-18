-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecDisclosure
import DeviceBinding.SharpVecReordered
import DeviceBinding.SharpVecExampleShow

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Online Online.Common OracleComp OracleSpec
variable (b : SharpDate.Fixture.Basis) (hash : Digest 5 2 2) (n : PluginNonce)
variable (o : Packet 5 2 2)

def reversed : Packet 5 2 2 := { o with disclosed := ![2,1] }

/-- In the original order every eligible row displays [1,2].
This does not say the verifier rejects all incorrect claimed packets. -/
theorem reversed_unsupported (z : View 5 2 2 BLSScalar) (rows : TwoRows b z)
    (k : BLSScalarˣ) :
    ¬ Keyed.Supported ((registration b).parameters k) k policy z.1.log (reversed o) := by
  obtain ⟨a,c,log,_,_,ha,hc,_⟩ := rows
  apply Keyed.no_explanation
  intro u hu
  rw [log] at hu
  rcases List.mem_cons.mp hu with rfl | hu
  · refine ⟨0,?_⟩
    rw [ha.2.2.1]
    exact (by decide : (1 : BLSScalar) ≠ 2)
  · obtain rfl := List.mem_singleton.mp hu
    refine ⟨0,?_⟩
    rw [hc.2.2.1]
    exact (by decide : (1 : BLSScalar) ≠ 2)

theorem reversed_keys (shown : o.disclosed = ![1,2]) :
    Replay.key (config b) n hash o 0 ≠ Replay.key (config b) n hash (reversed o) 0 ∧
    Replay.key (config b) n hash o 1 ≠ Replay.key (config b) n hash (reversed o) 1 := by
  have mismatch : o.disclosed ≠ (reversed o).disclosed := by
    intro eq
    exact (by decide : (1 : BLSScalar) ≠ 2) (congrFun (shown.symm.trans eq) 0)
  have no := fun h =>
    mismatch (Keyed.same_front (config b) n hash o (config b) n hash (reversed o) h).2.2.1
  exact ⟨fun h => no (.inl h),fun h => no (.inr h)⟩

/-- Slot one is wired to signed position three. An opening to the
expiry attribute (position two) instead would produce the tested
relation, even when both attributes are hidden. -/
theorem other_attribute (k : BLSScalarˣ) (side : Bool)
    (s : Siblings 5 2) (w : Credential 5) (rho : Fin 2 → BLSScalar)
    (good : Keyed.Valid ((registration b).parameters k) n hash o s k w rho)
    (values : w.value = raw side) (r : BLSScalar)
    (op : Opens (registration b).pg (o.points.commitments 1) (w.value 2,r)) :
    Keyed.PedTest ((registration b).parameters k) (w.value 3 - w.value 2,rho 1 - r) := by
  have ne : w.value 3 ≠ w.value 2 := by rw [values]; cases side <;> decide
  exact (Keyed.wrong_position _ _ _ _ _ _ _ _ good 1 2 r op).resolve_left ne

theorem different_installation (u : Packet 5 2 2) :
    Replay.key (config b) n hash o 0 ≠ Replay.key (Reordered.replacement b) n hash u 0 ∧
    Replay.key (config b) n hash o 1 ≠ Replay.key (Reordered.replacement b) n hash u 1 := by
  have ne : config b ≠ Reordered.replacement b := by
    intro eq
    exact Reordered.positions.2.2.1 (congrArg (fun p => p.date.position) eq.symm)
  have no := fun h =>
    ne (Keyed.same_front (config b) n hash o (Reordered.replacement b) n hash u h).1
  exact ⟨fun h => no (.inl h),fun h => no (.inr h)⟩

end DeviceBinding.SharpVec.Honest.Example
