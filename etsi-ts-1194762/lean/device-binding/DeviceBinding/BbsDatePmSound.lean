-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmPorts
import DeviceBinding.DatePmProjection
import Socket.Credential.BbsPublic

namespace DeviceBinding.BbsDatePm.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {L N k : ℕ} {Msg : Type} (C : Config L N k Msg)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "Output" => Packet L N k Msg
local notation "I" => C.setup.issuerModel sample key sign
local notation "V" => C.ports pair
local notation "S" => setting V C.check

local notation "B" => C.bbs pair sample key sign nd
local notation "X" => socket V C.check C.pg B (C.plugins pair)
local notation "Disc" => (fun z : Decorated Output => BbsDate.Packet.disclosed (Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X C.encode C.admits Disc

theorem linked : IssLink X C.encode C.admits := by
  intro M o p ok
  fin_cases p
  · change ([C.date.position.val].filterMap fun b =>
      ((List.ofFn C.indexes)[b]?).map fun j => C.encode (M j)).length = 1
    simp [List.getElem?_ofFn,C.date.position.isLt]
  · change (C.pm.meaning.iss (C.pmView o.1)
      ((List.ofFn fun i => (C.pm.positions i).val).filterMap fun b =>
        ((List.ofFn C.indexes)[b]?).map fun j => C.encode (M j)))
    rw [DatePm.lookup_values C.indexes C.pm.positions (fun j => C.encode (M j))]
    refine ⟨List.length_ofFn,?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact C.seedRule M ok j

theorem sound : (Y).Sound := by
  refine Bbs.sound X C.encode C.admits Disc (coreSound _ _ _ _ _) (plugSound _ _ _ _ _)
    (wired _ _ _ _ _ ?_) ?_ ?_ (C.linked pair sample key sign nd)
  · intro o _ i
    fin_cases i
    · exact C.date.wired C.pg (C.dateView o) o.statement.fields.commitments rfl
    · exact C.pm.wired (C.pmView o) o.statement.fields.commitments rfl
  · intro z hz
    exact ((C.toConfig.check_iff _).mp hz).2.1
  · intro z hz
    exact ((C.toConfig.check_iff _).mp hz).1

theorem shape (o : Decorated Output) (h : (S).ok o = true) : (Y).frame.SetLayout o := by
  have v := ((C.toConfig.check_iff o.1.toPacket).mp h).2.2
  refine ⟨C.unique,v.1,v.2,?_⟩
  intro p
  fin_cases p
  · change ([C.date.position.val].filterMap fun b => (List.ofFn C.indexes)[b]?).Nodup
    simp [List.getElem?_ofFn,C.date.position.isLt]
  · exact DatePm.ordered C.indexes C.pm.positions C.unique C.uniqueSeeds

end DeviceBinding.BbsDatePm.Config
