-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePorts
import Socket.Credential.BbsPublic

namespace DeviceBinding.BbsDate.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {L N : ℕ} {Msg : Type} (C : Config L N Msg)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "Output" => Packet L N Msg
local notation "I" => C.setup.issuerModel sample key sign
local notation "V" => C.ports pair
local notation "S" => setting V C.check

def bbs : ScalarCorePort (V 0) I C.pg where
  sg := C.setup.generators
  commitments s := List.ofFn s.fields.commitments
  committedIndexes _ := List.ofFn C.indexes
  disclosed s := bbsSocketDisclosures L (s.fields.native (C.request s.nonce.val))
  domain s := s.fields.domain
  pk _ := C.issuer
  extract s := extractBbsCore (C.pairing pair) (s.fields.socketView (C.request s.nonce.val))
  sound k s a b honest h := by
    change (bbsPortFs (C.request s.nonce.val) (C.pairing pair)).TranscriptPair s.fields a b at h
    exact extractBbsCore_sound (C.pairing pair) (s.fields.socketView (C.request s.nonce.val))
      (congrArg ConfiguredBbsPublicKey.point honest) nd (bbsPortFs_pair _ _ h)

local notation "B" => C.bbs pair sample key sign nd
local notation "X" => socket V C.check C.pg B (C.plugin pair)
local notation "Disc" => (fun z : Decorated Output => Packet.disclosed (Prod.fst z))
local notation "Y" => Bbs.adapter X C.encode C.admits Disc

theorem linked : IssLink X C.encode C.admits := by
  intro M o p _
  fin_cases p
  change ([C.date.position.val].filterMap fun b =>
    ((List.ofFn C.indexes)[b]?).map fun j => C.encode (M j)).length = 1
  simp [List.getElem?_ofFn,C.date.position.isLt]

theorem sound : (Y).Sound := by
  refine Bbs.sound X C.encode C.admits Disc (coreSound _ _ _ _ _) (plugSound _ _ _ _ _)
    (wired _ _ _ _ _ ?_) ?_ ?_ (C.linked pair sample key sign nd)
  · intro o _
    exact C.date.wired C.pg (C.dateView o) o.statement.fields.commitments rfl
  · intro z hz
    exact ((C.check_iff _).mp hz).2.1
  · intro z hz
    exact ((C.check_iff _).mp hz).1

theorem shape (o : Decorated Output) (h : (S).ok o = true) : (Y).frame.SetLayout o := by
  have v := ((C.check_iff _).mp h).2.2
  refine ⟨C.unique,v.1,v.2,?_⟩
  intro p
  fin_cases p
  change ([C.date.position.val].filterMap fun b => (List.ofFn C.indexes)[b]?).Nodup
  simp [List.getElem?_ofFn,C.date.position.isLt]

end DeviceBinding.BbsDate.Config
