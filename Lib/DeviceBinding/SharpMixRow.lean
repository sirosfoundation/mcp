-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeSix
import Socket.Credential.MultiRefusal

/-! Keep the random holder scalar in the internal request only. The issuer receives the point and the raw vector. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)

abbrev Item (L : ℕ) (Raw : Type) := BLSScalar × Honest.Online.Ask L Raw

def pack (m : Item L Raw) (r : Signature) : Honest.Entry L Raw :=
  ⟨p.issuer,p.domain,m.2.2,(m.2.1,pol.encode ∘ m.2.2),r⟩

theorem exactRow (m : Item L Raw) (d : BLSScalar) :
    (reply p x pol (m.2,d)).map (pack p pol m) = entry p x pol (m.2,d) := by
  unfold reply
  cases E : entry p x pol (m.2,d) with
  | none => rfl
  | some a =>
    change issue p x pol m.2.2 m.2.1 d = some a at E
    have H := (exact_entry p x pol m.2.2 m.2.1 d E).2
    rcases H with ⟨h₁,h₂,h₃,_,_,hp,hv,_⟩
    have he : a.input = (m.2.1,pol.encode ∘ m.2.2) := Prod.ext hp hv
    cases a
    simp_all [pack]

end DeviceBinding.SharpVec.WithPm.Mixed
