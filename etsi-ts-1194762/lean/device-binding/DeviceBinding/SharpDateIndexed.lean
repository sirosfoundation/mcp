-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateIssuer
import DeviceBinding.SharpDateFrame

/-! The singleton frame joins independently produced local outputs. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential Socket.Credential.BbsSharp
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (o : Packet)

local notation "F" => front p d n hash o.points
local notation "S" => Front.statement (front p d n hash o.points)
local notation "X" => dateFrame p d n hash o
variable (a : Proof BLSScalar) (b : DateProof)
local notation "W" => read o.validity a
local notation "R" => dateResults p d n hash o b
local notation "E" => coreReturn S p.issuerBase W

/-- The DATE premise is a transcript pair only. Its domain is the
one-element shape, so the guard never assumes a bound on the message. -/
theorem indexed_date (H : Address → FieldWord) (x : BLSScalar)
    (accepted : verify p d n hash H x o = true)
    (validity : (compact S).TranscriptPair S o.validity a)
    (datePair : (d.fs p.pg).TranscriptPair (F).dateView o.date b)
    (r₁ : W 1 ≠ 0) (r₃ : W 2 ≠ 0) :
    (∃ v, E = .inl v ∧ (X).JointWitness x o v R) ∨ (X).Alternative x o E R := by
  obtain ⟨key,issuer,_⟩ := accepted_key p d n hash o H x accepted
  apply (X).indexedConditional x o E R ⟨key,rfl⟩ (dateWired p d n hash o)
  · change ([0] : List (Fin 1)).Nodup
    simp
  · unfold Frame.CoreHolds coreReturn
    exact ⟨.cons (extracted_opening S o.validity a validity) .nil, rfl,
      by simp [dateFrame], keyed_credential S x o.validity a validity issuer r₁,
      credential_nonzero S o.validity a validity r₁ r₃⟩
  · exact dateHolds p d n hash o b datePair
  · exact fun v _ _ => dateDomain p d n hash o v.values

end DeviceBinding.SharpDate
