-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateIssuer

/-! Recover the wallet's algebraic credential type from the validity and holder
pairs. The predicate named Issued in this wallet is an equation, not a log. -/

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

variable (a : Proof BLSScalar) (u : HolderProof BLSScalar)
local notation "W" => read o.validity a

def recovered : Credential :=
  ⟨recoveredCredential S W, issuerExponent W, holderRead o.holder u - W 4, message W⟩

/-- The factor follows from the first validity equation and D ≠ 0.
The holder scalar explains the holder point inside the recovered tag equation. -/
theorem recovered_issued (H : Address → FieldWord) (x : BLSScalar)
    (accepted : verify p d n hash H x o = true)
    (validity : (compact S).TranscriptPair S o.validity a)
    (holder : (holderCompact S).TranscriptPair S o.holder u)
    (r₁ : W 1 ≠ 0) (r₃ : W 2 ≠ 0) :
    Issued p (recovered p d n hash o a u) x ∧
    holderPoint S W = (recovered p d n hash o a u).holder • p.holderBase ∧
    Opens p.pg o.points.commitment ((recovered p d n hash o a u).value, opening W) := by
  obtain ⟨key,issuer,_,base,_⟩ := accepted_key p d n hash o H x accepted
  obtain ⟨opens,auth,tag,point⟩ :=
    combined S x o.validity a validity o.holder u holder issuer r₁ r₃
  have D : (S).D ≠ 0 := (of_decide_eq_true validity.1).2
  have factor : x + issuerExponent W ≠ 0 := by
    have eq := ((represents S W).mp (pair_represents S o.validity a validity)).1
    have sm : (x + issuerExponent W) • (S).A = W 1 • (S).D := by
      unfold issuerExponent
      rw [add_smul, neg_smul, ← issuer, eq]
      abel
    intro zero
    rw [zero, zero_smul] at sm
    exact smul_ne_zero r₁ D sm.symm
  refine ⟨⟨key,base,of_decide_eq_true holder.1,tag,factor,?_⟩,point,opens⟩
  unfold KeyedCredential at auth
  rw [point] at auth
  exact auth

end DeviceBinding.SharpDate
