-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWallet
import DeviceBinding.SharpDateRecovered

/-! Exact identities for the two public BBS# readers on honest
responses. Each pair uses a common tape and distinct effective scalar
challenges. The validity pair supplies the shift and opening. The
holder pair supplies the blinded scalar. Neither public reader takes
the honest coins, credential or issuer key. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential.BbsSharp

theorem read_response (v m : Fin 6 → BLSScalar) (c c' : BLSScalar)
    (diff : c ≠ c') :
    read (honestProof v m c) (honestProof v m c') = v := by
  change (c - c')⁻¹ • ((m + c • v) - (m + c' • v)) = v
  rw [add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr diff)]

theorem read_holder (h t c c' : BLSScalar) (diff : c ≠ c') :
    holderRead (honestHolder h t c) (honestHolder h t c') = h := by
  change (c - c')⁻¹ * ((t + c * h) - (t + c' * h)) = h
  rw [add_sub_add_left_eq_sub,← sub_mul,inv_mul_cancel_left₀ (sub_ne_zero.mpr diff)]

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (w : Credential) (r : Draw d) (o : Packet)
    (v : Proof BLSScalar) (u : HolderProof BLSScalar)

local notation "S" => Front.statement (front p d n hash o.points)
local notation "W" => read o.validity v

structure ExactRead : Prop where
  vector_eq : W = secrets w r.t r.rho
  blinded_eq : holderRead o.holder u = w.holder + r.t.shift
  first_ne : W 1 ≠ 0
  third_ne : W 2 ≠ 0
  tag_eq : recoveredCredential S W = w.tag
  exponent_eq : issuerExponent W = w.exponent
  scalar_eq : holderRead o.holder u - W 4 = w.holder
  point_eq : holderPoint S W = w.holder • p.holderBase
  message_eq : message W = w.value
  opening_eq : opening W = r.rho
  credential_eq : recovered p d n hash o v u = w
  opens : Opens p.pg o.points.commitment (message W,opening W)

theorem exact_read (points : o.points = walletPoints p n w r.t r.rho)
    (vector : W = secrets w r.t r.rho)
    (blind : holderRead o.holder u = w.holder + r.t.shift) :
    ExactRead p d n hash w r o v u := by
  have tag : recoveredCredential S W = w.tag := by
    rw [points,vector]
    change ((r.t.r₂ : BLSScalar)⁻¹ / (r.t.r₁ : BLSScalar)) •
      (((r.t.r₁ : BLSScalar) * (r.t.r₂ : BLSScalar)) • w.tag) = w.tag
    rw [← mul_smul,← mul_assoc,div_mul_cancel₀ _ r.t.r₁.ne_zero,
      inv_mul_cancel₀ r.t.r₂.ne_zero,one_smul]
  have exp : issuerExponent W = w.exponent := by rw [vector]; exact neg_neg w.exponent
  have scalar : holderRead o.holder u - W 4 = w.holder := by
    rw [blind,vector]
    exact add_sub_cancel_right _ _
  have msg : message W = w.value := by rw [vector]; exact neg_neg w.value
  have op : opening W = r.rho := by rw [vector]; exact neg_neg r.rho
  refine ⟨vector,blind,?_,?_,tag,exp,scalar,?_,msg,op,?_,?_⟩
  · rw [vector]
    exact r.t.r₁.ne_zero
  · rw [vector]
    exact inv_ne_zero r.t.r₂.ne_zero
  · rw [points,vector]
    change (w.holder + r.t.shift) • p.holderBase - r.t.shift • p.holderBase = _
    rw [add_smul,add_sub_cancel_right]
  · unfold recovered
    rw [tag,exp,scalar,msg]
  · rw [points,msg,op]
    rfl

end DeviceBinding.SharpDate.Honest
