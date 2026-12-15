-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixPacket
import DeviceBinding.PSFourVerifier
import DeviceBinding.G2ScalarReadTransport

/-! # Three unchanged verifier queries at all mixed answers

The new PS slot gets its own challenge. No agreement between credential
addresses is required, and the digest is that of the retained envelope. -/

namespace DeviceBinding.PSFour.Six
open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable (p : Parameters) (n : Nonce)
local notation "Base" => Parameters.base p policy.readDisclosed n
local notation "Codec" => G9.deviceCodec Base
local notation "S" => setup p n

local notation "Output" => RegisteredWireOutput Base date p.pm p.digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "D" => runtimeDevicePort Base O
variable (o : RegisteredWireOutput (p.base policy.readDisclosed n) date p.pm p.digest) (pk : PS.Public BlsG2 6) (auth : PS.Proof BLSScalar BlsG1 6 6)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) {profile : Profile}
local notation "R" => packet p n o pk auth
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts Base e p.bp₂ O W date p.pm (originalScalarReads Base date p.pm p.digest)
local notation "M" => (deviceSignatureRepresentative ∘ p.digest)
local notation "keyAt" => keys Codec V D
local notation "checkAt" => nativeCheckAt (profile := profile) Codec V D
  p256_order_annihilates M p.ped tomGT tomHT
local notation "Answer" => MixedChallenge profile 4 cfg.reps cfg.bc
local notation "verdict" => nativeAccepts (profile := profile) Codec V D
  p256_order_annihilates M p.ped tomGT tomHT (fun _ => true) (fun _ => True)
local notation "P" => Setup.setting (profile := profile) S e

variable (a : Fin 4 → MixedChallenge profile 4 cfg.reps cfg.bc)
local notation "z" => (R,a)

theorem sameQueries (i : Fin 3) :
    (P).hashOf i.succ z = Sum.inr (keyAt i.succ o) := by
  obtain ⟨hd,hp⟩ := plugins p n o pk auth
  fin_cases i
  · change Sum.inr (scalarKey 1 (date.payload ((S).C.dateView (R).scalar)
      ((date.fs p.ped).firstMsg ((S).C.dateView (R).scalar) o.scalarResult.dateProof))) =
      Sum.inr (keyAt 1 o)
    rw [hd]; rfl
  · change Sum.inr (scalarKey 2 (p.pm.payload ((S).C.pmView (R).scalar)
      ((p.pm.fs p.ped).firstMsg ((S).C.pmView (R).scalar) o.scalarResult.pseudonymProof))) =
      Sum.inr (keyAt 2 o)
    rw [hp]; rfl
  · rfl

variable [DecidableEq (MixedChallenge profile 4 cfg.reps cfg.bc)]

theorem sameChecks (i : Fin 3) :
    ((P).fs i.succ).accepts ((P).stmt i.succ z) ((P).proof i.succ z) (a i.succ) =
      checkAt i.succ o (mixedReply (keyAt i.succ o) (a i.succ)) := by
  obtain ⟨hd,hp⟩ := plugins p n o pk auth
  fin_cases i
  · refine (mixedScalar_accepts (date.fs p.ped) ((S).C.dateView (R).scalar)
      o.scalarResult.dateProof (a 1)).trans ?_
    rw [hd]
    rfl
  · refine (mixedScalar_accepts (p.pm.fs p.ped) ((S).C.pmView (R).scalar)
      o.scalarResult.pseudonymProof (a 2)).trans ?_
    rw [hp]
    rfl
  · classical
    change (decide (nativeDeviceChecks p256_order_annihilates M p.ped tomGT tomHT _ _) &&
      decide (a 3 = a 3)) = _
    simp only [decide_true, Bool.and_true]
    rfl

end DeviceBinding.PSFour.Six
