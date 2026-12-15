-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSetting
import DeviceBinding.CredentialDeviceRegistration

/-! # Six signed positions under a typed PS core

Use the public canonical schema octets as a fixed context. The PS verifier
separately receives its own issuer point vector, envelope digest and nonce.
The existing registration supplies the typed plugin inputs and policy.
The BBS envelope does not purport to carry a PS signature or PS key. -/

namespace DeviceBinding.PSFour.Six
open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable (p : Parameters) (n : Nonce)
local notation "Base" => Parameters.base p policy.readDisclosed n
local notation "Codec" => G9.deviceCodec Base

def config : PSDatePm.Config 6 6 0 1 RawIssuerMessage where
  pg := p.ped
  base := p.bp₂
  context := encodedSchema
  pos := id
  unique := by decide
  rev := Fin.elim0
  distinct := by simp
  disjoint := by simp
  date := date
  encode := policy.encode
  admits := policy.admits
  pm := p.pm
  uniqueSeeds := by simp [Parameters.pm]
  seedRule := CredentialDevice.seedSix p

noncomputable def setup : Setup 6 6 0 1 4 RawIssuerMessage TomPoint cfg where
  C := config p
  codec := Codec
  distinct := (CredentialDevice.slotsSix p n).2.2
  admitted := CredentialDevice.issuedSix p n
  order := p256_order_annihilates
  messageHash := deviceSignatureRepresentative ∘ p.digest
  G := tomGT
  H := tomHT
  digest := p.digest
  readNonce s := (deviceNonce Base s).map octets

local notation "S" => setup p n

theorem layout :
    (S).C.context = encodedSchema ∧
    (S).C.pos (S).C.date.position = 0 ∧
    (S).C.pos ((S).C.pm.positions 0) = 1 ∧
    List.ofFn ((S).C.pos ∘ (S).codec.request.corePosition) = [2,3,4,5] := by
  exact ⟨rfl,rfl,rfl,by change List.ofFn limb = [2,3,4,5]; decide⟩

theorem read (s : (atNonce Base n.val).codec.Stmt) :
    (S).readNonce (toDeviceStmt Base s) = some (octets n.val) := by
  change (deviceNonce Base (toDeviceStmt Base s)).map octets = _
  rw [deviceNonce_original]
  rfl

theorem raw (d : {s : P256Scalar // s ≠ 0}) :
    (S).C.admits (rawMessages d) ∧ (S).C.encode ∘ rawMessages d = messages d ∧
    IsDeviceEncoding cfg.bx (CredentialDevice.limbsOf (cfg := cfg) (S).codec
      (S).C.pos (messages d)) :=
  ⟨raw_admitted d,raw_encode d,(CredentialDevice.actualSix p n d).2.2.2.2.1⟩

end DeviceBinding.PSFour.Six
