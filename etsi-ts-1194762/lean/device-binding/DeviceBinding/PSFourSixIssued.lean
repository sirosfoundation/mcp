-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixPacket
import Socket.Credential.PSHonest

/-! # The fresh PS signing equation at the original six commitments

The issuer signs the raw six-vector encoding before any challenge is
chosen. Supply the actual commitment blindings for a constructive use.
The correctness equation and reconstructed first message are checked
for every field word and every nonzero rerandomizer. -/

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
variable (o : RegisteredWireOutput (p.base policy.readDisclosed n) date p.pm p.digest)

open G2
variable (sk : PS.Secret BLSScalar 6)
    (d : {s : P256Scalar // s ≠ 0}) (h : {b : BlsG1 // b ≠ 0})
    (r : Fin 6 → BLSScalar) (ρ : BLSScalarˣ) (t : BLSScalar) (mask : PS.Secrets BLSScalar 6 6)
local notation "pk" => PS.publicKey p.bp₂ sk
local notation "sig" => PS.sign sk (messages d) h.val
local notation "pts" => PS.blind sig (ρ : BLSScalar) t
local notation "word" => G2.scalarAnswer
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def response (a : FieldWord) :=
  PS.respond pts mask (messages d,t,r) (word a)

variable (a : FieldWord)
local notation "pi" => response sk d h r ρ t mask a
local notation "u" => packet p n o pk pi
local notation "statement" => PSDatePm.Config.coreView (config p) (Setup.Packet.scalar u)

theorem admittedPS
    (opens : PS.commitments p.ped id (messages d) r =
      (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments) :
    PS.Admitted e p.bp₂ p.ped statement sig (messages d) r := by
  refine ⟨PS.sign_correct e p.bp₂ sk (messages d) h.val h.property,?_,opens⟩
  funext i
  exact Fin.elim0 i

theorem announcement
    (opens : PS.commitments p.ped id (messages d) r =
      (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments) :
    (PS.fs e p.bp₂ p.ped).firstMsg statement pi =
      PS.announcement e p.bp₂ p.ped statement pts mask :=
  PS.agreed_first e _ _ _ t mask (admittedPS p n o sk d h r ρ t mask e a opens)
    ρ.ne_zero (word a)

theorem coreAccepts :
    ((config p).family.verifier e).accepts statement pi (bbsScalarView a) = true := by
  have nz : (pi).points.1 ≠ 0 :=
    (PS.blind_correct e p.bp₂ (PS.sign_correct e p.bp₂ sk (messages d) h.val h.property)
      ρ.ne_zero t).1
  rw [Star.CompactFS.accepts,Bool.and_eq_true]
  exact ⟨decide_eq_true nz,decide_eq_true (scalarAnswer_val a)⟩

end DeviceBinding.PSFour.Six
