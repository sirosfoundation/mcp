-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixSubstitute
import DeviceBinding.PSFourOriginal
import DeviceBinding.PSFourSixIssued

/-! # One PS query after retaining the three existing replies

Here the registered holder retains its commitment randomness and
obtains the PS signature separately. The PS challenge is read at the
statement and announcement constructed before receiving the reply. -/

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

def encodeNonce (n : Nonce) : Octets := octets n.val

def coreStatement : PSDate.Core 6 6 0 :=
  ⟨pk,(encodedSchema,p.digest (bytes o.output.envelope),o.scalarResult.dateStatement.nonce),
   id, (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments,
   Fin.elim0,fun j => policy.encode (Fin.elim0 j)⟩

local notation "st" => coreStatement p n o sk

def precommit : PSDate.Core 6 6 0 × PSDate.First GT 6 0 :=
  (st,PS.announcement e p.bp₂ p.ped st pts mask)

variable {profile : Profile} [DecidableEq GT]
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
variable (left : (PSDate.Core 6 6 0 × PSDate.First GT 6 0) → MixedChallenge profile 4 cfg.reps cfg.bc)

local notation "q" => precommit p n o sk d h ρ t mask e
local notation "pi" => response sk d h r ρ t mask (Prod.fst (left q))
local notation "u" => packet p n o pk pi
local notation "b" => Fin.cases (motive := fun _ : Fin 4 => Answer) (left q) (fun j => a (Fin.succ j))

omit [DecidableEq GT] in
theorem beforeReply
    (opens : PS.commitments p.ped id (messages d) r =
      (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments) :
    (S).keys e u 0 = Sum.inl q := by
  change Sum.inl (st, (PS.fs e p.bp₂ p.ped).firstMsg st pi) = _
  have ok : PS.Admitted e p.bp₂ p.ped st sig (messages d) r :=
    admittedPS p n o sk d h r ρ t mask e (left q).1 opens
  have E := PS.agreed_first e _ _ st t mask ok ρ.ne_zero (word (left q).1)
  exact congrArg (fun first => Sum.inl (st,first)) E


theorem accept
    (accepted : verdict o (fun i => mixedReply (keyAt i o) (a i)) = true)
    (nonce : o.request.nonce = n.val) :
    (S).AcceptsPacket e encodeNonce (sk,[rawMessages d],n,u,b) := by
  have ok := (replace_iff p n o pk pi e a b accepted (fun _ => rfl)).mpr
    (coreAccepts p n o sk d h r ρ t mask e (left q).1)
  obtain ⟨coh,_,ps,dev⟩ := ((S).accepts e _ _).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn,_⟩ := readOriginalScalarPlugins_spec o.scalarRead
  exact ⟨coh,rfl,hn.trans (congrArg octets nonce),ps,dev⟩

end DeviceBinding.PSFour.Six
