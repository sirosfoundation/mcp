-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixFirst

/-! # Acceptance on the extension of a common logical table

Use an arbitrary function on the PS summand. Keep every previously
defined canonical cell. The three plugin checks are paid for by
their actual old reads, while the new query is fixed by the honest
announcement and has its own tag. -/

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


variable (table : CanonicalFourSlot.Key → Option (MixedChallenge profile 4 cfg.reps cfg.bc))

theorem onKeys
    (opens : PS.commitments p.ped id (messages d) r =
      (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments)
    (read : ∀ i, table (keyAt i o) = some (a i)) :
    ∀ i, Sum.elim (some ∘ left) table ((S).keys e u i) = some ((b) i) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [beforeReply p n o sk d h r ρ t mask e left opens]
    rfl
  | succ i =>
    have E := sameQueries p n o pk pi e b i
    rw [Setup.hash_read] at E
    rw [E]
    exact read i.succ

theorem onTable
    (opens : PS.commitments p.ped id (messages d) r =
      (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments)
    (read : ∀ i, table (keyAt i o) = some (a i))
    (accepted : verdict o (fun i => mixedReply (keyAt i o) (a i)) = true)
    (nonce : o.request.nonce = n.val) :
    (S).AcceptsPacket e encodeNonce (sk,[rawMessages d],n,u,b) ∧
    (∀ i, Sum.elim (some ∘ left) table ((S).keys e u i) = some ((b) i)) ∧
    ((S).keys e u 0 = Sum.inl q) ∧
    (∀ i : Fin 3, (S).keys e u i.succ = Sum.inr (keyAt i.succ o)) := by
  refine ⟨accept p n o sk d h r ρ t mask e a left accepted nonce,
    onKeys p n o sk d h r ρ t mask e a left table opens read,
    beforeReply p n o sk d h r ρ t mask e left opens,fun i => ?_⟩
  rw [← Setup.hash_read (profile := profile) _ _ _ a]
  exact sameQueries p n o pk pi e a i

end DeviceBinding.PSFour.Six
