-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCommonDigest
import DeviceBinding.FourWalletConsistency

/-! # A common six-coordinate honest instance for two separate four-entry cores -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

open AnonymousEnrollment G9 G2 G1
variable (b : Parameters)

def fromBbs : Provision where
  pg := b.ped
  cyclic := b.cyclic
  base := b.bp₂
  nonzero := b.bp_ne
  pm := b.pm
  position := rfl
  scope := b.op_ne
  diff := b.op_diff
  digest := b.digest

def sameNonce (m : Nonce) : PluginNonce :=
  ⟨octets m.val,by rw [octets_length_byteArray,m.property];decide⟩

theorem sharedPlan (m : Nonce) :
    (registered (fromBbs b)).C.pg = b.ped ∧
    (registered (fromBbs b)).C.pm = b.pm ∧
    (registered (fromBbs b)).C.date = date ∧
    (registered (fromBbs b)).C.encode ∘ rawMessages d = messages d ∧
    (registered (fromBbs b)).C.admits (rawMessages d) ∧
    (registered (fromBbs b)).digest = b.digest ∧
    bytes (sameNonce m).val = m.val :=
  ⟨rfl,rfl,rfl,raw_encode d,raw_admitted d,rfl,bytes_octets _⟩

/-- Two distinct issuers and envelopes. A single device, signed vector, date
and PM registration, group data, digest interpretation and public nonce.
This is a consistency witness. The fixed replies do not model hash security. -/
theorem bothCores [DecidableEq GT]
    (bp₁ : BlsG1) (bp₂ : BlsG2) (gen : SigGens BlsG1 6) (ped : PedGens BlsG1)
    (bpRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some bp₁)
    (bp_ne : bp₂ ≠ 0)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • ped.Y1))
    (distinct : ((gen.Q1 :: List.ofFn gen.H).all (fun point => point != 0 && point != gen.P1)) = true ∧
      (gen.Q1 :: List.ofFn gen.H).Nodup) :
    ∃ (q : Parameters) (key : {s : P256Scalar // s ≠ 0}) (ex : BLSScalar),
      q.Signable key ex ∧ FourWalletRetry.SmallSaltFibres q.digest ∧
      ∀ m : Nonce,
        let w := credential key q.gen q.domain q.x ex
        let pub := q.publicData policy.readDisclosed m
        let ctx := q.context policy.readDisclosed m
        let check := pub.wallet w >>= verifyWalletObservation ctx q.bp₂ q.digest e
        let ps := fromBbs q
        policy.issue (configuredCoreIssuer _ (q.signingKey m) (fun _ => ex)) () (rawMessages key) =
          some (w.signaturePoint,w.signatureExponent) ∧ pub.admitted w q.x ∧
        (0 < Pr{let v ← check}[v = true]) ∧
        (Pr{let v ← check}[v = false] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹) ∧
        ∀ direct : Bool,
          let out := expose ps key <$> live ps key e base (pure (sameNonce m)) direct
          (∃ v ∈ support out, Verifies ps e v) ∧
          Pr{let v ← out}[¬Verifies ps e v] < (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  obtain ⟨q,key,ex,ok,salts,all⟩ :=
    jointlySatisfiable e bp₁ bp₂ gen ped bpRead bp_ne cyclic distinct
  refine ⟨q,key,ex,ok,salts,fun m => ?_⟩
  obtain ⟨issued,admitted,_,positive,budget,_⟩ := all m
  exact ⟨issued,admitted,positive,budget,fun direct =>
    publicAvailability (fromBbs q) key e base (pure (sameNonce m)) direct
      (fun i _ => salt_of_small (fromBbs q) salts i)⟩

end DeviceBinding.PSFour.Typed.Six
