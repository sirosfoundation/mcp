-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublic
import DeviceBinding.PSFourOwnCompleteness

/-! # One public request, a fresh signing reply, then the actual nonce, device and verifier -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base

/-- Only the raw credential vector goes to the pre-nonce issuer.
The packet type and the post-nonce program are absent. -/
noncomputable def issue (m : Fin 6 → RawIssuerMessage) : ProbComp (Prefix GT) := do
  let k ← (J).keyGen
  let (w, σ, log) ← (simulateQ ((J).onlinePhase k (X).frame.enc (X).frame.admits)
    (HolderPorts.ask m (PS.publicKey p.base k))).run ((fun _ => none), [])
  pure (k,w,σ,log)

theorem issue_eq :
    issue p e base (rawMessages d) = runPrefix := rfl

variable (nonce : ProbComp PluginNonce) (direct : Bool)
noncomputable def staged : ProbComp (Test p d GT) :=
  issue p e base (rawMessages d) >>= fun x =>
  nonce >>= fun i =>
  (fun o => (x,⟨i,o⟩)) <$> run p d i direct

noncomputable def live : ProbComp (Transcript p d GT) :=
  staged p d e base nonce direct >>= fun orig =>
  (fun packet => (orig,packet)) <$> submit p orig.2.1 e orig.1.2.1
    (orig.2.2.map (dataOf p d orig.2.1))

theorem live_eq :
    live p d e base nonce direct = completeRun p d e base after nonce direct := by
  unfold live staged completeRun test
  rw [issue_eq p d e base after]
  change (test p d e base after nonce direct >>= _) = (test p d e base after nonce direct >>= _)
  refine bind_congr_of_forall_mem_support _ fun v hv => ?_
  unfold test at hv
  simp only [mem_support_bind_iff,support_map,Set.mem_image] at hv
  obtain ⟨⟨sk,w,σ,log⟩,hp,i,_,out,_,rfl⟩ := hv
  obtain ⟨_,_,_,_,_,_,record,_⟩ :=
    HolderPorts.supportedStart S (rawMessages d) after e base (raw_admitted d) hp
  dsimp only
  rw [submit_eq p d i e w record]

end DeviceBinding.PSFour.Typed.Six
