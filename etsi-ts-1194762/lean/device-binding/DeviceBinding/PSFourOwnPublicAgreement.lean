-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublicCache

/-! # The public verifier and scored acceptance agree at every supported snapshot -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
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

variable (dummy : (registered p).Packet) (direct : Bool)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns]
local notation "auditRun" => withSnapshot p d e base dummy direct embed

/-- Only supported outputs are used. A successful response contains all
four stored answers and the only successful raw record is the original.
The salt assumption is unnecessary for this deterministic implication. -/
theorem submitted_cache (z : Export p × Cache H A) (hz : z ∈ support auditRun) :
    z.1.2.1 = [rawMessages d] ∧
    (accepted p e z.1 ↔ z.1.2.2.2 ≠ none) ∧
    (Verifies p e (viewOfCache p z) ↔ accepted p e z.1) ∧
    (∀ o a, z.1.2.2.2 = some (o,a) → reads p e o z.2 = a) := by
  rw [support_eq_of_evalDistEq (snapshot_law p d e base dummy direct embed)] at hz
  simp only [withCache,mem_support_bind_iff,support_map,Set.mem_image] at hz
  obtain ⟨x,hx,i,_,⟨u,c⟩,hu,rfl⟩ := hz
  refine ⟨(issued_inputs p d e base x hx).2.1,?_⟩
  rcases u with _|⟨o,a⟩
  · simp [viewOfCache,Verifies,accepted]
  obtain ⟨ok,cached⟩ := phase_support p d i e base direct x hx _ hu o a rfl
  change ∀ j, c ((S).keys e o j) = some (a j) at cached
  have eq : reads p e o c = a := by
    funext j
    simp only [reads,cached,Option.getD_some]
  simp only [viewOfCache,Verifies,accepted,Option.map_some,eq]
  refine ⟨⟨fun _ => by simp,fun _ => ok⟩,⟨fun _ => ok,fun _ => ⟨cached,ok⟩⟩,?_⟩
  intro o' a' he
  cases he
  exact eq

end DeviceBinding.PSFour.Typed.Six
