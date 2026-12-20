-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCompleteness

/-! # The phase-one PS client needs no assumed fixture packet -/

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

theorem loss_small (direct : Bool) : loss direct < 1 := by
  have finite : maskCost direct ≠ ⊤ := by
    cases direct <;> norm_num [maskCost,blsOrder]
  have rest : 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  unfold loss
  apply (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨finite,rest⟩) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add finite rest]
  cases direct <;> norm_num [maskCost,blsOrder]

theorem release_exists (direct : Bool) (salt : SaltBound p n) :
    ∃ o ∈ support (run p d n direct), Released p d n o := by
  by_contra! h
  have one : Pr{let o ← run p d n direct}[¬ Released p d n o] = 1 :=
    prEvent_eq_one_of_forall_mem_support _ _ h
  exact (loss_small direct).not_ge (one ▸ missing_le p d n direct salt)

/- No arbitrary inhabited-packet premise is needed to instantiate the
old phase-one interface. No packet from this proof is sent. -/
omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
include d in
theorem continuation_exists (salt : SaltBound p n) :
    Nonempty (PSDate.Holder 6 RawIssuerMessage → PluginNonce →
      OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
        (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p))) := by
  obtain ⟨_,ho,hr⟩ := release_exists p d n true salt
  obtain ⟨⟨t,z⟩,_,_,_,_,_,_,_,_,v,_⟩ := actual p d n true ho hr
  obtain ⟨a,_⟩ := support_nonempty ($ᵗ MixedChallenge .sharedBit 4 cfg.reps cfg.bc)
  exact ⟨fun w _ => pure ((S).walletPacket w n t p.cyclic v.msg v.head v.responses (fun _ => a))⟩

end DeviceBinding.PSFour.Typed.Six
